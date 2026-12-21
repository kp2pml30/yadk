//! mm1-transpile: MM1 proof files to ya-lisp proof files (ELABORATOR.md E12). It elaborates the
//! import closures of root `.mm1` files with mm0-rs, then writes 1 ya-lisp library per `.mm1` under
//! the own directory: declarations become forms of `(core file)`, `= 'proof` a refine term, `do`
//! blocks ya-lisp definitions. An import of a file under an `--extern` directory is the library of
//! another transpiled tree, named by that directory's prefix; one of a `--frozen` file a frozen MMU
//! library. A theorem listed by `--explicit` gets the proof term mm0-rs found, one listed by
//! `--frozen-proof` its MMU proof as it is (a list is the first word of each line; `*` lists every
//! theorem). Every construct used is counted in the report; one this does not map is an error.
//! The first word of LIB and of an --extern's PREFIX is a tag; a --committed tree's PREFIX is the
//! path of DIR, as libraries are named: (logic zf logic) for DIR logic/zf. Its libraries are edited
//! by hand, and one may no longer export a Lisp global of its .mm1: using that is an error, seen
//! here when the .scm is next to the .mm1, else when the output is loaded. A copy a --canon table
//! maps is not transpiled: an import of it is one of its original, which must have the same text
//! but import paths, importing the same files up to copies; a copy with 2 originals, or an
//! original that is a copy, is an error. --in-place
//! SHA (with no --name) transpiles once into the source: LIB has no tag, units are named by
//! the path, (unit "R2.3/yair/sum"), and the header says where the file came from
//!
//!   mm1-transpile --root ROOT.mm1... --own DIR --out OUTDIR [--name LIB] [--extern DIR PREFIX]...
//!     [--committed DIR PREFIX]... [--canon FILE]... [--in-place SHA] [--frozen MM1 MMU MM0]...
//!     [--explicit FILE] [--frozen-proof FILE] [--report FILE] [--names FILE]

mod sx;
mod tr;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::hash::{BuildHasher, Hash, Hasher, RandomState};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{env, fs, process};

use futures::channel::oneshot;
use futures::executor::block_on;
use mm0_rs::ast::{
    Ast, Atom, Decl, DeclKind, Delimiter, GenNota, Literal, LocalKind, SExpr, SExprKind, SimpleNotaKind, StmtKind,
    Type as AstType,
};
use mm0_rs::elab::{ElabResult, ElaborateBuilder};
use mm0_rs::{DeclKey, ElabOptions, FileRef, FrozenEnv, LinedString, Modifiers, Prec, Span, TermKind, Type};

use sx::Sx;
use tr::Tr;

type Res<T> = Result<T, String>;

struct Args {
    roots: Vec<PathBuf>,
    own: PathBuf,
    out: PathBuf,
    name: String,
    /// a directory of another transpiled tree (canonical) → the words its library names start with,
    /// and whether the first is a tag, not a directory (--extern, not --committed)
    externs: Vec<(PathBuf, String, bool)>,
    /// a copy, a file or a directory (canonical) → its original
    canon: Vec<(PathBuf, PathBuf)>,
    /// --in-place's commit: the own tree's names have no tag, its files are the source
    in_place: Option<String>,
    /// external .mm1 (canonical) → (MMU path, .mm0 path), both as the proof file sees them
    frozen: Vec<(PathBuf, String, String)>,
    explicit: HashSet<String>,
    frozen_proof: HashSet<String>,
    report: Option<PathBuf>,
    /// lines "FILE NAME" of every declaration transpiled
    names: Option<PathBuf>,
}

/// whether a list of names has name; a line * lists every theorem
fn listed(set: &HashSet<String>, name: &str) -> bool {
    set.contains(name) || set.contains("*")
}

/// the first word of each line, # starting a comment
fn names_in(path: &str) -> Res<HashSet<String>> {
    let text = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    Ok(text
        .lines()
        .map(|l| l.split('#').next().unwrap_or("").trim())
        .filter(|l| !l.is_empty())
        .map(|l| l.split_whitespace().next().unwrap_or("").to_string())
        .collect())
}

/// lines COPY ORIGINAL, a word starting with # starting a comment, both paths from the table's
/// directory
fn canon_table(path: &str) -> Res<Vec<(PathBuf, PathBuf)>> {
    let text = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let dir = Path::new(path).parent().expect("a file has a directory");
    let canon = |p: &str| fs::canonicalize(dir.join(p)).map_err(|e| format!("{path}: {p}: {e}"));
    text.lines()
        .map(|l| l.split_whitespace().take_while(|w| !w.starts_with('#')).collect::<Vec<_>>())
        .filter(|ws| !ws.is_empty())
        .map(|ws| match ws[..] {
            [copy, original] => Ok((canon(copy)?, canon(original)?)),
            _ => Err(format!("{path}: not COPY ORIGINAL: {}", ws.join(" "))),
        })
        .collect()
}

/// the --canon entries once each: a copy with 2 originals, or an original that is itself a copy
/// (a chain), is an error
fn check_canon(canon: &mut Vec<(PathBuf, PathBuf)>) -> Res<()> {
    canon.sort();
    canon.dedup();
    if let Some(w) = canon.windows(2).find(|w| w[0].0 == w[1].0) {
        return Err(format!("--canon: {} is a copy of {} and of {}", w[0].0.display(), w[0].1.display(), w[1].1.display()));
    }
    if let Some((c, o)) = canon.iter().find(|(_, o)| canon.iter().any(|(c, _)| o.starts_with(c))) {
        return Err(format!("--canon: {} is a copy of {}, which is a copy itself: map it to the last original", c.display(), o.display()));
    }
    Ok(())
}

fn parse_args() -> Res<Args> {
    let mut it = env::args().skip(1);
    let (mut own, mut out, mut name, mut report, mut names, mut in_place) = (None, None, None, None, None, None);
    let mut canons = vec![];
    let (mut roots, mut externs, mut frozen, mut explicit, mut frozen_proof) =
        (vec![], vec![], vec![], HashSet::new(), HashSet::new());
    let canon = |p: &str| fs::canonicalize(p).map_err(|e| format!("{p}: {e}"));
    while let Some(a) = it.next() {
        let mut val = || it.next().ok_or_else(|| format!("{a} takes a value"));
        match a.as_str() {
            "--root" => roots.push(canon(&val()?)?),
            "--own" => own = Some(canon(&val()?)?),
            "--out" => out = Some(PathBuf::from(val()?)),
            "--name" => name = Some(val()?),
            "--report" => report = Some(PathBuf::from(val()?)),
            "--names" => names = Some(PathBuf::from(val()?)),
            "--explicit" => explicit = names_in(&val()?)?,
            "--frozen-proof" => frozen_proof = names_in(&val()?)?,
            "--extern" | "--committed" => {
                let dir = canon(&val()?)?;
                externs.push((dir, val()?, a == "--extern"));
            }
            "--canon" => canons.extend(canon_table(&val()?)?),
            "--in-place" => in_place = Some(val()?),
            "--frozen" => {
                let mm1 = canon(&val()?)?;
                let (mmu, mm0) = (val()?, val()?);
                frozen.push((mm1, mmu, mm0));
            }
            _ => return Err(format!("unknown argument {a}")),
        }
    }
    fn need<T>(x: Option<T>, what: &str) -> Res<T> {
        x.ok_or_else(|| format!("missing {what}"))
    }
    if roots.is_empty() {
        return Err("missing --root".into());
    }
    if in_place.is_some() && name.is_some() {
        return Err("--in-place names libraries by their path under --own: no --name".into());
    }
    check_canon(&mut canons)?;
    Ok(Args {
        roots,
        own: need(own, "--own")?,
        out: need(out, "--out")?,
        // in place, the own tree is the repository and LIB is empty
        name: if in_place.is_some() { name.unwrap_or_default() } else { need(name, "--name")? },
        externs,
        canon: canons,
        in_place,
        frozen,
        explicit,
        frozen_proof,
        report,
        names,
    })
}

/// where an imported file comes from
#[derive(Clone, Copy, PartialEq)]
enum Place {
    Own,
    /// the index of its --extern
    Extern(usize),
    /// the index of its --frozen
    Frozen(usize),
}

impl Args {
    /// the original of a copy p, by its innermost --canon entry
    fn original(&self, p: &Path) -> Option<PathBuf> {
        let (copy, original) = self.canon.iter().filter(|(c, _)| p.starts_with(c)).max_by_key(|(c, _)| c.components().count())?;
        // a file entry: joining the empty rest would add a trailing slash
        let rest = p.strip_prefix(copy).expect("a prefix");
        Some(if rest.as_os_str().is_empty() { original.clone() } else { original.join(rest) })
    }

    /// the innermost --extern directory holding p (or its original), else the own directory, else a
    /// --frozen file
    fn place(&self, p: &Path) -> Option<Place> {
        let p = &self.original(p).unwrap_or_else(|| p.to_path_buf());
        let ext = self
            .externs
            .iter()
            .enumerate()
            .filter(|(_, (d, _, _))| p.starts_with(d))
            .max_by_key(|(_, (d, _, _))| d.components().count());
        if let Some((i, _)) = ext {
            return Some(Place::Extern(i));
        }
        if p.starts_with(&self.own) {
            return Some(Place::Own);
        }
        self.frozen.iter().position(|(m, _, _)| m == p).map(Place::Frozen)
    }

    /// the words of the library of an own or extern file (or of its original): (r111 arith rem)
    /// for arith/rem.mm1
    fn lib_words(&self, p: &Path) -> Vec<String> {
        let p = &self.original(p).unwrap_or_else(|| p.to_path_buf());
        let (base, prefix) = match self.place(p) {
            Some(Place::Extern(i)) => (&self.externs[i].0, self.externs[i].1.clone()),
            _ => (&self.own, self.name.clone()),
        };
        let rel = p.strip_prefix(base).unwrap_or(p).to_string_lossy().into_owned();
        let stem = rel.strip_suffix(".mm1").unwrap_or(&rel);
        prefix.split_whitespace().map(str::to_string).chain(stem.split('/').map(str::to_string)).collect()
    }

    /// the library words but a tree's tag: the path of the file in the tree, R0.2b library logic
    /// for (base R0.2b library logic)
    fn path_words(&self, p: &Path) -> Vec<String> {
        let tagged = match self.place(p) {
            Some(Place::Extern(i)) => self.externs[i].2,
            _ => self.in_place.is_none(),
        };
        let mut ws = self.lib_words(p);
        if tagged {
            ws.remove(0);
        }
        ws
    }

    /// the .mm1 an own or extern file stands for, as the lists of declarations name it
    fn source_name(&self, p: &Path) -> String {
        format!("{}.mm1", self.path_words(p).join("/"))
    }
}

// --Elaboration

struct File {
    ast: Arc<Ast>,
}

#[derive(Default)]
struct Loader {
    files: HashMap<PathBuf, File>,
    envs: HashMap<PathBuf, FrozenEnv>,
    /// every file once, imports first
    order: Vec<PathBuf>,
}

impl Loader {
    fn load(&mut self, path: &Path) -> Res<()> {
        if self.files.contains_key(path) {
            return Ok(());
        }
        let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let (_, ast) = mm1_parser::parse(Arc::new(LinedString::from(text)), None);
        if let Some(e) = ast.errors.first() {
            return Err(format!("{}: parse error at byte {}: {}", path.display(), e.pos.start, e.msg));
        }
        let ast = Arc::new(ast);
        for (_, f) in &ast.imports {
            let f = std::str::from_utf8(f).map_err(|e| e.to_string())?;
            let p = path.parent().expect("a file has a directory").join(f);
            let p = fs::canonicalize(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            self.load(&p)?;
        }
        let envs = &self.envs;
        let builder = ElaborateBuilder {
            ast: &ast,
            path: FileRef::from(path.to_path_buf()),
            mm0_mode: false,
            options: ElabOptions { check_proofs: true, check_parens: false, unused_vars: false },
            report_upstream_errors: false,
            cancel: Arc::default(),
            old: None,
            recv_dep: |p: FileRef| {
                let env = envs.get(p.path()).ok_or_else(|| format!("not elaborated: {p}"))?.clone();
                let (send, recv) = oneshot::channel();
                let _ = send.send(ElabResult::Ok((), None, env));
                Ok(recv)
            },
            recv_goal: None,
        };
        let (cyc, _, errors, env) = block_on(builder.elab());
        if cyc.is_some() {
            return Err(format!("{}: an import cycle", path.display()));
        }
        let errors: Vec<_> = errors.iter().filter(|e| e.level == mm0_rs::ErrorLevel::Error).collect();
        if let Some(e) = errors.first() {
            return Err(format!("{}: {} errors, the first at byte {}: {}", path.display(), errors.len(), e.pos.start, e.kind.msg()));
        }
        self.envs.insert(path.to_path_buf(), env);
        self.files.insert(path.to_path_buf(), File { ast });
        self.order.push(path.to_path_buf());
        Ok(())
    }
}

// --MMU proofs

/// what the output needs of the roots' MMU, which is read 1 item at a time
#[derive(Default)]
struct Proofs {
    /// def name → its dummies, in mm0-rs's order, which its unfoldings follow
    defs: HashMap<String, Sx>,
    /// theorem name → a hash of its dummies' and proof's tokens, and its item's text if a fallback lists it
    thms: HashMap<String, (u128, Option<Box<str>>)>,
    hash: (RandomState, RandomState),
}

/// an MMU item's kind and name, `local` skipped
fn mmu_head(item: &str) -> Option<(&str, &str)> {
    let mut ts = sx::tokens(item).skip(1).peekable();
    ts.next_if_eq(&sx::Tok::Atom("local"));
    match (ts.next(), ts.next()) {
        (Some(sx::Tok::Atom(k)), Some(sx::Tok::Atom(n))) => Some((k, n)),
        _ => None,
    }
}

/// an MMU item's elements after its kind and name, `local` skipped
fn mmu_rest(item: &str) -> Res<Vec<Sx>> {
    match sx::read_mmu(item)?.pop() {
        Some(Sx::List(xs, _)) => {
            let skip = if matches!(xs.first(), Some(Sx::Atom(a)) if a == "local") { 3 } else { 2 };
            Ok(xs.into_iter().skip(skip).collect())
        }
        _ => Err("an MMU item that is no list".into()),
    }
}

impl Proofs {
    /// the hash of a theorem item's dummies' and proof's tokens; None unless it has 7 elements, `local` aside
    fn theorem_hash(&self, item: &str) -> Option<u128> {
        let (mut a, mut b) = (self.hash.0.build_hasher(), self.hash.1.build_hasher());
        let (mut depth, mut elems, mut base) = (0, 0, 0);
        for t in sx::tokens(item) {
            if depth == 1 && t != sx::Tok::Close {
                if elems == 0 && t == sx::Tok::Atom("local") {
                    base = 1;
                }
                elems += 1;
            }
            if elems > base + 5 {
                t.hash(&mut a);
                t.hash(&mut b);
            }
            match t {
                sx::Tok::Open => depth += 1,
                sx::Tok::Close => depth -= 1,
                sx::Tok::Atom(_) => {}
            }
        }
        (elems == base + 7).then(|| ((a.finish() as u128) << 64) | b.finish() as u128)
    }

    /// an MMU item added, a theorem's text only if keep has its name; a name 2 roots export differently is an error
    fn add(&mut self, item: &str, keep: impl Fn(&str) -> bool) -> Res<()> {
        match mmu_head(item) {
            Some(("theorem", name)) => {
                let Some(h) = self.theorem_hash(item) else { return Ok(()) };
                match self.thms.get(name) {
                    Some((h0, _)) if *h0 != h => return Err(format!("theorem {name}: 2 roots prove it differently")),
                    Some(_) => {}
                    None => {
                        self.thms.insert(name.to_string(), (h, keep(name).then(|| item.into())));
                    }
                }
            }
            Some(("def", name)) => {
                let Ok([_, _, dummies, _]) = <[Sx; 4]>::try_from(mmu_rest(item)?) else { return Ok(()) };
                if self.defs.get(name).is_some_and(|d| d.flat_string() != dummies.flat_string()) {
                    return Err(format!("def {name}: 2 roots give it different dummies"));
                }
                self.defs.insert(name.to_string(), dummies);
            }
            _ => {}
        }
        Ok(())
    }

    /// a listed theorem's dummies and proof
    fn theorem(&self, name: &str) -> Res<(Sx, Sx)> {
        let item = self.thms.get(name).and_then(|(_, t)| t.as_deref()).ok_or_else(|| format!("{name}: no MMU proof"))?;
        match <[Sx; 5]>::try_from(mmu_rest(item)?) {
            Ok([_, _, _, dummies, proof]) => Ok((dummies, proof)),
            Err(_) => Err(format!("{name}: no MMU proof")),
        }
    }
}

/// the proofs of env added to acc
fn mmu_proofs(env: &FrozenEnv, acc: &mut Proofs, keep: impl Fn(&str) -> bool) -> Res<()> {
    let mut items = sx::MmuItems::new(|item: &str| acc.add(item, &keep));
    let exported = env.export_mmu(&mut items);
    items.finish()?;
    exported.map_err(|e| format!("MMU export: {e}"))
}

// --Translation

/// MM1 builtins and their ya-lisp names; mm1-… are (core mm1)'s, refine (core file)'s
const BUILTINS: &[(&str, &str)] = &[
    ("hd", "car"),
    ("tl", "cdr"),
    ("atom?", "mm1-atom?"),
    ("null?", "mm1-null?"),
    ("pair?", "mm1-pair?"),
    ("fn?", "mm1-fn?"),
    ("list", "list"),
    ("cons", "cons"),
    ("append", "append"),
    ("map", "map"),
    ("not", "mm1-not"),
    ("+", "+"),
    ("-", "-"),
    ("*", "*"),
    ("//", "quotient"),
    ("%", "modulo"),
    ("^", "expt"),
    ("=", "="),
    ("<", "<"),
    ("<=", "<="),
    (">", ">"),
    (">=", ">="),
    ("string-append", "string-append"),
    ("string->atom", "string->symbol"),
    ("->string", "mm1-string"),
    ("nth", "mm1-nth"),
    ("dummy!", "mm1-dummy"),
    ("==", "mm1-equal?"),
    ("error", "error"),
    ("def?", "mm1-def?"),
    ("ref?", "mm1-ref?"),
    ("number?", "mm1-number?"),
    ("string?", "mm1-string?"),
    ("goal?", "mm1-goal?"),
    ("copy-span", "mm1-copy-span"),
    ("set-timeout", "mm1-set-timeout"),
    ("set-stack-limit", "mm1-set-stack-limit"),
    ("refine", "refine"),
];

/// MM1 tactics of own or extern do blocks that (core mm1) ports by hand, with the source each was
/// ported from, whitespace collapsed: a changed source is an error, not a stale port. verb is only
/// used by refine-extra-args
const PORTED_DEFS: &[(&str, &str)] = &[
    ("verb", "(def (verb e) (copy-span e (list ':verb e)))"),
    (
        "refine-extra-args",
        concat!(
            "(def (refine-extra-args refine tgt e . ps) @ refine tgt (foldl ps (verb e) @ fn (acc p2) @ copy-span e ",
            "'(ax_mp ,p2 ,acc)))"
        ),
    ),
];

/// the ported tactics (core mm1) exports
const PROVIDED: &[&str] = &["foldl", "refine-extra-args"];

/// special forms and their ya-lisp heads
const FORMS: &[(&str, &str)] = &[("if", "if"), ("begin", "begin"), ("and", "and"), ("or", "or")];

/// ya-lisp syntax and the names a transpiled file binds itself: an MM1 variable or global of one of
/// these names is written with a % after it
const RESERVED: &[&str] = &[
    "lambda", "λ", "quote", "quasiquote", "unquote", "rlambda", "receive", "values", "_branch", "_define", "define",
    "define-values", "define-record-type", "define-syntax", "define-library", "import", "export", "let", "let*",
    "letrec", "letrec*", "lets", "lets/cc", "if", "if-lets", "cond", "case", "case-lambda", "and", "or", "when",
    "unless", "begin", "do", "delay", "syntax-rules", "tuple-case", "else", "=>", "list", "string", "pair", "tuple",
    "ff", "F", "theorem", "def", "term", "sort", "axiom", "notation", "prefix", "infixl", "infixr", "coercion",
    "delimiter", "frozen", "generate", "set-option", "import-unit", "unit", "pipe",
];

/// an MM1 Lisp name as a ya-lisp variable
fn ident(n: &str) -> String {
    if RESERVED.contains(&n) { format!("{n}%") } else { n.to_string() }
}

/// MM1 match patterns with a head this does not map
const PATTERN_HEADS: &[&str] = &["and", "or", "not", "?", "mvar", "goal", "quote", "$", ":", "__", "..."];

/// MM1's Lisp globals: 1 namespace, where a later def overwrites, and an import merges the imported
/// file's globals in, so the last import defining a name wins (mm0-rs EnvMergeIter). A file sees its
/// own def of a name, else that of its last import whose closure defines it; the transpiled library
/// imports it from there. mm0-rs compiles a reference to a global bound at that point as its value
/// then, as ya-lisp's top-level defines do (`eval_atom`); only a reference to a name not bound yet is
/// looked up when it runs, so a function of an earlier file, called from a later one, calls the later
/// definitions of those names. Where those differ (up to how quotes are written) from the ones the
/// function's own file sees, the call is not mapped
struct Globals {
    /// Lisp global → the own or extern files defining it
    defined: HashMap<String, Vec<PathBuf>>,
    /// own or extern file → the own or extern files it imports, in order
    imports: HashMap<PathBuf, Vec<PathBuf>>,
    /// globals defined differently in 2 places
    unequal: HashSet<String>,
    /// (file, global) → the names its definitions there mention that are not bound where they are
    body_refs: HashMap<(PathBuf, String), BTreeSet<String>>,
    /// Lisp globals of frozen imports
    external: HashSet<String>,
    /// resolve's answers: imports share files, so the walk is memoized
    resolved: RefCell<HashMap<(PathBuf, String), Option<PathBuf>>>,
    /// (file, global) → what its definition there is, as the effect analysis found it
    kinds: RefCell<HashMap<(PathBuf, String), GKind>>,
    /// (file, global) defined there as a function of variable arity
    variadic: HashSet<(PathBuf, String)>,
}

/// how a function is called (ELABORATOR.md E12.4): eff, it returns a tactic; else it is pure while
/// the functions it is given at the called positions are, and has a second form name%m that calls
/// them as maybe effectful
#[derive(Clone, Default, PartialEq, Debug)]
struct Sig {
    eff: bool,
    called: BTreeSet<usize>,
}

/// a Lisp global as the effect analysis sees it
#[derive(Clone, PartialEq, Debug)]
enum GKind {
    Fn(Sig),
    /// a value a top-level form computes running effects: a static ref its step writes
    Cell,
    /// a pure value
    Value,
    /// a static ref of (ref! v) or (atom-map! ...): a builtin reads through it
    Ref,
}

/// a translated expression: a value, or a tactic giving it
#[derive(Clone, Debug)]
enum Code {
    P(Sx),
    E(Sx),
}

impl Code {
    fn is_e(&self) -> bool {
        matches!(self, Code::E(_))
    }

    /// the tactic: a pure value returned, MM1's error as a tactic failure
    fn tac(self) -> Sx {
        match self {
            Code::E(x) => x,
            Code::P(Sx::List(xs, at)) if matches!(xs.first(), Some(Sx::Atom(h)) if h == "error") => {
                Sx::List([vec![Sx::atom("mm1-error")], xs[1..].to_vec()].concat(), at)
            }
            Code::P(x) => Sx::list(vec![Sx::atom("tac-return"), x]),
        }
    }

    fn pure(self) -> Option<Sx> {
        match self {
            Code::P(x) => Some(x),
            Code::E(_) => None,
        }
    }
}

/// a Lisp variable in scope
#[derive(Clone, Debug)]
enum LK {
    Val,
    /// parameter idx of the function at depth owner of the function stack; dynamic: a function it
    /// holds is called as maybe effectful (mm1-call)
    Param { owner: usize, idx: usize, dynamic: bool },
    /// a local function; eff: it returns a tactic
    Fn { eff: bool },
    /// a ref made by (ref! v) or (atom-map! ...) where it is bound: a builtin reads through it
    Ref,
}

#[derive(Clone, Debug)]
struct Local {
    name: String,
    kind: LK,
}

/// MM1 builtins that read or change hidden state, and the (core mm1) or (core file) functions
/// returning tactics they become
const EFF_BUILTINS: &[(&str, &str)] = &[
    ("refine", "mm1-refine"),
    ("get-decl", "mm1-get-decl"),
    ("ref!", "mm1-ref!"),
    ("get!", "mm1-get!"),
    ("set!", "mm1-set!"),
    ("atom-map!", "mm1-atom-map!"),
    ("lookup", "mm1-lookup"),
    ("insert!", "mm1-insert!"),
    ("get-goals", "mm1-get-goals"),
    ("set-goals", "mm1-set-goals"),
    ("goal-type", "mm1-goal-type"),
    ("infer-type", "mm1-infer-type"),
    ("local-ctx", "mm1-local-ctx"),
    ("get-mvars", "mm1-get-mvars"),
    ("pp", "mm1-pp"),
    ("have", "mm1-have"),
];

/// higher-order builtins: (MM1 name, pure form, effectful form, called position); ya-lisp's apply
/// takes at most 5 arguments (spec L4.3)
const HIGHER: &[(&str, &str, &str, usize)] = &[("map", "map", "mm1-map", 0), ("apply", "mm1-apply-spread", "mm1-apply", 0)];

impl Globals {
    /// the file whose definition of name file sees, if any
    fn resolve(&self, file: &Path, name: &str) -> Option<PathBuf> {
        let defs = self.defined.get(name)?;
        if defs.iter().any(|d| d == file) {
            return Some(file.to_path_buf());
        }
        let key = (file.to_path_buf(), name.to_string());
        if let Some(r) = self.resolved.borrow().get(&key) {
            return r.clone();
        }
        let r = self.imports.get(file)?.iter().rev().find_map(|i| self.resolve(i, name));
        self.resolved.borrow_mut().insert(key, r.clone());
        r
    }

    /// whether one of imports, the imports seen so far, binds name
    fn bound_by(&self, imports: &[PathBuf], name: &str) -> bool {
        imports.iter().any(|i| self.resolve(i, name).is_some())
    }

    /// why name called from file would run other definitions in MM1 than here, if it would: a global
    /// it reaches, defined differently, that file sees otherwise than the file calling it
    fn late_binding(&self, file: &Path, name: &str) -> Option<String> {
        if self.unequal.is_empty() {
            return None;
        }
        let start = self.resolve(file, name)?;
        let (mut stack, mut seen) = (vec![(start, name.to_string())], HashSet::new());
        while let Some((at, g)) = stack.pop() {
            if !seen.insert((at.clone(), g.clone())) {
                continue;
            }
            for r in self.body_refs.get(&(at.clone(), g.clone())).into_iter().flatten() {
                let Some(def) = self.resolve(&at, r) else { continue };
                let theirs = self.resolve(file, r);
                if self.unequal.contains(r) && theirs.as_ref() != Some(&def) {
                    return Some(format!("{name} calls {r} of {}, MM1 that of {}", def.display(), theirs.map_or("none".into(), |d| d.display().to_string())));
                }
                stack.push((def, r.clone()));
            }
        }
        None
    }
}

/// a statement's doc comments, outermost first, and the statement they document: a doc comment
/// may document another one
fn undoc(mut k: &StmtKind) -> (Vec<String>, &StmtKind) {
    let mut docs = vec![];
    while let StmtKind::DocComment(d, s) = k {
        docs.push(d.to_string());
        k = &s.k;
    }
    (docs, k)
}

/// the identifiers in es, at any depth
fn idents_in(text: &[u8], es: &[SExpr], out: &mut BTreeSet<String>) {
    for e in es {
        match &e.k {
            SExprKind::Atom(Atom::Ident) => {
                out.insert(String::from_utf8_lossy(&text[e.span.start..e.span.end]).into_owned());
            }
            SExprKind::List(xs) => idents_in(text, xs, out),
            SExprKind::DottedList(xs, tail) => {
                idents_in(text, xs, out);
                idents_in(text, std::slice::from_ref(&**tail), out);
            }
            SExprKind::DocComment(_, x) => idents_in(text, std::slice::from_ref(&**x), out),
            _ => {}
        }
    }
}

/// an MM1 Lisp expression as text, a quote with unquotes written as the list calls it stands for,
/// so that `'(a ,x)` and `(list 'a x)` compare equal
fn norm_lisp(text: &[u8], e: &SExpr, quoted: bool, out: &mut String) {
    let span = |e: &SExpr| String::from_utf8_lossy(&text[e.span.start..e.span.end]).into_owned();
    match &e.k {
        SExprKind::Atom(_) if quoted => {
            let _ = write!(out, "(quote {})", span(e));
        }
        SExprKind::List(es) if quoted && es.len() == 2 && matches!(es[0].k, SExprKind::Atom(Atom::Unquote)) => norm_lisp(text, &es[1], false, out),
        SExprKind::List(es) if !quoted && es.len() == 2 && matches!(es[0].k, SExprKind::Atom(Atom::Quote)) => norm_lisp(text, &es[1], true, out),
        SExprKind::List(es) => {
            out.push_str(if quoted { "(list" } else { "(" });
            for (i, x) in es.iter().enumerate() {
                if quoted || i > 0 {
                    out.push(' ');
                }
                norm_lisp(text, x, quoted, out);
            }
            out.push(')');
        }
        SExprKind::DottedList(es, tail) => {
            out.push_str(if quoted { "(cons*" } else { "(" });
            for (i, x) in es.iter().enumerate() {
                if quoted || i > 0 {
                    out.push(' ');
                }
                norm_lisp(text, x, quoted, out);
            }
            out.push_str(if quoted { " " } else { " . " });
            norm_lisp(text, tail, quoted, out);
            out.push(')');
        }
        SExprKind::DocComment(_, x) => norm_lisp(text, x, quoted, out),
        _ => out.push_str(&span(e)),
    }
}

fn formula_text(text: &[u8], sp: Span) -> Res<String> {
    let s = std::str::from_utf8(&text[sp.start..sp.end]).map_err(|e| e.to_string())?;
    let s = s.trim();
    let s = s.strip_prefix('$').and_then(|s| s.strip_suffix('$')).unwrap_or(s);
    let s = s.split_whitespace().collect::<Vec<_>>().join(" ");
    if s.contains('"') {
        return Err(format!("a formula with \": {s}"));
    }
    Ok(format!("#\"{s}\""))
}

fn prec_atom(p: Prec) -> Sx {
    match p {
        Prec::Prec(n) => Sx::atom(n.to_string()),
        Prec::Max => Sx::atom("max"),
    }
}

/// a top-level form of a do block
struct DoForm {
    doc: Option<String>,
    /// the defines and steps written for it
    forms: Vec<Sx>,
    /// the global it defines
    name: Option<String>,
    /// globals it refers to that are not bound yet, which MM1 looks up when it runs
    late: Vec<String>,
    /// globals it refers to that are bound already, which MM1 takes as their values now
    bound: Vec<String>,
}

/// the name and value a define form gives
fn define_parts(x: &Sx) -> Res<(String, Sx)> {
    let bad = || format!("not a define: {}", x.flat_string());
    let Sx::List(xs, _) = x else { return Err(bad()) };
    if !matches!(xs.first(), Some(Sx::Atom(d)) if d == "define") {
        return Err(bad());
    }
    let name = match &xs[1] {
        Sx::List(sig, _) | Sx::Dotted(sig, _) => sig.first(),
        x => Some(x),
    };
    let Some(Sx::Atom(name)) = name else { return Err(bad()) };
    Ok((name.clone(), define_value(x)?))
}

/// the value a define form gives its name
fn define_value(x: &Sx) -> Res<Sx> {
    let Sx::List(xs, _) = x else { return Err(format!("not a define: {}", x.flat_string())) };
    Ok(match &xs[1] {
        Sx::List(sig, _) => Sx::list([vec![Sx::atom("lambda"), Sx::list(sig[1..].to_vec())], xs[2..].to_vec()].concat()),
        Sx::Dotted(sig, tail) => {
            let formals = if sig.len() == 1 { (**tail).clone() } else { Sx::Dotted(sig[1..].to_vec(), tail.clone()) };
            Sx::list([vec![Sx::atom("lambda"), formals], xs[2..].to_vec()].concat())
        }
        _ => xs[2].clone(),
    })
}

/// defines that refer to each other as (define-values (f ...) (letrec ((f v) ...) (values f ...)))
fn letrec(forms: &[DoForm]) -> Res<Sx> {
    let (mut binds, mut names) = (vec![], vec![]);
    for (i, f) in forms.iter().enumerate() {
        let name = f.name.clone().ok_or("an expression among defs that refer to each other")?;
        if forms[..i].iter().any(|g| g.name == f.name) {
            return Err(format!("{name} is defined twice among defs that refer to each other, not mapped"));
        }
        // the letrec binds every name of the group for every value: a bound reference must be to
        // the definition before it in the group
        if let Some(r) = f.bound.iter().find(|r| forms[i..].iter().any(|g| g.name.as_ref() == Some(*r))) {
            return Err(format!("{name} refers to {r} as it is before a def of the same letrec group binds it again, not mapped"));
        }
        for x in &f.forms {
            let (n, v) = define_parts(x).map_err(|e| format!("{name}: {e} among defs that refer to each other, not mapped"))?;
            binds.push(Sx::list(vec![Sx::atom(&n), v]));
            names.push(Sx::atom(n));
        }
    }
    Ok(Sx::list(vec![
        Sx::atom("define-values"),
        Sx::list(names.clone()),
        Sx::list(vec![Sx::atom("letrec"), Sx::list(binds), Sx::list([vec![Sx::atom("values")], names].concat())]),
    ]))
}

// --Declarations

fn atom_str(env: &FrozenEnv, a: mm0_rs::AtomId) -> String {
    env.data()[a].name().to_string()
}

/// binder groups of env args: consecutive binders of the same kind and type share a group
fn binder_groups(env: &FrozenEnv, args: &[(Option<mm0_rs::AtomId>, Type)]) -> Res<Vec<Sx>> {
    let bound: Vec<String> = args
        .iter()
        .filter(|(_, t)| t.bound())
        .map(|(a, _)| a.map_or_else(|| "_".into(), |a| atom_str(env, a)))
        .collect();
    let mut groups: Vec<(bool, Sx, Vec<String>)> = vec![];
    for (a, t) in args {
        let name = a.map(|a| atom_str(env, a)).ok_or("an anonymous variable")?;
        let sort = env.sort(t.sort()).name.to_string();
        let ty = match *t {
            Type::Bound(_) => Sx::atom(sort),
            Type::Reg(_, 0) => Sx::atom(sort),
            Type::Reg(_, deps) => {
                let mut xs = vec![Sx::atom(sort)];
                xs.extend((0..64).filter(|i| deps & (1 << i) != 0).map(|i| Sx::atom(&bound[i])));
                Sx::list(xs)
            }
        };
        match groups.last_mut() {
            Some((b, ty2, names)) if *b == t.bound() && ty2.flat_string() == ty.flat_string() => names.push(name),
            _ => groups.push((t.bound(), ty, vec![name])),
        }
    }
    Ok(groups
        .into_iter()
        .map(|(b, ty, names)| {
            let mut xs = if b { vec![Sx::atom("bound")] } else { vec![] };
            xs.extend(names.into_iter().map(Sx::Atom));
            xs.push(ty);
            Sx::list(xs)
        })
        .collect())
}

/// the sort a term or def returns; one with dependencies is not mapped
fn ret_sort(env: &FrozenEnv, name: &str, ret: (mm0_rs::SortId, u64)) -> Res<Sx> {
    match ret {
        (s, 0) => Ok(Sx::atom(env.sort(s).name.to_string())),
        _ => Err(format!("{name}: a return type with dependencies")),
    }
}

#[derive(Default, Clone)]
struct Counts {
    lines_in: usize,
    lines_out: usize,
    defs: usize,
    theorems: usize,
    lisp_defs: usize,
    source: usize,
    explicit: usize,
    frozen: usize,
}

struct Out<'a> {
    args: &'a Args,
    loader: &'a Loader,
    proofs: &'a Proofs,
    globals: &'a Globals,
}

/// a form head as text, its last element written on the same line when it fits, else on the next
fn head_line(out: &mut String, head: &Sx, last: &str) {
    let mut h = head.pretty_string(2);
    h.pop();
    let line = format!("\t\t{h} {last})");
    if !h.contains('\n') && line.len() + 6 <= sx::WIDTH {
        let _ = writeln!(out, "{line}");
    } else {
        let _ = writeln!(out, "\t\t{h}\n\t\t\t{last})");
    }
}

impl Out<'_> {
    fn rel(&self, p: &Path) -> String {
        p.strip_prefix(&self.args.own).unwrap_or(p).to_string_lossy().into_owned()
    }

    fn lib_name(&self, p: &Path) -> String {
        format!("({})", self.args.lib_words(p).join(" "))
    }

    /// an error when name, which path uses, is a Lisp global of a --committed file def whose library,
    /// next to it, does not export it
    fn check_exported(&self, path: &Path, def: &Path, name: &str) -> Res<()> {
        if !matches!(self.args.place(def), Some(Place::Extern(i)) if !self.args.externs[i].2) {
            return Ok(());
        }
        let scm = self.args.original(def).unwrap_or_else(|| def.to_path_buf()).with_extension("scm");
        if !scm.exists() {
            return Ok(());
        }
        let text = fs::read_to_string(&scm).map_err(|e| format!("{}: {e}", scm.display()))?;
        let code = text.lines().filter(|l| !l.trim_start().starts_with('#')).collect::<Vec<_>>().join("\n");
        let exports = code.split_once("(export").and_then(|(_, rest)| rest.split_once(')')).map_or("", |(names, _)| names);
        if exports.split_whitespace().any(|x| x == name) {
            return Ok(());
        }
        Err(format!("{}: {name} of {} is not exported by its committed library {}", self.rel(path), self.args.source_name(def), scm.display()))
    }

    /// the prefix an imported file's unit is bound under: logic/zf/logic:
    fn prefix(&self, p: &Path) -> String {
        format!("{}:", self.args.path_words(p).join("/"))
    }

    fn file(
        &self, path: &Path, counts: &mut Counts, constructs: &mut BTreeMap<String, usize>, names: &mut Vec<String>,
    ) -> Res<String> {
        let file = &self.loader.files[path];
        let env = &self.loader.envs[path];
        let ast = &file.ast;
        let text = ast.source.as_bytes();
        counts.lines_in = ast.source.lines().count();
        let mut tr = Tr {
            text,
            file: path,
            globals: self.globals,
            constructs,
            used: BTreeSet::new(),
            used_m: BTreeSet::new(),
            refs: vec![],
            rebound: None,
            keep_at: false,
            fresh: 0,
            fns: vec![],
        };
        // a global's defs in this file so far, for the ids of the refs they make
        let mut ids: HashMap<String, usize> = HashMap::new();
        let mut body = String::new();
        let mut exports: Vec<String> = vec![];
        let mut file_imports: Vec<String> = vec![];
        let mut prev_end = 0;
        let mut import_after_decl = false;
        let mut own_defs: HashSet<String> = HashSet::new();
        // the own or extern imports so far, whose globals are bound from there on
        let mut imported: Vec<PathBuf> = vec![];
        let mut seen_decl = false;
        for stmt in &ast.stmts {
            // comments between statements stay
            let gap = std::str::from_utf8(&text[prev_end..stmt.span.start]).unwrap_or("");
            for line in gap.lines() {
                let l = line.trim();
                if let Some(c) = l.strip_prefix("--") {
                    if !c.starts_with('|') {
                        sx::comment_lines(c.trim(), 2, &mut body);
                    }
                }
            }
            prev_end = stmt.span.end;
            let (docs, k) = undoc(&stmt.k);
            for d in docs {
                sx::comment_lines(&d, 2, &mut body);
            }
            match k {
                StmtKind::Import(_, f) => {
                    let f = std::str::from_utf8(f).map_err(|e| e.to_string())?;
                    let p = fs::canonicalize(path.parent().expect("a directory").join(f)).map_err(|e| e.to_string())?;
                    match self.args.place(&p) {
                        Some(place @ (Place::Own | Place::Extern(_))) => {
                            import_after_decl |= seen_decl;
                            let pre = self.prefix(&p);
                            imported.push(p.clone());
                            file_imports.push(format!("(prefix (only {} F) {pre})", self.lib_name(&p)));
                            let _ = writeln!(body, "\t\t(import-unit F {pre}F)");
                            tr.count(if place == Place::Own { "import of an own file" } else { "import of another transpiled tree" });
                        }
                        Some(Place::Frozen(i)) => {
                            let (_, mmu, mm0) = &self.args.frozen[i];
                            let _ = writeln!(body, "\t\t(frozen F \"{mmu}\" \"{mm0}\")");
                            tr.count("import of a frozen library");
                            // the frozen Lisp's refine hook, ported in (core mm1)
                            if self.globals.external.contains("refine-extra-args") {
                                let _ = writeln!(body, "\t\t(set-option F extra-args refine-extra-args)");
                            }
                        }
                        None => return Err(format!("{}: import {f} is neither own, extern nor frozen", self.rel(path))),
                    }
                }
                StmtKind::Do(es) => {
                    tr.count("do block");
                    // (doc, form, name defined, globals it refers to)
                    let mut forms = vec![];
                    for e in es {
                        let (doc, e) = match &e.k {
                            SExprKind::DocComment(d, x) => (Some(d.to_string()), &**x),
                            _ => (None, e),
                        };
                        let def_name = match &e.k {
                            SExprKind::List(xs) if xs.first().and_then(|h| tr.atom_name(h)).as_deref() == Some("def") => {
                                match xs.get(1).map(|x| &x.k) {
                                    Some(SExprKind::List(sig) | SExprKind::DottedList(sig, _)) if !sig.is_empty() => tr.atom_name(&sig[0]),
                                    Some(_) => tr.atom_name(&xs[1]),
                                    None => None,
                                }
                            }
                            _ => None,
                        };
                        if let Some((n, src)) = def_name.as_ref().and_then(|n| PORTED_DEFS.iter().find(|(p, _)| p == n)) {
                            let have = tr.span(e.span).split_whitespace().collect::<Vec<_>>().join(" ");
                            if have != *src {
                                return Err(format!("{}: {n} differs from the source (core mm1) ports: {have}", self.rel(path)));
                            }
                            tr.count(format!("MM1 tactic ported in (core mm1) {n}"));
                            if let Some(d) = &doc {
                                sx::comment_lines(d, 2, &mut body);
                            }
                            sx::comment_lines(&format!("{n}: an MM1 tactic, ported by hand in (core mm1)"), 2, &mut body);
                            if *n == "refine-extra-args" {
                                let _ = writeln!(body, "\t\t(set-option F extra-args refine-extra-args)");
                            }
                            continue;
                        }
                        let bound = |r: &String| own_defs.contains(r) || self.globals.bound_by(&imported, r);
                        tr.refs.clear();
                        let id = match &def_name {
                            Some(n) => {
                                let k = ids.entry(n.clone()).or_insert(0);
                                *k += 1;
                                format!("{}:{n}{}", self.args.lib_words(path).join("/"), if *k > 1 { format!("#{k}") } else { String::new() })
                            }
                            None => String::new(),
                        };
                        let mut xs = tr.top(e, &id)?.forms;
                        // a function calling itself, not bound before: recursion, not a late reference
                        if let Some(n) = def_name.as_ref().filter(|n| !bound(n)) {
                            tr.refs.retain(|r| r != n);
                        }
                        let (bound, late): (Vec<String>, Vec<String>) = std::mem::take(&mut tr.refs).into_iter().partition(bound);
                        // an import's definition used before this file's own: 2 bindings of 1 name in 1 library
                        if let Some(r) = bound.iter().find(|r| !own_defs.contains(*r) && self.globals.resolve(path, r).as_deref() == Some(path)) {
                            return Err(format!("{}: {r} is used before this file defines it again, not mapped", self.rel(path)));
                        }
                        if let Some(n) = &def_name {
                            // a def referring to the definition it replaces
                            if bound.contains(n) {
                                tr.count("def referring to the definition it replaces");
                                if xs.len() > 1 {
                                    return Err(format!("{}: {n} refers to the definition it replaces and has 2 forms, not mapped", self.rel(path)));
                                }
                                let value = Sx::list(vec![
                                    Sx::atom("let"),
                                    Sx::list(vec![Sx::list(vec![Sx::atom(ident(n)), Sx::atom(ident(n))])]),
                                    define_value(&xs[0])?,
                                ]);
                                xs[0] = Sx::list(vec![Sx::atom("define"), Sx::atom(ident(n)), value]);
                            }
                            counts.lisp_defs += 1;
                            own_defs.insert(n.clone());
                            for x in &xs {
                                if let Ok((y, _)) = define_parts(x) {
                                    if !exports.contains(&y) {
                                        exports.push(y);
                                    }
                                }
                            }
                        }
                        forms.push(DoForm { doc, forms: xs, name: def_name, late, bound });
                    }
                    // ya-lisp binds a top-level name for the forms after it only, as MM1 compiles a
                    // bound one: defs that refer to a later one of the block not bound yet share 1 letrec
                    let mut i = 0;
                    while i < forms.len() {
                        let later = |k: usize, forms: &[DoForm]| {
                            forms[k].late.iter().filter_map(|r| forms.iter().rposition(|f| f.name.as_ref() == Some(r))).max().unwrap_or(0)
                        };
                        let mut end = i;
                        let mut k = i;
                        while k <= end {
                            end = end.max(later(k, &forms));
                            k += 1;
                        }
                        for f in &forms[i..=end] {
                            if let Some(d) = &f.doc {
                                sx::comment_lines(d, 2, &mut body);
                            }
                        }
                        let xs = if end == i {
                            forms[i].forms.clone()
                        } else {
                            tr.count("mutually recursive defs as 1 letrec");
                            vec![letrec(&forms[i..=end])?]
                        };
                        for x in xs {
                            let _ = writeln!(body, "\t\t{}", x.pretty_string(2));
                        }
                        i = end + 1;
                    }
                }
                StmtKind::Decl(d) => {
                    seen_decl = true;
                    names.push(format!("{} {}", self.args.source_name(path), String::from_utf8_lossy(&text[d.id.start..d.id.end])));
                    let s = self.decl(env, d, text, &mut tr, counts)?;
                    body.push_str(&s);
                }
                StmtKind::Sort(id, mods) => {
                    seen_decl = true;
                    tr.count("sort");
                    let mut xs = vec![Sx::atom("sort"), Sx::atom("F"), Sx::atom(tr.span(*id))];
                    for (m, w) in [
                        (Modifiers::PURE, "pure"),
                        (Modifiers::STRICT, "strict"),
                        (Modifiers::PROVABLE, "provable"),
                        (Modifiers::FREE, "free"),
                    ] {
                        if mods.contains(m) {
                            xs.push(Sx::atom(w));
                        }
                    }
                    let _ = writeln!(body, "\t\t{}", Sx::list(xs).flat_string());
                }
                StmtKind::Delimiter(dl) => {
                    tr.count("delimiter");
                    // MM0's delimiters are ASCII characters, 1 byte each
                    let chars = |bs: &[u8]| -> Res<String> {
                        if let Some(b) = bs.iter().find(|b| !b.is_ascii()) {
                            return Err(format!("a delimiter that is not ASCII: byte {b:#x}"));
                        }
                        let s = bs.iter().map(|&b| (b as char).to_string()).collect::<Vec<_>>().join(" ");
                        if s.contains('"') { Err(format!("a delimiter \": {s}")) } else { Ok(format!("#\"{s}\"")) }
                    };
                    let xs = match dl {
                        Delimiter::Both(bs) => vec![chars(bs)?],
                        Delimiter::LeftRight(l, r) => vec![chars(l)?, chars(r)?],
                    };
                    let _ = writeln!(body, "\t\t(delimiter F {})", xs.join(" "));
                }
                StmtKind::SimpleNota(n) => {
                    let kind = match n.k {
                        SimpleNotaKind::Prefix => "prefix",
                        SimpleNotaKind::Infix { right: false } => "infixl",
                        SimpleNotaKind::Infix { right: true } => "infixr",
                    };
                    tr.count(kind);
                    let tok = tr.span(n.c.trim).to_string();
                    if tok.contains('"') {
                        return Err(format!("a notation token with \": {tok}"));
                    }
                    let x = Sx::list(vec![Sx::atom(kind), Sx::atom("F"), Sx::atom(tr.span(n.id)), Sx::atom(format!("#\"{tok}\"")), prec_atom(n.prec)]);
                    let _ = writeln!(body, "\t\t{}", x.flat_string());
                }
                StmtKind::Coercion { id, from, to } => {
                    tr.count("coercion");
                    let _ = writeln!(body, "\t\t(coercion F {} {} {})", tr.span(*id), tr.span(*from), tr.span(*to));
                }
                StmtKind::Notation(n) => {
                    let s = self.notation(env, n, &mut tr)?;
                    let _ = writeln!(body, "\t\t{s}");
                }
                _ => {
                    tr.count("UNMAPPED statement");
                    return Err(format!("{}: a statement that is not mapped at byte {}", self.rel(path), stmt.span.start));
                }
            }
        }
        if import_after_decl {
            return Err(format!("{}: an import after a declaration", self.rel(path)));
        }
        // Lisp globals from other transpiled files, by the file defining them
        let mut by_file: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut import = |def: &Path, name: String| -> Res<()> {
            self.check_exported(path, def, &name)?;
            by_file.entry(self.lib_name(def)).or_default().push(name);
            Ok(())
        };
        for g in &tr.used {
            let def = self.globals.resolve(path, g).expect("a used global resolves");
            if def != path {
                import(&def, ident(g))?;
            }
        }
        // the effectful forms of functions given effectful functions; a ported one's is (core mm1)'s
        for g in &tr.used_m {
            if let Some(def) = self.globals.resolve(path, g).filter(|d| d != path) {
                import(&def, format!("{}%m", ident(g)))?;
            }
        }
        // later imports win: (core file)'s sort and (core mm1)'s foldl and exact over Owl's
        let mut imports = vec!["(owl toplevel)".to_string(), "(core file)".to_string(), "(core mm1)".to_string()];
        imports.extend(file_imports);
        imports.extend(by_file.into_iter().map(|(lib, gs)| format!("(only {lib} {})", gs.join(" "))));
        let mut out = String::new();
        let unit = match &self.args.in_place {
            Some(sha) => {
                let _ = writeln!(out, "# Transpiled once from {} at {sha}; this is the source", self.args.source_name(path));
                self.args.path_words(path).join("/")
            }
            None => {
                let rel = self.rel(path);
                let _ = writeln!(out, "# Transpiled from {rel} by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit");
                rel
            }
        };
        let _ = writeln!(out, "(define-library {}", self.lib_name(path));
        let _ = writeln!(out, "\t(import {})", imports.join("\n\t\t"));
        let _ = writeln!(out, "\t(export {})", [vec!["F".to_string()], exports].concat().join(" "));
        let _ = writeln!(out, "\t(begin");
        let _ = writeln!(out, "\t\t(define F (unit \"{unit}\"))");
        out.push_str(&body);
        out.truncate(out.trim_end().len());
        out.push_str("))\n");
        counts.lines_out = out.lines().count();
        Ok(out)
    }

    /// (notation F NAME (BINDERS) SORT LITERAL ...), a literal a variable or (#"TOKEN" PREC)
    fn notation(&self, env: &FrozenEnv, n: &GenNota, tr: &mut Tr<'_>) -> Res<String> {
        tr.count("notation");
        let name = tr.span(n.id).to_string();
        if n.prec.is_some() {
            return Err(format!("notation {name}: an infix notation precedence, not mapped"));
        }
        let a = env.get_atom(name.as_bytes()).ok_or_else(|| format!("notation {name}: no term"))?;
        let Some(DeclKey::Term(t)) = env.data()[a].decl() else { return Err(format!("notation {name}: no term")) };
        let term = env.term(t);
        let mut xs = vec![
            Sx::atom("notation"),
            Sx::atom("F"),
            Sx::atom(&name),
            Sx::list(binder_groups(env, &term.args)?),
            ret_sort(env, &name, term.ret)?,
        ];
        for l in &n.lits {
            xs.push(match l {
                Literal::Const(c, p) => {
                    let tok = tr.span(c.trim).to_string();
                    if tok.contains('"') {
                        return Err(format!("notation {name}: a token with \""));
                    }
                    Sx::list(vec![Sx::atom(format!("#\"{tok}\"")), prec_atom(*p)])
                }
                Literal::Var(sp) => Sx::atom(tr.span(*sp)),
            });
        }
        Ok(Sx::list(xs).flat_string())
    }

    /// the binder groups, hypotheses and statement of an axiom or theorem
    fn assertion(&self, env: &FrozenEnv, name: &str, d: &Decl, text: &[u8], t: mm0_rs::ThmId, tr: &mut Tr<'_>) -> Res<(Vec<Sx>, String)> {
        let thm = env.thm(t);
        let formulas = d.bis.iter().filter_map(|b| b.ty.as_ref()).chain(d.ty.as_ref()).filter_map(|t| match t {
            AstType::Formula(f) => Some(f.0),
            _ => None,
        });
        for sp in formulas.collect::<Vec<_>>() {
            if let Some(e) = tr.effectful_antiquote(sp) {
                return Err(format!("{name}: the antiquotation ,{e} of its statement runs effects, which are not run here: not mapped"));
            }
        }
        let mut groups = binder_groups(env, &thm.args)?;
        // a formula with an antiquotation (,e) is the statement mm0-rs elaborated, its terms applied
        // in prefix form, as MM1 splices the value of e in where it is
        let antiquoted = |f: &mm0_rs::ast::Formula| {
            let s = &text[f.0.start..f.0.end];
            s.windows(2).any(|w| w[0] == b',' && (w[1] == b'(' || w[1] == b'\'' || w[1].is_ascii_alphabetic()))
        };
        fn prefix(env: &FrozenEnv, thm: &mm0_rs::Thm, e: &mm0_rs::ExprNode, out: &mut String) {
            match *e {
                mm0_rs::ExprNode::Ref(i) if i < thm.args.len() => out.push_str(&thm.args[i].0.map_or_else(|| "_".into(), |a| atom_str(env, a))),
                mm0_rs::ExprNode::Ref(i) => prefix(env, thm, &thm.heap[i], out),
                mm0_rs::ExprNode::Dummy(a, _) => out.push_str(&atom_str(env, a)),
                mm0_rs::ExprNode::App(t, p) => {
                    let td = env.term(t);
                    let es = td.unpack_app(&thm.store[p..]);
                    let head = atom_str(env, td.atom);
                    if es.is_empty() {
                        out.push_str(&head);
                    } else {
                        let _ = write!(out, "({head}");
                        for e in es {
                            out.push(' ');
                            prefix(env, thm, e, out);
                        }
                        out.push(')');
                    }
                }
            }
        }
        let elaborated = |e: &mm0_rs::ExprNode| {
            let mut s = String::new();
            prefix(env, thm, e, &mut s);
            format!("#\"{s}\"")
        };
        let mut hyps = thm.hyps.iter();
        let hyp_texts: Vec<String> = d
            .bis
            .iter()
            .filter_map(|b| match &b.ty {
                Some(AstType::Formula(f)) => {
                    let h = hyps.next();
                    Some(match h {
                        Some((_, e)) if antiquoted(f) => Ok(elaborated(e)),
                        _ => formula_text(text, f.0),
                    })
                }
                _ => None,
            })
            .collect::<Res<_>>()?;
        if hyp_texts.len() != thm.hyps.len() {
            return Err(format!("{name}: {} hypotheses in the source, {} elaborated", hyp_texts.len(), thm.hyps.len()));
        }
        for ((h, _), f) in thm.hyps.iter().zip(&hyp_texts) {
            groups.push(Sx::list(vec![Sx::atom(h.map_or_else(|| "_".into(), |h| atom_str(env, h))), Sx::atom(f)]));
        }
        let stmt = match &d.ty {
            Some(AstType::Formula(f)) if antiquoted(f) => elaborated(&thm.ret),
            Some(AstType::Formula(f)) => formula_text(text, f.0)?,
            _ => return Err(format!("{name}: an assertion without a formula")),
        };
        Ok((groups, stmt))
    }

    fn decl(&self, env: &FrozenEnv, d: &Decl, text: &[u8], tr: &mut Tr<'_>, counts: &mut Counts) -> Res<String> {
        let name = std::str::from_utf8(&text[d.id.start..d.id.end]).map_err(|e| e.to_string())?.to_string();
        let a = env.get_atom(name.as_bytes()).ok_or_else(|| format!("{name} not in the environment"))?;
        let mut out = String::new();
        match (d.k, env.data()[a].decl()) {
            (DeclKind::Term, Some(DeclKey::Term(t))) => {
                tr.count("term declaration");
                let term = env.term(t);
                let x = Sx::list(vec![
                    Sx::atom("term"),
                    Sx::atom("F"),
                    Sx::atom(&name),
                    Sx::list(binder_groups(env, &term.args)?),
                    ret_sort(env, &name, term.ret)?,
                ]);
                let _ = writeln!(out, "\t\t{}", x.pretty_string(2));
            }
            (DeclKind::Def, Some(DeclKey::Term(t))) => {
                counts.defs += 1;
                tr.count("def declaration");
                let term = env.term(t);
                let vis = if term.vis.contains(Modifiers::LOCAL) {
                    "local "
                } else if term.vis.contains(Modifiers::ABSTRACT) {
                    "abstract "
                } else {
                    ""
                };
                let mut groups = binder_groups(env, &term.args)?;
                // mm0-rs's order, not the source's: an explicit term's unfoldings name them so
                let mut dummies: Vec<(String, String)> = vec![];
                match self.proofs.defs.get(&name) {
                    Some(Sx::List(xs, _)) => {
                        for x in xs {
                            match x {
                                Sx::List(ns, _) if ns.len() == 2 => dummies.push((ns[0].flat_string(), ns[1].flat_string())),
                                _ => return Err(format!("{name}: a dummy that is not (x sort) in the MMU")),
                            }
                        }
                    }
                    _ => return Err(format!("{name}: no def in the MMU")),
                }
                // mm0-rs drops the dummies the value does not use
                let source: HashSet<&str> = d
                    .bis
                    .iter()
                    .filter(|b| b.kind == LocalKind::Dummy)
                    .filter_map(|b| b.local.map(|sp| std::str::from_utf8(&text[sp.start..sp.end]).unwrap_or("?")))
                    .map(|s| s.trim_start_matches('.'))
                    .collect();
                if let Some((x, _)) = dummies.iter().find(|(x, _)| !source.contains(x.as_str())) {
                    return Err(format!("{name}: dummy {x} is not in the source"));
                }
                let mut i = 0;
                while i < dummies.len() {
                    let s = dummies[i].1.clone();
                    let mut xs = vec![Sx::atom("dummy")];
                    while i < dummies.len() && dummies[i].1 == s {
                        xs.push(Sx::atom(&dummies[i].0));
                        i += 1;
                    }
                    xs.push(Sx::atom(s));
                    groups.push(Sx::list(xs));
                }
                let ret = ret_sort(env, &name, term.ret)?;
                let value = match (&term.kind, &d.val) {
                    (TermKind::Def(Some(_)), Some(SExpr { k: SExprKind::Formula(f), .. })) => {
                        if let Some(e) = tr.effectful_antiquote(f.0) {
                            return Err(format!("{name}: the antiquotation ,{e} of its value runs effects, which are not run here: not mapped"));
                        }
                        formula_text(text, f.0)?
                    }
                    _ => return Err(format!("{name}: a def without a formula value")),
                };
                let head = Sx::list(
                    [vec![Sx::atom("def"), Sx::atom("F")], vis.split_whitespace().map(Sx::atom).collect(), vec![
                        Sx::atom(&name),
                        Sx::list(groups),
                        ret,
                    ]]
                    .concat(),
                );
                let mut h = head.flat_string();
                h.pop();
                let line = format!("\t\t{h} {value})");
                if line.len() + 6 <= sx::WIDTH {
                    let _ = writeln!(out, "{line}");
                } else {
                    let _ = writeln!(out, "\t\t{h}\n\t\t\t{value})");
                }
            }
            (DeclKind::Axiom, Some(DeclKey::Thm(t))) => {
                tr.count("axiom declaration");
                let (groups, stmt) = self.assertion(env, &name, d, text, t, tr)?;
                let head = Sx::list(vec![Sx::atom("axiom"), Sx::atom("F"), Sx::atom(&name), Sx::list(groups)]);
                head_line(&mut out, &head, &stmt);
            }
            (DeclKind::Thm, Some(DeclKey::Thm(t))) => {
                counts.theorems += 1;
                tr.count("theorem declaration");
                let vis = if env.thm(t).vis.contains(Modifiers::PUB) { "pub " } else { "" };
                let (groups, stmt) = self.assertion(env, &name, d, text, t, tr)?;
                let proof = if listed(&self.args.frozen_proof, &name) || listed(&self.args.explicit, &name) {
                    let (dummies, p) = self.proofs.theorem(&name)?;
                    let (f, n) = if listed(&self.args.frozen_proof, &name) {
                        counts.frozen += 1;
                        ("frozen-proof", "frozen MMU proof")
                    } else {
                        counts.explicit += 1;
                        ("exact", "explicit term")
                    };
                    tr.count(n);
                    Sx::list(vec![Sx::atom(f), Sx::Pre("'", Box::new(dummies)), Sx::Pre("'", Box::new(p))])
                } else {
                    counts.source += 1;
                    let v = d.val.as_ref().ok_or_else(|| format!("{name}: a theorem without a proof"))?;
                    tr.proof(v)?
                };
                let head = Sx::list(
                    [vec![Sx::atom("theorem"), Sx::atom("F")], vis.split_whitespace().map(Sx::atom).collect(), vec![
                        Sx::atom(&name),
                        Sx::list(groups),
                    ]]
                    .concat(),
                );
                let mut h = head.pretty_string(2);
                h.pop();
                let line = format!("\t\t{h} {stmt}");
                if !h.contains('\n') && line.len() + 6 <= sx::WIDTH {
                    let _ = writeln!(out, "{line}");
                } else {
                    let _ = writeln!(out, "\t\t{h}\n\t\t\t{stmt}");
                }
                let _ = writeln!(out, "\t\t\t{})", proof.pretty_string(3));
            }
            _ => return Err(format!("{name}: a declaration kind that is not mapped")),
        }
        Ok(out)
    }
}

/// every Lisp global's kind (effectful, or the functions it calls of those it is given), found by
/// translating every def until no kind changes: a kind only grows, from a pure function
fn analyze(args: &Args, loader: &Loader, globals: &Globals) -> Res<()> {
    loop {
        let mut changed = false;
        // (file, global) → the kinds of its defs there, in this pass
        let mut defs: HashMap<(PathBuf, String), Vec<GKind>> = HashMap::new();
        for p in loader.order.iter().filter(|p| matches!(args.place(p), Some(Place::Own | Place::Extern(_)))) {
            let ast = &loader.files[p].ast;
            let mut constructs = BTreeMap::new();
            let mut tr = Tr {
                text: ast.source.as_bytes(),
                file: p,
                globals,
                constructs: &mut constructs,
                used: BTreeSet::new(),
                used_m: BTreeSet::new(),
                refs: vec![],
                rebound: None,
                keep_at: false,
                fresh: 0,
                fns: vec![],
            };
            for stmt in &ast.stmts {
                let StmtKind::Do(es) = undoc(&stmt.k).1 else { continue };
                for e in es {
                    let e = match &e.k {
                        SExprKind::DocComment(_, x) => &**x,
                        _ => e,
                    };
                    let name = match &e.k {
                        SExprKind::List(xs) if xs.first().and_then(|h| tr.atom_name(h)).as_deref() == Some("def") => match xs.get(1).map(|x| &x.k) {
                            Some(SExprKind::List(sig) | SExprKind::DottedList(sig, _)) if !sig.is_empty() => tr.atom_name(&sig[0]),
                            Some(_) => tr.atom_name(&xs[1]),
                            None => None,
                        },
                        _ => None,
                    };
                    let Some(name) = name.filter(|n| !PORTED_DEFS.iter().any(|(d, _)| d == n)) else { continue };
                    let Some(kind) = tr.top(e, "")?.kind else { continue };
                    let key = (p.clone(), name);
                    defs.entry(key.clone()).or_default().push(kind.clone());
                    let mut kinds = globals.kinds.borrow_mut();
                    // a global defined twice in 1 file: the join of its defs' kinds, so the loop ends:
                    // functions by their union, else Cell over Ref over Fn over Value
                    let rank = |k: &GKind| match k {
                        GKind::Value => 0,
                        GKind::Fn(_) => 1,
                        GKind::Ref => 2,
                        GKind::Cell => 3,
                    };
                    let kind = match (kinds.get(&key), kind) {
                        (Some(GKind::Fn(a)), GKind::Fn(b)) => GKind::Fn(Sig { eff: a.eff || b.eff, called: a.called.union(&b.called).cloned().collect() }),
                        (Some(old), k) if rank(old) > rank(&k) => old.clone(),
                        (_, k) => k,
                    };
                    if kinds.get(&key) != Some(&kind) {
                        kinds.insert(key, kind);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            // a call sees the joined kind wherever it is: defs of 1 global that differ are refused,
            // but a pure function and a value (a call of data fails either way)
            let pure = |k: &GKind| matches!(k, GKind::Value | GKind::Fn(Sig { eff: false, .. }));
            let same = |a: &GKind, b: &GKind| match (a, b) {
                (GKind::Fn(a), GKind::Fn(b)) => a.eff == b.eff,
                (a, b) => a == b || (pure(a) && pure(b)),
            };
            let mut bad: Vec<_> = defs.iter().filter(|(_, ks)| ks.iter().any(|k| !same(k, &ks[0]))).map(|((p, n), _)| (p, n)).collect();
            bad.sort();
            return match bad.first() {
                Some((p, n)) => Err(format!("{}: {n} is defined twice, as values of different kinds, not mapped", p.display())),
                None => Ok(()),
            };
        }
    }
}

/// every copy --canon maps is its original: the same text, importing the same files up to copies,
/// and the original another transpiled tree's or an own file transpiled here
fn check_copies(args: &Args, loader: &Loader) -> Res<()> {
    let canonical = |p: PathBuf| args.original(&p).unwrap_or(p);
    // the imported files (canonical) and the text without the import paths' strings
    let imports = |p: &Path, text: &str| -> Res<(Vec<PathBuf>, Vec<u8>)> {
        let (_, ast) = mm1_parser::parse(Arc::new(LinedString::from(text.to_string())), None);
        let (mut rest, mut at) = (vec![], 0);
        for (sp, _) in &ast.imports {
            rest.extend_from_slice(&text.as_bytes()[at..sp.start]);
            at = sp.end;
        }
        rest.extend_from_slice(&text.as_bytes()[at..]);
        let files = ast
            .imports
            .iter()
            .map(|(_, f)| {
                let f = std::str::from_utf8(f).map_err(|e| e.to_string())?;
                let i = p.parent().expect("a file has a directory").join(f);
                Ok(canonical(fs::canonicalize(&i).map_err(|e| format!("{}: {e}", i.display()))?))
            })
            .collect::<Res<_>>()?;
        Ok((files, rest))
    };
    for p in &loader.order {
        let Some(o) = args.original(p) else { continue };
        let at = |e: String| format!("{}, a copy of {}: {e}", p.display(), o.display());
        let text = fs::read_to_string(&o).map_err(|e| at(e.to_string()))?;
        let (copy_files, copy_rest) = imports(p, &loader.files[p].ast.source).map_err(at)?;
        let (files, rest) = imports(&o, &text).map_err(at)?;
        if copy_rest != rest {
            return Err(at("a different text".into()));
        }
        if copy_files != files {
            return Err(at("other imports".into()));
        }
        match args.place(&o) {
            Some(Place::Extern(_)) => {}
            Some(Place::Own) if loader.files.contains_key(&o) => {}
            _ => return Err(at("the original is neither another transpiled tree's nor transpiled here".into())),
        }
    }
    Ok(())
}

fn run() -> Res<()> {
    let args = parse_args()?;
    let mut loader = Loader::default();
    let mut proofs = Proofs::default();
    for root in &args.roots {
        loader.load(root)?;
        mmu_proofs(&loader.envs[root], &mut proofs, |n| listed(&args.explicit, n) || listed(&args.frozen_proof, n))?;
    }
    check_copies(&args, &loader)?;
    let own_files: Vec<PathBuf> =
        loader.order.iter().filter(|p| args.place(p) == Some(Place::Own) && args.original(p).is_none()).cloned().collect();
    // Lisp globals of own and extern files by defining file; ported tactics are (core mm1)'s
    let mut globals = Globals {
        defined: HashMap::new(),
        imports: HashMap::new(),
        unequal: HashSet::new(),
        body_refs: HashMap::new(),
        external: HashSet::new(),
        resolved: RefCell::default(),
        kinds: RefCell::default(),
        variadic: HashSet::new(),
    };
    // the first definition of each global as norm_lisp writes it
    let mut first: HashMap<String, String> = HashMap::new();
    // (file, global) → whether its last def there has a rest parameter
    let mut mixed: HashMap<(PathBuf, String), bool> = HashMap::new();
    for p in &loader.order {
        if !matches!(args.place(p), Some(Place::Own | Place::Extern(_))) {
            continue;
        }
        let imports = loader.files[p]
            .ast
            .imports
            .iter()
            .map(|(_, f)| {
                let f = std::str::from_utf8(f).map_err(|e| e.to_string())?;
                fs::canonicalize(p.parent().expect("a directory").join(f)).map_err(|e| e.to_string())
            })
            .collect::<Res<Vec<_>>>()?;
        globals.imports.insert(p.clone(), imports.into_iter().filter(|i| matches!(args.place(i), Some(Place::Own | Place::Extern(_)))).collect());
        let text = loader.files[p].ast.source.as_bytes();
        let name = |x: &SExpr| String::from_utf8_lossy(&text[x.span.start..x.span.end]).into_owned();
        // the globals bound so far: own defs, and the imports met so far
        let (mut own, mut seen) = (HashSet::new(), vec![]);
        for stmt in &loader.files[p].ast.stmts {
            let es = match undoc(&stmt.k).1 {
                StmtKind::Do(es) => es,
                StmtKind::Import(_, f) => {
                    let f = std::str::from_utf8(f).map_err(|e| e.to_string())?;
                    let i = fs::canonicalize(p.parent().expect("a directory").join(f)).map_err(|e| e.to_string())?;
                    if globals.imports[p].contains(&i) {
                        seen.push(i);
                    }
                    continue;
                }
                _ => continue,
            };
            for e in es {
                let e = match &e.k {
                    SExprKind::DocComment(_, x) => &**x,
                    _ => e,
                };
                let SExprKind::List(xs) = &e.k else { continue };
                if xs.len() < 2 || name(&xs[0]) != "def" {
                    continue;
                }
                let n = match &xs[1].k {
                    SExprKind::List(sig) | SExprKind::DottedList(sig, _) if !sig.is_empty() => name(&sig[0]),
                    _ => name(&xs[1]),
                };
                if PORTED_DEFS.iter().any(|(d, _)| *d == n) {
                    continue;
                }
                // apply spreads into a function of variable arity: every def of it must be one
                let dotted = matches!(xs[1].k, SExprKind::DottedList(..));
                let key = (p.clone(), n.clone());
                if dotted {
                    globals.variadic.insert(key.clone());
                }
                if mixed.insert(key, dotted).is_some_and(|d| d != dotted) {
                    return Err(format!("{}: {n} is defined with and without a rest parameter, not mapped", p.display()));
                }
                let mut norm = String::new();
                norm_lisp(text, e, false, &mut norm);
                match first.get(&n) {
                    Some(old) if *old != norm => {
                        globals.unequal.insert(n.clone());
                    }
                    Some(_) => {}
                    None => {
                        first.insert(n.clone(), norm);
                    }
                }
                let mut idents = BTreeSet::new();
                idents_in(text, &xs[2..], &mut idents);
                idents.retain(|r| !own.contains(r) && !globals.bound_by(&seen, r));
                own.insert(n.clone());
                globals.body_refs.entry((p.clone(), n.clone())).or_default().extend(idents);
                let defs = globals.defined.entry(n).or_default();
                if !defs.contains(p) {
                    defs.push(p.clone());
                }
            }
        }
    }
    for root in &args.roots {
        for d in &loader.envs[root].data().0 {
            if let Some(l) = d.lisp() {
                if let Some((fsp, _)) = l.src() {
                    if matches!(args.place(fsp.file.path()), Some(Place::Frozen(_))) {
                        globals.external.insert(d.name().to_string());
                    }
                }
            }
        }
    }
    analyze(&args, &loader, &globals)?;
    let out = Out { args: &args, loader: &loader, proofs: &proofs, globals: &globals };
    let mut report = String::new();
    let mut names = vec![];
    let mut total = Counts::default();
    let mut all_constructs: BTreeMap<String, usize> = BTreeMap::new();
    for p in &own_files {
        let mut counts = Counts::default();
        let mut constructs = BTreeMap::new();
        let text = out.file(p, &mut counts, &mut constructs, &mut names)?;
        let rel = out.rel(p);
        let dest = args.out.join(rel.replace(".mm1", ".scm"));
        fs::create_dir_all(dest.parent().expect("a directory")).map_err(|e| e.to_string())?;
        fs::write(&dest, text).map_err(|e| format!("{}: {e}", dest.display()))?;
        let c = &counts;
        let _ = writeln!(
            report,
            "file {rel} lines-in {} lines-out {} defs {} theorems {} lisp-defs {} source {} explicit {} frozen-proof {}",
            c.lines_in, c.lines_out, c.defs, c.theorems, c.lisp_defs, c.source, c.explicit, c.frozen
        );
        for (k, n) in &constructs {
            *all_constructs.entry(k.clone()).or_default() += n;
        }
        total.lines_in += c.lines_in;
        total.lines_out += c.lines_out;
        total.defs += c.defs;
        total.theorems += c.theorems;
        total.lisp_defs += c.lisp_defs;
        total.source += c.source;
        total.explicit += c.explicit;
        total.frozen += c.frozen;
    }
    for (k, n) in &all_constructs {
        let _ = writeln!(report, "construct {n} {k}");
    }
    let c = &total;
    let _ = writeln!(
        report,
        "total files {} lines-in {} lines-out {} defs {} theorems {} lisp-defs {} source {} explicit {} frozen-proof {}",
        own_files.len(),
        c.lines_in,
        c.lines_out,
        c.defs,
        c.theorems,
        c.lisp_defs,
        c.source,
        c.explicit,
        c.frozen
    );
    // the declarations of the other transpiled trees the closure imports, for the statement comparison
    for p in loader.order.iter().filter(|p| matches!(args.place(p), Some(Place::Extern(_)))) {
        let ast = &loader.files[p].ast;
        let file = args.source_name(p);
        for stmt in &ast.stmts {
            let k = undoc(&stmt.k).1;
            if let StmtKind::Decl(d) = k {
                names.push(format!("{file} {}", String::from_utf8_lossy(&ast.source.as_bytes()[d.id.start..d.id.end])));
            }
        }
    }
    if let Some(p) = &args.names {
        fs::write(p, names.iter().map(|n| format!("{n}\n")).collect::<String>()).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    for n in args.explicit.iter().chain(&args.frozen_proof) {
        if n != "*" && !proofs.thms.contains_key(n) {
            return Err(format!("{n} is listed for a fallback but is no theorem"));
        }
    }
    match &args.report {
        Some(p) => fs::write(p, &report).map_err(|e| format!("{}: {e}", p.display()))?,
        None => print!("{report}"),
    }
    let unmapped: Vec<_> = all_constructs.keys().filter(|k| k.starts_with("UNMAPPED")).cloned().collect();
    if !unmapped.is_empty() {
        return Err(format!("constructs not mapped: {}", unmapped.join("; ")));
    }
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("mm1-transpile: {e}");
        process::exit(1);
    }
}
