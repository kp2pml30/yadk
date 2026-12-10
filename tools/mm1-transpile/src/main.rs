//! mm1-transpile: MM1 proof files to ya-lisp proof files (ELABORATOR.md E12). It elaborates the
//! import closures of root `.mm1` files with mm0-rs, then writes 1 ya-lisp library per `.mm1` under
//! the own directory: declarations become forms of `(core file)`, `= 'proof` a refine term, `do`
//! blocks ya-lisp definitions. An import of a file under an `--extern` directory is the library of
//! another transpiled tree, named by that directory's prefix; one of a `--frozen` file a frozen MMU
//! library. A theorem listed by `--explicit` gets the proof term mm0-rs found, one listed by
//! `--frozen-proof` its MMU proof as it is (a list is the first word of each line; `*` lists every
//! theorem). Every construct used is counted in the report; one this does not map is an error
//!
//!   mm1-transpile --root ROOT.mm1... --own DIR --out OUTDIR --name LIB [--extern DIR PREFIX]...
//!     [--frozen MM1 MMU MM0]... [--explicit FILE] [--frozen-proof FILE] [--report FILE] [--names FILE]

mod sx;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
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

type Res<T> = Result<T, String>;

struct Args {
    roots: Vec<PathBuf>,
    own: PathBuf,
    out: PathBuf,
    name: String,
    /// a directory of another transpiled tree (canonical) → the words its library names start with
    externs: Vec<(PathBuf, String)>,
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

fn parse_args() -> Res<Args> {
    let mut it = env::args().skip(1);
    let (mut own, mut out, mut name, mut report, mut names) = (None, None, None, None, None);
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
            "--extern" => {
                let dir = canon(&val()?)?;
                externs.push((dir, val()?));
            }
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
    Ok(Args {
        roots,
        own: need(own, "--own")?,
        out: need(out, "--out")?,
        name: need(name, "--name")?,
        externs,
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
    /// the innermost --extern directory holding p, else the own directory, else a --frozen file
    fn place(&self, p: &Path) -> Option<Place> {
        let ext = self
            .externs
            .iter()
            .enumerate()
            .filter(|(_, (d, _))| p.starts_with(d))
            .max_by_key(|(_, (d, _))| d.components().count());
        if let Some((i, _)) = ext {
            return Some(Place::Extern(i));
        }
        if p.starts_with(&self.own) {
            return Some(Place::Own);
        }
        self.frozen.iter().position(|(m, _, _)| m == p).map(Place::Frozen)
    }

    /// the words of the library of an own or extern file: (r111 arith rem) for arith/rem.mm1
    fn lib_words(&self, p: &Path) -> Vec<String> {
        let (base, prefix) = match self.place(p) {
            Some(Place::Extern(i)) => (&self.externs[i].0, self.externs[i].1.clone()),
            _ => (&self.own, self.name.clone()),
        };
        let rel = p.strip_prefix(base).unwrap_or(p).to_string_lossy().into_owned();
        let stem = rel.strip_suffix(".mm1").unwrap_or(&rel);
        prefix.split_whitespace().map(str::to_string).chain(stem.split('/').map(str::to_string)).collect()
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

/// theorem name → (dummies, proof), as mm0-rs exports them
/// and def name → its dummies, in mm0-rs's order, which its unfoldings follow
type Proofs = (HashMap<String, (Sx, Sx)>, HashMap<String, Sx>);

/// the proofs of env added to acc; a name 2 roots export differently is an error
fn mmu_proofs(env: &FrozenEnv, acc: &mut Proofs) -> Res<()> {
    let mut buf = vec![];
    env.export_mmu(&mut buf).map_err(|e| format!("MMU export: {e}"))?;
    let text = String::from_utf8(buf).map_err(|e| e.to_string())?;
    let (thms, defs) = acc;
    for item in sx::read_mmu(&text)? {
        let Sx::List(xs, _) = item else { continue };
        let xs = match xs.first() {
            Some(Sx::Atom(a)) if a == "local" => &xs[1..],
            _ => &xs[..],
        };
        let differs = |a: &Sx, b: &Sx| a.flat_string() != b.flat_string();
        match xs {
            [Sx::Atom(k), Sx::Atom(name), _, _, _, dummies, proof] if k == "theorem" => {
                if let Some((d, p)) = thms.get(name) {
                    if differs(d, dummies) || differs(p, proof) {
                        return Err(format!("theorem {name}: 2 roots prove it differently"));
                    }
                }
                thms.insert(name.clone(), (dummies.clone(), proof.clone()));
            }
            [Sx::Atom(k), Sx::Atom(name), _, _, dummies, _] if k == "def" => {
                if defs.get(name).is_some_and(|d| differs(d, dummies)) {
                    return Err(format!("def {name}: 2 roots give it different dummies"));
                }
                defs.insert(name.clone(), dummies.clone());
            }
            _ => {}
        }
    }
    Ok(())
}

// --Translation

/// MM1 builtins and their ya-lisp names; mm1-… are (core mm1)'s, refine (core file)'s
const BUILTINS: &[(&str, &str)] = &[
    ("hd", "car"),
    ("tl", "cdr"),
    ("atom?", "mm1-atom?"),
    ("null?", "null?"),
    ("pair?", "pair?"),
    ("list", "list"),
    ("cons", "cons"),
    ("append", "append"),
    ("map", "map"),
    ("not", "not"),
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
    ("refine", "refine"),
];

/// MM1 tactics of own or extern do blocks that (core mm1) ports by hand, with the source each was
/// ported from, whitespace collapsed: a changed source is an error, not a stale port. verb is only
/// used by refine-extra-args
const PORTED_DEFS: &[(&str, &str)] = &[
    ("verb", "(def (verb e) (copy-span e (list ':verb e)))"),
    (
        "fresh",
        concat!(
            "(def (fresh pf) (refine pf) (def n (ref! 0)) (map (fn (v) (set! n {n + 1}) (set! v (dummy! (string->atom ",
            "(string-append \"aux\" (->string n))) (match v @ (mvar s _) s)))) (get-mvars)))"
        ),
    ),
    (
        "refine-extra-args",
        concat!(
            "(def (refine-extra-args refine tgt e . ps) @ refine tgt (foldl ps (verb e) @ fn (acc p2) @ copy-span e ",
            "'(ax_mp ,p2 ,acc)))"
        ),
    ),
];

/// the ported tactics (core mm1) exports
const PROVIDED: &[&str] = &["fresh", "foldl", "refine-extra-args"];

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
}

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

struct Tr<'a> {
    text: &'a [u8],
    /// the file translated
    file: &'a Path,
    globals: &'a Globals,
    constructs: &'a mut BTreeMap<String, usize>,
    /// Lisp globals used, from other files
    used: BTreeSet<String>,
    /// globals the current form refers to
    refs: Vec<String>,
    /// the global the current top-level def defines again: its body refers to the earlier one
    rebound: Option<String>,
    /// MM1's @ stays in quoted data only while this holds: data only refine reads
    keep_at: bool,
    /// gensym counter of match
    fresh: usize,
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

impl Tr<'_> {
    fn count(&mut self, c: impl Into<String>) {
        *self.constructs.entry(c.into()).or_default() += 1;
    }

    fn span(&self, sp: Span) -> &str {
        std::str::from_utf8(&self.text[sp.start..sp.end]).unwrap_or("?")
    }

    fn atom_name(&self, e: &SExpr) -> Option<String> {
        match e.k {
            SExprKind::Atom(Atom::Ident) => Some(self.span(e.span).to_string()),
            SExprKind::Atom(Atom::Quote) => Some("quote".into()),
            SExprKind::Atom(Atom::Unquote) => Some("unquote".into()),
            SExprKind::Atom(Atom::Nfx) => Some(":nfx".into()),
            _ => None,
        }
    }

    fn global(&mut self, name: &str) -> Sx {
        if self.globals.resolve(self.file, name).is_some() {
            if let Some(why) = self.globals.late_binding(self.file, name) {
                self.count(format!("UNMAPPED late binding: {why}"));
            }
            self.used.insert(name.to_string());
            self.refs.push(name.to_string());
            self.count(format!("lisp global of a transpiled file {name}"));
            return Sx::atom(ident(name));
        }
        if PORTED_DEFS.iter().any(|(n, _)| *n == name) || self.globals.external.contains(name) {
            if PROVIDED.contains(&name) {
                self.count(format!("ported lisp global {name}"));
            } else {
                self.count(format!("UNMAPPED lisp global, not ported {name}"));
            }
            return Sx::atom(name);
        }
        if let Some((_, to)) = BUILTINS.iter().find(|(from, _)| *from == name) {
            self.count(format!("builtin {name}"));
            return Sx::atom(*to);
        }
        self.count(format!("UNMAPPED name {name}"));
        Sx::atom(name)
    }

    fn literal(&mut self, e: &SExpr) -> Option<Sx> {
        Some(match &e.k {
            SExprKind::Number(n) => Sx::atom(n.to_string()),
            SExprKind::String(_) => Sx::atom(self.span(e.span)),
            SExprKind::Bool(b) => Sx::atom(if *b { "#true" } else { "#false" }),
            _ => return None,
        })
    }

    fn is_curly(&self, e: &SExpr) -> bool {
        self.text.get(e.span.start) == Some(&b'{')
    }

    /// e evaluated; locals are the Lisp variables in scope
    fn eval(&mut self, e: &SExpr, locals: &mut Vec<String>) -> Res<Sx> {
        if let Some(l) = self.literal(e) {
            return Ok(l);
        }
        match &e.k {
            SExprKind::Atom(Atom::Ident) => {
                let name = self.span(e.span).to_string();
                Ok(if locals.contains(&name) { Sx::atom(ident(&name)) } else { self.global(&name) })
            }
            SExprKind::List(es) if es.is_empty() => Ok(Sx::atom("'()")),
            SExprKind::List(es) => {
                if self.is_curly(e) {
                    self.count("{x op y} infix");
                }
                let head = self.atom_name(&es[0]);
                let local = |h: &str, locals: &Vec<String>| locals.iter().any(|l| l == h);
                match head.as_deref() {
                    Some("quote") if es.len() == 2 => self.quoted(&es[1], locals),
                    // ,e outside a quote is e, as a theorem's `= ,(proof-generator ...)`
                    Some("unquote") if es.len() == 2 => {
                        self.count("unquote outside a quote");
                        let keep = std::mem::replace(&mut self.keep_at, false);
                        let x = self.eval(&es[1], locals);
                        self.keep_at = keep;
                        x
                    }
                    Some("def") => self.def(es, locals),
                    Some("fn") if es.len() >= 3 => {
                        self.count("fn");
                        let n = locals.len();
                        let formals = self.formals(&es[1], locals)?;
                        let body = self.body(&es[2..], locals)?;
                        locals.truncate(n);
                        Ok(Sx::list([vec![Sx::atom("lambda"), formals], body].concat()))
                    }
                    Some(h @ ("let" | "letrec")) if es.len() >= 3 && !local(h, locals) => self.let_form(h, es, locals),
                    Some("match") if es.len() >= 2 && !local("match", locals) => self.match_form(es, locals),
                    Some(h) if FORMS.iter().any(|(f, _)| *f == h) && !local(h, locals) => {
                        self.count(h.to_string());
                        let to = FORMS.iter().find(|(f, _)| *f == h).map(|(_, t)| *t).unwrap_or(h);
                        let mut xs = vec![Sx::atom(to)];
                        for x in &es[1..] {
                            xs.push(self.eval(x, locals)?);
                        }
                        Ok(Sx::list(xs))
                    }
                    Some(h @ ("unquote" | ":nfx" | "let" | "letrec" | "match" | "focus" | "have" | "set!" | "ref!"
                    | "def!" | "mvar!" | "get-decl" | "get-mvars" | "get-goals" | "copy-span"))
                        if !local(h, locals) =>
                    {
                        self.count(format!("UNMAPPED form {h}"));
                        let mut xs = vec![Sx::atom(h)];
                        for x in &es[1..] {
                            xs.push(self.eval(x, locals)?);
                        }
                        Ok(Sx::list(xs))
                    }
                    _ => {
                        let mut xs = vec![];
                        for x in es {
                            xs.push(self.eval(x, locals)?);
                        }
                        Ok(Sx::list(xs))
                    }
                }
            }
            SExprKind::Formula(f) => {
                self.count("UNMAPPED formula evaluated as Lisp");
                formula_text(self.text, f.0).map(Sx::Atom)
            }
            SExprKind::DocComment(_, x) => self.eval(x, locals),
            _ => {
                self.count("UNMAPPED expression");
                Ok(Sx::atom(self.span(e.span)))
            }
        }
    }

    fn formals(&mut self, e: &SExpr, locals: &mut Vec<String>) -> Res<Sx> {
        let name = |x: &SExpr, locals: &mut Vec<String>| -> Res<Sx> {
            let n = self.atom_name(x).ok_or_else(|| format!("not a formal: {}", self.span(x.span)))?;
            let x = Sx::atom(ident(&n));
            locals.push(n);
            Ok(x)
        };
        match &e.k {
            SExprKind::List(xs) => Ok(Sx::list(xs.iter().map(|x| name(x, locals)).collect::<Res<_>>()?)),
            SExprKind::DottedList(xs, tail) => {
                let xs = xs.iter().map(|x| name(x, locals)).collect::<Res<_>>()?;
                Ok(Sx::Dotted(xs, Box::new(name(tail, locals)?)))
            }
            _ => name(e, locals),
        }
    }

    /// a body: its defs bind for what follows them
    fn body(&mut self, es: &[SExpr], locals: &mut Vec<String>) -> Res<Vec<Sx>> {
        es.iter().map(|x| self.eval(x, locals)).collect()
    }

    /// (def x v) or (def (f x ...) body ...); the name joins locals
    fn def(&mut self, es: &[SExpr], locals: &mut Vec<String>) -> Res<Sx> {
        self.count("def");
        match &es.get(1).map(|e| &e.k) {
            Some(SExprKind::List(sig) | SExprKind::DottedList(sig, _)) if !sig.is_empty() => {
                let f = self.atom_name(&sig[0]).ok_or("a def without a name")?;
                let rebinds = locals.is_empty() && self.rebound.as_ref() == Some(&f);
                if !rebinds {
                    locals.push(f.clone());
                }
                let n = locals.len();
                let formals = match &es[1].k {
                    SExprKind::List(_) => Sx::list(
                        sig[1..].iter().map(|x| self.formals(x, locals)).collect::<Res<_>>()?,
                    ),
                    SExprKind::DottedList(_, tail) => Sx::Dotted(
                        sig[1..].iter().map(|x| self.formals(x, locals)).collect::<Res<_>>()?,
                        Box::new(self.formals(tail, locals)?),
                    ),
                    _ => unreachable!(),
                };
                let body = self.body(&es[2..], locals)?;
                locals.truncate(n);
                let sig = match formals {
                    Sx::List(xs, _) => Sx::list([vec![Sx::atom(ident(&f))], xs].concat()),
                    Sx::Dotted(xs, t) => Sx::Dotted([vec![Sx::atom(ident(&f))], xs].concat(), t),
                    _ => unreachable!(),
                };
                Ok(Sx::list([vec![Sx::atom("define"), sig], body].concat()))
            }
            Some(_) if es.len() == 3 => {
                let x = self.atom_name(&es[1]).ok_or("a def without a name")?;
                let v = self.eval(&es[2], locals)?;
                locals.push(x.clone());
                Ok(Sx::list(vec![Sx::atom("define"), Sx::atom(ident(&x)), v]))
            }
            // (def x e ...): the value of the body e ..., whose defs are local to it
            Some(_) if es.len() > 3 => {
                self.count("def of a body");
                let x = self.atom_name(&es[1]).ok_or("a def without a name")?;
                let n = locals.len();
                let body = self.body(&es[2..], locals)?;
                locals.truncate(n);
                locals.push(x.clone());
                let thunk = Sx::list([vec![Sx::atom("lambda"), Sx::list(vec![])], body].concat());
                Ok(Sx::list(vec![Sx::atom("define"), Sx::atom(ident(&x)), Sx::list(vec![thunk])]))
            }
            _ => Err(format!("a def that is not mapped: ({})", es.iter().map(|e| self.span(e.span)).collect::<Vec<_>>().join(" "))),
        }
    }

    /// MM1's let binds in sequence (let*); letrec binds its names for every value
    fn let_form(&mut self, head: &str, es: &[SExpr], locals: &mut Vec<String>) -> Res<Sx> {
        self.count(head.to_string());
        let SExprKind::List(binds) = &es[1].k else {
            return Err(format!("{head} without a binding list: {}", self.span(es[0].span)));
        };
        let n = locals.len();
        // a binding [x e ...] or, as MM1's def, [(f a ...) e ...] binding f to a function
        let mut pairs = vec![];
        for b in binds {
            let bad = || format!("{head}: not a binding: {}", self.span(b.span));
            let SExprKind::List(xv) = &b.k else { return Err(bad()) };
            if xv.len() < 2 {
                return Err(bad());
            }
            let (x, sig) = match &xv[0].k {
                SExprKind::List(sig) | SExprKind::DottedList(sig, _) if !sig.is_empty() => (self.atom_name(&sig[0]), Some(&xv[0])),
                _ => (self.atom_name(&xv[0]), None),
            };
            pairs.push((x.ok_or_else(bad)?, sig, &xv[1..]));
        }
        let mut out = vec![];
        if head == "letrec" {
            locals.extend(pairs.iter().map(|(x, ..)| x.clone()));
        }
        for (x, sig, body) in pairs {
            let m = locals.len();
            let formals = match sig.map(|s| &s.k) {
                Some(SExprKind::List(s)) => {
                    self.count("let binding a function");
                    Some(Sx::list(s[1..].iter().map(|a| self.formals(a, locals)).collect::<Res<_>>()?))
                }
                Some(SExprKind::DottedList(s, tail)) => {
                    self.count("let binding a function");
                    let xs = s[1..].iter().map(|a| self.formals(a, locals)).collect::<Res<_>>()?;
                    let tail = self.formals(tail, locals)?;
                    Some(if s.len() == 1 { tail } else { Sx::Dotted(xs, Box::new(tail)) })
                }
                _ => None,
            };
            let v = match (formals, body) {
                (None, [v]) => self.eval(v, locals)?,
                (None, _) => Sx::list(vec![Sx::list([vec![Sx::atom("lambda"), Sx::list(vec![])], self.body(body, locals)?].concat())]),
                (Some(f), _) => Sx::list([vec![Sx::atom("lambda"), f], self.body(body, locals)?].concat()),
            };
            locals.truncate(m);
            if head == "let" {
                locals.push(x.clone());
            }
            out.push(Sx::list(vec![Sx::atom(ident(&x)), v]));
        }
        let body = self.body(&es[2..], locals)?;
        locals.truncate(n);
        let to = if head == "let" { "let*" } else { "letrec" };
        Ok(Sx::list([vec![Sx::atom(to), Sx::list(out)], body].concat()))
    }

    /// (match e [PAT BODY ...] ...) as a cond over the value; no arm matching is an error, as in MM1
    fn match_form(&mut self, es: &[SExpr], locals: &mut Vec<String>) -> Res<Sx> {
        self.count("match");
        let v = format!("%m{}", self.fresh);
        self.fresh += 1;
        let e = self.eval(&es[1], locals)?;
        let mut arms = vec![];
        for arm in &es[2..] {
            let SExprKind::List(xs) = &arm.k else {
                return Err(format!("match: not an arm: {}", self.span(arm.span)));
            };
            if xs.is_empty() {
                return Err("match: an empty arm".into());
            }
            let (mut tests, mut binds) = (vec![], vec![]);
            self.pattern(&xs[0], Sx::atom(&v), &mut tests, &mut binds)?;
            let n = locals.len();
            locals.extend(binds.iter().map(|(x, _)| x.clone()));
            let body = self.body(&xs[1..], locals)?;
            locals.truncate(n);
            let test = match tests.len() {
                0 => Sx::atom("#true"),
                1 => tests.pop().expect("1 test"),
                _ => Sx::list([vec![Sx::atom("and")], tests].concat()),
            };
            let body = if binds.is_empty() {
                body
            } else {
                let bs = binds.into_iter().map(|(x, acc)| Sx::list(vec![Sx::atom(ident(&x)), acc])).collect();
                vec![Sx::list([vec![Sx::atom("let*"), Sx::list(bs)], body].concat())]
            };
            arms.push(Sx::list([vec![test], body].concat()));
        }
        arms.push(Sx::list(vec![
            Sx::atom("else"),
            Sx::list(vec![Sx::atom("error"), Sx::atom("\"match: no arm matches\""), Sx::atom(&v)]),
        ]));
        Ok(Sx::list(vec![
            Sx::atom("let"),
            Sx::list(vec![Sx::list(vec![Sx::atom(&v), e])]),
            Sx::list([vec![Sx::atom("cond")], arms].concat()),
        ]))
    }

    /// the tests and bindings of pattern p on the value at acc
    fn pattern(&mut self, p: &SExpr, acc: Sx, tests: &mut Vec<Sx>, binds: &mut Vec<(String, Sx)>) -> Res<()> {
        let call = |f: &str, xs: Vec<Sx>| Sx::list([vec![Sx::atom(f)], xs].concat());
        if let Some(l) = self.literal(p) {
            tests.push(call("equal?", vec![acc, l]));
            return Ok(());
        }
        match &p.k {
            SExprKind::Atom(Atom::Ident) => {
                let x = self.span(p.span).to_string();
                if x != "_" {
                    binds.push((x, acc));
                }
                Ok(())
            }
            SExprKind::List(xs) if xs.len() == 2 && matches!(xs[0].k, SExprKind::Atom(Atom::Quote)) => {
                let mut unquotes = false;
                let d = self.data(&xs[1], &mut vec![], &mut unquotes)?;
                if unquotes {
                    return Err(format!("match: an unquote in a quoted pattern: {}", self.span(p.span)));
                }
                tests.push(call("equal?", vec![acc, Sx::Pre("'", Box::new(d))]));
                Ok(())
            }
            SExprKind::List(xs) | SExprKind::DottedList(xs, _)
                if xs.first().and_then(|h| self.atom_name(h)).is_some_and(|h| PATTERN_HEADS.contains(&h.as_str())) =>
            {
                self.count(format!("UNMAPPED match pattern {}", self.span(xs[0].span)));
                Ok(())
            }
            SExprKind::List(xs) | SExprKind::DottedList(xs, _) => {
                let mut acc = acc;
                for x in xs {
                    tests.push(call("pair?", vec![acc.clone()]));
                    self.pattern(x, call("car", vec![acc.clone()]), tests, binds)?;
                    acc = call("cdr", vec![acc]);
                }
                match &p.k {
                    SExprKind::DottedList(_, tail) => self.pattern(tail, acc, tests, binds),
                    _ => {
                        tests.push(call("null?", vec![acc]));
                        Ok(())
                    }
                }
            }
            _ => {
                self.count(format!("UNMAPPED match pattern {}", self.span(p.span)));
                Ok(())
            }
        }
    }

    /// 'e: MM1's quote is a quasiquote
    fn quoted(&mut self, e: &SExpr, locals: &mut Vec<String>) -> Res<Sx> {
        let mut unquotes = false;
        let x = self.data(e, locals, &mut unquotes)?;
        self.count(if unquotes { "quasiquote" } else { "quote" });
        Ok(Sx::Pre(if unquotes { "`" } else { "'" }, Box::new(x)))
    }

    /// quoted data; a list written with MM1's @ is the nested list it reads as, and keeps the @ only
    /// where refine alone reads the data (keep_at)
    fn data(&mut self, e: &SExpr, locals: &mut Vec<String>, unquotes: &mut bool) -> Res<Sx> {
        if let Some(l) = self.literal(e) {
            return Ok(l);
        }
        match &e.k {
            SExprKind::Atom(_) => Ok(Sx::atom(self.atom_name(e).expect("an atom"))),
            SExprKind::List(es) if es.len() == 2 && matches!(es[0].k, SExprKind::Atom(Atom::Unquote)) => {
                *unquotes = true;
                self.count("unquote");
                let keep = std::mem::replace(&mut self.keep_at, false);
                let x = self.eval(&es[1], locals);
                self.keep_at = keep;
                Ok(Sx::Pre(",", Box::new(x?)))
            }
            SExprKind::List(es) if es.len() == 2 && matches!(es[0].k, SExprKind::Atom(Atom::Quote)) => {
                self.count("quote inside a quote");
                Ok(Sx::Pre("'", Box::new(self.data(&es[1], locals, unquotes)?)))
            }
            SExprKind::List(es) => {
                let at = es.last().is_some_and(|l| {
                    matches!(l.k, SExprKind::List(_)) && self.text.get(l.span.start) == Some(&b'@')
                });
                if at {
                    self.count(if self.keep_at { "@ kept for refine" } else { "@ as the nested list" });
                }
                let xs = es.iter().map(|x| self.data(x, locals, unquotes)).collect::<Res<_>>()?;
                Ok(Sx::List(xs, at && self.keep_at))
            }
            SExprKind::DottedList(es, tail) => {
                let xs = es.iter().map(|x| self.data(x, locals, unquotes)).collect::<Res<_>>()?;
                Ok(Sx::Dotted(xs, Box::new(self.data(tail, locals, unquotes)?)))
            }
            SExprKind::Formula(f) => {
                self.count("formula in a quote");
                formula_text(self.text, f.0).map(Sx::Atom)
            }
            SExprKind::DocComment(_, x) => self.data(x, locals, unquotes),
            _ => {
                self.count("UNMAPPED datum");
                Ok(Sx::atom(self.span(e.span)))
            }
        }
    }

    /// a theorem's proof: a quote, or (fresh QUOTE), is data refine alone reads
    fn proof(&mut self, v: &SExpr) -> Res<Sx> {
        let is_quote = |e: &SExpr| matches!(&e.k, SExprKind::List(xs) if xs.len() == 2 && matches!(xs[0].k, SExprKind::Atom(Atom::Quote)));
        self.keep_at = is_quote(v)
            || matches!(&v.k, SExprKind::List(xs) if xs.len() == 2 && self.atom_name(&xs[0]).as_deref() == Some("fresh") && is_quote(&xs[1]));
        let x = self.eval(v, &mut vec![]);
        self.keep_at = false;
        x
    }
}

/// a top-level form of a do block
struct DoForm {
    doc: Option<String>,
    form: Sx,
    /// the global it defines
    name: Option<String>,
    /// globals it refers to that are not bound yet, which MM1 looks up when it runs
    late: Vec<String>,
    /// globals it refers to that are bound already, which MM1 takes as their values now
    bound: Vec<String>,
}

/// the value a define form gives its name
fn define_value(name: &str, x: &Sx) -> Res<Sx> {
    let Sx::List(xs, _) = x else { return Err(format!("{name}: not a define")) };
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
        binds.push(Sx::list(vec![Sx::atom(ident(&name)), define_value(&name, &f.form)?]));
        names.push(Sx::atom(ident(&name)));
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

    /// the prefix an imported file's unit is bound under: R0.2b/library/logic:
    fn prefix(&self, p: &Path) -> String {
        format!("{}:", self.args.lib_words(p)[1..].join("/"))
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
            refs: vec![],
            rebound: None,
            keep_at: false,
            fresh: 0,
        };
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
                        if def_name.is_none() {
                            tr.count("UNMAPPED top-level expression in do");
                        }
                        let bound = |r: &String| own_defs.contains(r) || self.globals.bound_by(&imported, r);
                        let mut locals = vec![];
                        tr.refs.clear();
                        tr.rebound = def_name.clone().filter(&bound);
                        let mut x = tr.eval(e, &mut locals)?;
                        tr.rebound = None;
                        let (bound, late): (Vec<String>, Vec<String>) = std::mem::take(&mut tr.refs).into_iter().partition(bound);
                        // an import's definition used before this file's own: 2 bindings of 1 name in 1 library
                        if let Some(r) = bound.iter().find(|r| !own_defs.contains(*r) && self.globals.resolve(path, r).as_deref() == Some(path)) {
                            return Err(format!("{}: {r} is used before this file defines it again, not mapped", self.rel(path)));
                        }
                        if let Some(n) = &def_name {
                            // a def referring to the definition it replaces
                            if bound.contains(n) {
                                tr.count("def referring to the definition it replaces");
                                let value = Sx::list(vec![
                                    Sx::atom("let"),
                                    Sx::list(vec![Sx::list(vec![Sx::atom(ident(n)), Sx::atom(ident(n))])]),
                                    define_value(n, &x)?,
                                ]);
                                x = Sx::list(vec![Sx::atom("define"), Sx::atom(ident(n)), value]);
                            }
                            counts.lisp_defs += 1;
                            if own_defs.insert(n.clone()) {
                                exports.push(ident(n));
                            }
                        }
                        forms.push(DoForm { doc, form: x, name: def_name, late, bound });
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
                        let x = if end == i {
                            forms[i].form.clone()
                        } else {
                            tr.count("mutually recursive defs as 1 letrec");
                            letrec(&forms[i..=end])?
                        };
                        let _ = writeln!(body, "\t\t{}", x.pretty_string(2));
                        i = end + 1;
                    }
                }
                StmtKind::Decl(d) => {
                    seen_decl = true;
                    names.push(format!("{} {}", self.rel(path), String::from_utf8_lossy(&text[d.id.start..d.id.end])));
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
        for g in &tr.used {
            let def = self.globals.resolve(path, g).expect("a used global resolves");
            if def != path {
                by_file.entry(self.lib_name(&def)).or_default().push(ident(g));
            }
        }
        // later imports win: (core file)'s sort and (core mm1)'s foldl and exact over Owl's
        let mut imports = vec!["(owl toplevel)".to_string(), "(core file)".to_string(), "(core mm1)".to_string()];
        imports.extend(file_imports);
        imports.extend(by_file.into_iter().map(|(lib, gs)| format!("(only {lib} {})", gs.join(" "))));
        let mut out = String::new();
        let rel = self.rel(path);
        let _ = writeln!(out, "# Transpiled from {rel} by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit");
        let _ = writeln!(out, "(define-library {}", self.lib_name(path));
        let _ = writeln!(out, "\t(import {})", imports.join("\n\t\t"));
        let _ = writeln!(out, "\t(export {})", [vec!["F".to_string()], exports].concat().join(" "));
        let _ = writeln!(out, "\t(begin");
        let _ = writeln!(out, "\t\t(define F (unit \"{rel}\"))");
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
    fn assertion(&self, env: &FrozenEnv, name: &str, d: &Decl, text: &[u8], t: mm0_rs::ThmId) -> Res<(Vec<Sx>, String)> {
        let thm = env.thm(t);
        let mut groups = binder_groups(env, &thm.args)?;
        let hyp_texts: Vec<String> = d
            .bis
            .iter()
            .filter_map(|b| match &b.ty {
                Some(AstType::Formula(f)) => Some(formula_text(text, f.0)),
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
                match self.proofs.1.get(&name) {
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
                    (TermKind::Def(Some(_)), Some(SExpr { k: SExprKind::Formula(f), .. })) => formula_text(text, f.0)?,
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
                let (groups, stmt) = self.assertion(env, &name, d, text, t)?;
                let head = Sx::list(vec![Sx::atom("axiom"), Sx::atom("F"), Sx::atom(&name), Sx::list(groups)]);
                head_line(&mut out, &head, &stmt);
            }
            (DeclKind::Thm, Some(DeclKey::Thm(t))) => {
                counts.theorems += 1;
                tr.count("theorem declaration");
                let vis = if env.thm(t).vis.contains(Modifiers::PUB) { "pub " } else { "" };
                let (groups, stmt) = self.assertion(env, &name, d, text, t)?;
                let proof = if listed(&self.args.frozen_proof, &name) || listed(&self.args.explicit, &name) {
                    let (dummies, p) = self.proofs.0.get(&name).ok_or_else(|| format!("{name}: no MMU proof"))?;
                    let (f, n) = if listed(&self.args.frozen_proof, &name) {
                        counts.frozen += 1;
                        ("frozen-proof", "frozen MMU proof")
                    } else {
                        counts.explicit += 1;
                        ("exact", "explicit term")
                    };
                    tr.count(n);
                    Sx::list(vec![Sx::atom(f), Sx::Pre("'", Box::new(dummies.clone())), Sx::Pre("'", Box::new(p.clone()))])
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

fn run() -> Res<()> {
    let args = parse_args()?;
    let mut loader = Loader::default();
    let mut proofs: Proofs = (HashMap::new(), HashMap::new());
    for root in &args.roots {
        loader.load(root)?;
        mmu_proofs(&loader.envs[root], &mut proofs)?;
    }
    let own_files: Vec<PathBuf> = loader.order.iter().filter(|p| args.place(p) == Some(Place::Own)).cloned().collect();
    // Lisp globals of own and extern files by defining file; ported tactics are (core mm1)'s
    let mut globals = Globals {
        defined: HashMap::new(),
        imports: HashMap::new(),
        unequal: HashSet::new(),
        body_refs: HashMap::new(),
        external: HashSet::new(),
        resolved: RefCell::default(),
    };
    // the first definition of each global as norm_lisp writes it
    let mut first: HashMap<String, String> = HashMap::new();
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
        let file = format!("{}.mm1", args.lib_words(p)[1..].join("/"));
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
        if n != "*" && !proofs.0.contains_key(n) {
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
