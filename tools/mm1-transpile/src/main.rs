//! mm1-transpile: MM1 proof files to ya-lisp proof files (ELABORATOR.md E12). It elaborates the
//! import closure of a root `.mm1` with mm0-rs, then writes 1 ya-lisp library per `.mm1` under the
//! own directory: declarations become forms of `(core file)`, `= 'proof` a refine term, `do` blocks
//! ya-lisp definitions, imports from outside the own directory frozen MMU libraries. A theorem listed
//! by `--explicit` gets the proof term mm0-rs found, one listed by `--frozen-proof` its MMU proof as
//! it is (a list is the first word of each line; `*` lists every theorem). Whatever a file uses and
//! this does not map is counted per construct in the report
//!
//!   mm1-transpile --root ROOT.mm1 --own DIR --out OUTDIR --name LIB [--frozen MM1 MMU MM0]...
//!     [--explicit FILE] [--frozen-proof FILE] [--report FILE] [--names FILE]

mod sx;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{env, fs, process};

use futures::channel::oneshot;
use futures::executor::block_on;
use mm0_rs::ast::{Ast, Atom, Decl, DeclKind, LocalKind, SExpr, SExprKind, StmtKind, Type as AstType};
use mm0_rs::elab::{ElabResult, ElaborateBuilder};
use mm0_rs::{DeclKey, ElabOptions, FileRef, FrozenEnv, LinedString, Modifiers, Span, TermKind, Type};

use sx::Sx;

type Res<T> = Result<T, String>;

struct Args {
    root: PathBuf,
    own: PathBuf,
    out: PathBuf,
    name: String,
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
    let (mut root, mut own, mut out, mut name, mut report, mut names) = (None, None, None, None, None, None);
    let (mut frozen, mut explicit, mut frozen_proof) = (vec![], HashSet::new(), HashSet::new());
    let canon = |p: &str| fs::canonicalize(p).map_err(|e| format!("{p}: {e}"));
    while let Some(a) = it.next() {
        let mut val = || it.next().ok_or_else(|| format!("{a} takes a value"));
        match a.as_str() {
            "--root" => root = Some(canon(&val()?)?),
            "--own" => own = Some(canon(&val()?)?),
            "--out" => out = Some(PathBuf::from(val()?)),
            "--name" => name = Some(val()?),
            "--report" => report = Some(PathBuf::from(val()?)),
            "--names" => names = Some(PathBuf::from(val()?)),
            "--explicit" => explicit = names_in(&val()?)?,
            "--frozen-proof" => frozen_proof = names_in(&val()?)?,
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
    Ok(Args {
        root: need(root, "--root")?,
        own: need(own, "--own")?,
        out: need(out, "--out")?,
        name: need(name, "--name")?,
        frozen,
        explicit,
        frozen_proof,
        report,
        names,
    })
}

// --Elaboration

struct File {
    ast: Arc<Ast>,
    imports: Vec<PathBuf>,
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
        let mut imports = vec![];
        for (_, f) in &ast.imports {
            let f = std::str::from_utf8(f).map_err(|e| e.to_string())?;
            let p = path.parent().expect("a file has a directory").join(f);
            let p = fs::canonicalize(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            self.load(&p)?;
            imports.push(p);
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
        self.files.insert(path.to_path_buf(), File { ast, imports });
        self.order.push(path.to_path_buf());
        Ok(())
    }
}

// --MMU proofs

/// theorem name → (dummies, proof), as mm0-rs exports them
/// and def name → its dummies, in mm0-rs's order, which its unfoldings follow
fn mmu_proofs(env: &FrozenEnv) -> Res<(HashMap<String, (Sx, Sx)>, HashMap<String, Sx>)> {
    let mut buf = vec![];
    env.export_mmu(&mut buf).map_err(|e| format!("MMU export: {e}"))?;
    let text = String::from_utf8(buf).map_err(|e| e.to_string())?;
    let (mut thms, mut defs) = (HashMap::new(), HashMap::new());
    for item in sx::read_mmu(&text)? {
        let Sx::List(xs, _) = item else { continue };
        let xs = match xs.first() {
            Some(Sx::Atom(a)) if a == "local" => &xs[1..],
            _ => &xs[..],
        };
        match xs {
            [Sx::Atom(k), Sx::Atom(name), _, _, _, dummies, proof] if k == "theorem" => {
                thms.insert(name.clone(), (dummies.clone(), proof.clone()));
            }
            [Sx::Atom(k), Sx::Atom(name), _, _, dummies, _] if k == "def" => {
                defs.insert(name.clone(), dummies.clone());
            }
            _ => {}
        }
    }
    Ok((thms, defs))
}

// --Translation

/// MM1 builtins and their ya-lisp names
const BUILTINS: &[(&str, &str)] = &[
    ("hd", "car"),
    ("tl", "cdr"),
    ("atom?", "symbol?"),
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
    ("=", "="),
    ("<", "<"),
    ("<=", "<="),
    (">", ">"),
    (">=", ">="),
];

/// Lisp globals of frozen imports that (core mm1) ports by hand
const PORTED: &[&str] = &["fresh", "foldl", "verb", "refine-extra-args"];

/// special forms and their ya-lisp heads
const FORMS: &[(&str, &str)] = &[("if", "if"), ("begin", "begin"), ("and", "and"), ("or", "or")];

struct Globals {
    /// Lisp global → the own file defining it
    own: HashMap<String, PathBuf>,
    /// Lisp globals of files outside the own directory
    external: HashSet<String>,
}

struct Tr<'a> {
    text: &'a [u8],
    globals: &'a Globals,
    constructs: &'a mut BTreeMap<String, usize>,
    /// own globals used, from other files
    used: BTreeSet<String>,
    ported: BTreeSet<String>,
    /// own globals the current form refers to
    refs: Vec<String>,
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
        if self.globals.own.contains_key(name) {
            self.used.insert(name.to_string());
            self.refs.push(name.to_string());
            self.count(format!("own lisp global {name}"));
            return Sx::atom(name);
        }
        if self.globals.external.contains(name) {
            if PORTED.contains(&name) {
                self.ported.insert(name.to_string());
                self.count(format!("ported lisp global {name}"));
            } else {
                self.count(format!("UNMAPPED lisp global of a frozen import {name}"));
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
                Ok(if locals.contains(&name) { Sx::atom(name) } else { self.global(&name) })
            }
            SExprKind::List(es) if es.is_empty() => Ok(Sx::atom("'()")),
            SExprKind::List(es) => {
                if self.is_curly(e) {
                    self.count("{x op y} infix");
                }
                let head = self.atom_name(&es[0]);
                match head.as_deref() {
                    Some("quote") if es.len() == 2 => self.quoted(&es[1], locals),
                    Some("def") => self.def(es, locals),
                    Some("fn") if es.len() >= 3 => {
                        self.count("fn");
                        let n = locals.len();
                        let formals = self.formals(&es[1], locals)?;
                        let body = self.body(&es[2..], locals)?;
                        locals.truncate(n);
                        Ok(Sx::list([vec![Sx::atom("lambda"), formals], body].concat()))
                    }
                    Some(h) if FORMS.iter().any(|(f, _)| *f == h) && !locals.iter().any(|l| l == h) => {
                        self.count(h.to_string());
                        let to = FORMS.iter().find(|(f, _)| *f == h).map(|(_, t)| *t).unwrap_or(h);
                        let mut xs = vec![Sx::atom(to)];
                        for x in &es[1..] {
                            xs.push(self.eval(x, locals)?);
                        }
                        Ok(Sx::list(xs))
                    }
                    Some(h @ ("unquote" | ":nfx" | "let" | "letrec" | "match" | "focus" | "have" | "refine"
                    | "set!" | "ref!" | "def!" | "mvar!" | "dummy!" | "get-decl" | "get-mvars" | "get-goals")) => {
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
            locals.push(n.clone());
            Ok(Sx::atom(n))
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
                locals.push(f.clone());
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
                    Sx::List(xs, _) => Sx::list([vec![Sx::atom(&f)], xs].concat()),
                    Sx::Dotted(xs, t) => Sx::Dotted([vec![Sx::atom(&f)], xs].concat(), t),
                    _ => unreachable!(),
                };
                Ok(Sx::list([vec![Sx::atom("define"), sig], body].concat()))
            }
            Some(_) if es.len() == 3 => {
                let x = self.atom_name(&es[1]).ok_or("a def without a name")?;
                let v = self.eval(&es[2], locals)?;
                locals.push(x.clone());
                Ok(Sx::list(vec![Sx::atom("define"), Sx::atom(x), v]))
            }
            _ => Err(format!("a def that is not mapped: {}", self.span(es[0].span))),
        }
    }

    /// 'e: MM1's quote is a quasiquote; a list written with @ keeps it
    fn quoted(&mut self, e: &SExpr, locals: &mut Vec<String>) -> Res<Sx> {
        let mut unquotes = false;
        let x = self.data(e, locals, &mut unquotes)?;
        self.count(if unquotes { "quasiquote" } else { "quote" });
        Ok(Sx::Pre(if unquotes { "`" } else { "'" }, Box::new(x)))
    }

    fn data(&mut self, e: &SExpr, locals: &mut Vec<String>, unquotes: &mut bool) -> Res<Sx> {
        if let Some(l) = self.literal(e) {
            return Ok(l);
        }
        match &e.k {
            SExprKind::Atom(_) => Ok(Sx::atom(self.atom_name(e).expect("an atom"))),
            SExprKind::List(es) if es.len() == 2 && matches!(es[0].k, SExprKind::Atom(Atom::Unquote)) => {
                *unquotes = true;
                self.count("unquote");
                Ok(Sx::Pre(",", Box::new(self.eval(&es[1], locals)?)))
            }
            SExprKind::List(es) if es.len() == 2 && matches!(es[0].k, SExprKind::Atom(Atom::Quote)) => {
                self.count("UNMAPPED quote inside a quote");
                Ok(Sx::Pre("'", Box::new(self.data(&es[1], locals, unquotes)?)))
            }
            SExprKind::List(es) => {
                let at = es.last().is_some_and(|l| {
                    matches!(l.k, SExprKind::List(_)) && self.text.get(l.span.start) == Some(&b'@')
                });
                if at {
                    self.count("@");
                }
                let xs = es.iter().map(|x| self.data(x, locals, unquotes)).collect::<Res<_>>()?;
                Ok(Sx::List(xs, at))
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
}

type DoForm = (Option<String>, Sx, Option<String>, Vec<String>);

/// defines that refer to each other as (define-values (f ...) (letrec ((f v) ...) (values f ...)))
fn letrec(forms: &[DoForm]) -> Res<Sx> {
    let (mut binds, mut names) = (vec![], vec![]);
    for (_, x, name, _) in forms {
        let name = name.clone().ok_or("an expression among defs that refer to each other")?;
        let Sx::List(xs, _) = x else { return Err(format!("{name}: not a define")) };
        let value = match &xs[1] {
            Sx::List(sig, _) => Sx::list([vec![Sx::atom("lambda"), Sx::list(sig[1..].to_vec())], xs[2..].to_vec()].concat()),
            Sx::Dotted(sig, tail) => {
                let formals = if sig.len() == 1 { (**tail).clone() } else { Sx::Dotted(sig[1..].to_vec(), tail.clone()) };
                Sx::list([vec![Sx::atom("lambda"), formals], xs[2..].to_vec()].concat())
            }
            _ => xs[2].clone(),
        };
        binds.push(Sx::list(vec![Sx::atom(&name), value]));
        names.push(Sx::atom(name));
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
    env: &'a FrozenEnv,
    proofs: &'a HashMap<String, (Sx, Sx)>,
    def_dummies: &'a HashMap<String, Sx>,
    globals: &'a Globals,
    own_files: &'a [PathBuf],
}

impl Out<'_> {
    fn rel(&self, p: &Path) -> String {
        p.strip_prefix(&self.args.own).unwrap_or(p).to_string_lossy().into_owned()
    }

    /// (r111 arith rem) for arith/rem.mm1
    fn lib_name(&self, p: &Path) -> String {
        let rel = self.rel(p);
        let stem = rel.strip_suffix(".mm1").unwrap_or(&rel);
        format!("({} {})", self.args.name, stem.replace('/', " "))
    }

    fn prefix(&self, p: &Path) -> String {
        let rel = self.rel(p);
        format!("{}:", rel.strip_suffix(".mm1").unwrap_or(&rel))
    }

    fn file(
        &self, path: &Path, counts: &mut Counts, constructs: &mut BTreeMap<String, usize>, names: &mut Vec<String>,
    ) -> Res<String> {
        let file = &self.loader.files[path];
        let ast = &file.ast;
        let text = ast.source.as_bytes();
        counts.lines_in = ast.source.lines().count();
        let mut tr = Tr { text, globals: self.globals, constructs, used: BTreeSet::new(), ported: BTreeSet::new(), refs: vec![] };
        let mut body = String::new();
        let mut exports: Vec<String> = vec![];
        let mut file_imports: Vec<String> = vec![];
        let mut prev_end = 0;
        let mut own_import_after_decl = false;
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
            let (doc, k) = match &stmt.k {
                StmtKind::DocComment(d, s) => (Some(d.clone()), &s.k),
                k => (None, k),
            };
            if let Some(d) = &doc {
                sx::comment_lines(d, 2, &mut body);
            }
            match k {
                StmtKind::Import(_, f) => {
                    let f = std::str::from_utf8(f).map_err(|e| e.to_string())?;
                    let p = fs::canonicalize(path.parent().expect("a directory").join(f)).map_err(|e| e.to_string())?;
                    if p.starts_with(&self.args.own) {
                        own_import_after_decl |= seen_decl;
                        let pre = self.prefix(&p);
                        file_imports.push(format!("(prefix (only {} F) {pre})", self.lib_name(&p)));
                        let _ = writeln!(body, "\t\t(import-unit F {pre}F)");
                        tr.count("import of an own file");
                    } else {
                        let (_, mmu, mm0) = self
                            .args
                            .frozen
                            .iter()
                            .find(|(m, _, _)| *m == p)
                            .ok_or_else(|| format!("{}: import {f} is neither own nor frozen", self.rel(path)))?;
                        let _ = writeln!(body, "\t\t(frozen F \"{mmu}\" \"{mm0}\")");
                        tr.count("import of a frozen library");
                        // the frozen Lisp's refine hook, ported in (core mm1)
                        if self.globals.external.contains("refine-extra-args") {
                            let _ = writeln!(body, "\t\t(set-option F extra-args refine-extra-args)");
                        }
                    }
                }
                StmtKind::Do(es) => {
                    tr.count("do block");
                    // (doc, form, name defined, own globals it refers to)
                    let mut forms = vec![];
                    for e in es {
                        let (doc, e) = match &e.k {
                            SExprKind::DocComment(d, x) => (Some(d.to_string()), &**x),
                            _ => (None, e),
                        };
                        let is_def = matches!(&e.k, SExprKind::List(xs) if xs.first().and_then(|h| tr.atom_name(h)).as_deref() == Some("def"));
                        if !is_def {
                            tr.count("UNMAPPED top-level expression in do");
                        }
                        let mut locals = vec![];
                        tr.refs.clear();
                        let x = tr.eval(e, &mut locals)?;
                        let name = if is_def { locals.first().cloned() } else { None };
                        if let Some(n) = &name {
                            counts.lisp_defs += 1;
                            exports.push(n.clone());
                        }
                        forms.push((doc, x, name, std::mem::take(&mut tr.refs)));
                    }
                    // ya-lisp binds a top-level name for the forms after it only: defs that refer to
                    // a later one of the block share 1 letrec
                    let mut i = 0;
                    while i < forms.len() {
                        let later = |k: usize, forms: &[DoForm]| {
                            forms[k].3.iter().filter_map(|r| forms.iter().rposition(|f| f.2.as_ref() == Some(r))).max().unwrap_or(0)
                        };
                        let mut end = i;
                        let mut k = i;
                        while k <= end {
                            end = end.max(later(k, &forms));
                            k += 1;
                        }
                        for (doc, ..) in &forms[i..=end] {
                            if let Some(d) = doc {
                                sx::comment_lines(d, 2, &mut body);
                            }
                        }
                        let x = if end == i {
                            forms[i].1.clone()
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
                    let s = self.decl(d, text, &mut tr, counts)?;
                    body.push_str(&s);
                }
                _ => {
                    tr.count("UNMAPPED statement");
                    return Err(format!("{}: a statement that is not mapped at byte {}", self.rel(path), stmt.span.start));
                }
            }
        }
        if own_import_after_decl {
            return Err(format!("{}: an import after a declaration", self.rel(path)));
        }
        // Lisp globals from other own files, by the file defining them
        let mut by_file: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for g in &tr.used {
            let def = &self.globals.own[g];
            if def != path {
                by_file.entry(self.lib_name(def)).or_default().push(g.clone());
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

    fn decl(&self, d: &Decl, text: &[u8], tr: &mut Tr<'_>, counts: &mut Counts) -> Res<String> {
        let env = self.env;
        let name = std::str::from_utf8(&text[d.id.start..d.id.end]).map_err(|e| e.to_string())?.to_string();
        let a = env.get_atom(name.as_bytes()).ok_or_else(|| format!("{name} not in the environment"))?;
        let mut out = String::new();
        match (d.k, env.data()[a].decl()) {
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
                match self.def_dummies.get(&name) {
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
                let source = d.bis.iter().filter(|b| b.kind == LocalKind::Dummy).count();
                if source != dummies.len() {
                    return Err(format!("{name}: {source} dummies in the source, {} elaborated", dummies.len()));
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
                let (rs, rdeps) = term.ret;
                let ret = if rdeps == 0 {
                    Sx::atom(env.sort(rs).name.to_string())
                } else {
                    return Err(format!("{name}: a def type with dependencies"));
                };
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
            (DeclKind::Thm, Some(DeclKey::Thm(t))) => {
                counts.theorems += 1;
                tr.count("theorem declaration");
                let thm = env.thm(t);
                let vis = if thm.vis.contains(Modifiers::PUB) { "pub " } else { "" };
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
                    _ => return Err(format!("{name}: a theorem without a formula")),
                };
                let proof = if listed(&self.args.frozen_proof, &name) || listed(&self.args.explicit, &name) {
                    let (dummies, p) = self.proofs.get(&name).ok_or_else(|| format!("{name}: no MMU proof"))?;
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
                    tr.eval(v, &mut vec![])?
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
    loader.load(&args.root)?;
    let env = loader.envs[&args.root].clone();
    let (proofs, def_dummies) = mmu_proofs(&env)?;
    let own_files: Vec<PathBuf> = loader.order.iter().filter(|p| p.starts_with(&args.own)).cloned().collect();
    // Lisp globals by defining file
    let mut globals = Globals { own: HashMap::new(), external: HashSet::new() };
    for p in &own_files {
        for stmt in &loader.files[p].ast.stmts {
            if let StmtKind::Do(es) = &stmt.k {
                for e in es {
                    let e = match &e.k {
                        SExprKind::DocComment(_, x) => &**x,
                        _ => e,
                    };
                    if let SExprKind::List(xs) = &e.k {
                        let text = loader.files[p].ast.source.as_bytes();
                        let name = |x: &SExpr| String::from_utf8_lossy(&text[x.span.start..x.span.end]).into_owned();
                        if xs.len() >= 2 && name(&xs[0]) == "def" {
                            let n = match &xs[1].k {
                                SExprKind::List(sig) | SExprKind::DottedList(sig, _) if !sig.is_empty() => name(&sig[0]),
                                _ => name(&xs[1]),
                            };
                            if let Some(old) = globals.own.insert(n.clone(), p.clone()) {
                                return Err(format!("{n} defined twice: {} and {}", old.display(), p.display()));
                            }
                        }
                    }
                }
            }
        }
    }
    for d in &env.data().0 {
        if let Some(l) = d.lisp() {
            if let Some((fsp, _)) = l.src() {
                if !fsp.file.path().starts_with(&args.own) {
                    globals.external.insert(d.name().to_string());
                }
            }
        }
    }
    let out = Out { args: &args, loader: &loader, env: &env, proofs: &proofs, def_dummies: &def_dummies, globals: &globals, own_files: &own_files };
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
    if let Some(p) = &args.names {
        fs::write(p, names.iter().map(|n| format!("{n}\n")).collect::<String>()).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    for n in args.explicit.iter().chain(&args.frozen_proof) {
        if n != "*" && !proofs.contains_key(n) {
            return Err(format!("{n} is listed for a fallback but is no theorem"));
        }
    }
    match &args.report {
        Some(p) => fs::write(p, &report).map_err(|e| format!("{}: {e}", p.display()))?,
        None => print!("{report}"),
    }
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("mm1-transpile: {e}");
        process::exit(1);
    }
}
