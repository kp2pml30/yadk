//! MM1 Lisp to ya-lisp (ELABORATOR.md E12.3, E12.4). Pure code is written as it is; code that reads
//! or changes MM1's hidden state (the environment, refs and atom maps, the goals) is written as a
//! tactic of (core tactic): a procedure from the state to a result, bound left to right as MM1
//! evaluates it (tac-bind). An effectful function returns such a tactic; passed as a value it is
//! wrapped (mm1-efn F), and whoever calls a function it was given calls it by mm1-call when that
//! function may be effectful

use super::*;

pub(crate) struct Tr<'a> {
    pub text: &'a [u8],
    /// the file translated
    pub file: &'a Path,
    pub globals: &'a Globals,
    pub constructs: &'a mut BTreeMap<String, usize>,
    /// Lisp globals used, from other files, and those whose %m form is used
    pub used: BTreeSet<String>,
    pub used_m: BTreeSet<String>,
    /// globals the current form refers to
    pub refs: Vec<String>,
    /// the global the current top-level def defines again: its body refers to the earlier one
    pub rebound: Option<String>,
    /// MM1's @ stays in quoted data only while this holds: data only refine reads
    pub keep_at: bool,
    /// gensym counter
    pub fresh: usize,
    /// the called parameters of the functions translated, outermost first
    pub fns: Vec<BTreeSet<usize>>,
}

/// a body: its forms, or the tactic running it
pub(crate) enum Body {
    P(Vec<Sx>),
    E(Sx),
}

/// a def of a body: its name, its value and, while it is pure, the define form written for it
struct Def {
    name: String,
    value: Code,
    form: Sx,
    /// a function, which its own value may call
    func: bool,
    kind: LK,
}

/// what a translation pass records, kept to undo a pass whose result is dropped
pub(crate) struct Snapshot {
    constructs: BTreeMap<String, usize>,
    used: BTreeSet<String>,
    used_m: BTreeSet<String>,
    refs: Vec<String>,
}

/// a top-level form of a do block, translated
pub(crate) struct Top {
    /// the forms written for it, defines or (lisp-step F TACTIC)
    pub forms: Vec<Sx>,
    pub kind: Option<GKind>,
}

fn call(f: &str, xs: Vec<Sx>) -> Sx {
    Sx::list([vec![Sx::atom(f)], xs].concat())
}

fn lambda(formals: Sx, body: Vec<Sx>) -> Sx {
    Sx::list([vec![Sx::atom("lambda"), formals], body].concat())
}

/// a tactic run only when it is: its pure parts evaluate then, in MM1's order
fn lazy(t: Sx) -> Sx {
    call("mm1-lazy", vec![t])
}

/// x as a test: MM1 reads a ref there, so a value that may be one is checked (mm1-truthy); a
/// literal or a call of a predicate is not
fn truth(x: Sx) -> Sx {
    const TESTS: &[&str] = &[
        "mm1-null?", "mm1-pair?", "mm1-equal?", "mm1-def?", "mm1-goal?", "mm1-atom?", "mm1-number?", "mm1-string?", "mm1-mvar?",
        "mm1-ref?", "mm1-fn?", "mm1-not", "=", "<", "<=", ">", ">=", "and", "or",
    ];
    match &x {
        Sx::Atom(a) if a.starts_with('#') || a.starts_with('"') || a.parse::<f64>().is_ok() => x,
        Sx::List(xs, _) if matches!(xs.first(), Some(Sx::Atom(h)) if TESTS.contains(&h.as_str())) => x,
        Sx::Pre(..) => x,
        _ => call("mm1-truthy", vec![x]),
    }
}

fn is_call_of(x: &Sx, f: &str) -> bool {
    matches!(x, Sx::List(xs, _) if matches!(xs.first(), Some(Sx::Atom(h)) if h == f))
}

impl Body {
    /// the tactic giving the value of the body
    fn tac(self) -> Sx {
        match self {
            Body::E(t) => t,
            Body::P(mut forms) => {
                if forms.len() == 1 && !is_call_of(&forms[0], "define") {
                    Code::P(forms.pop().expect("1 form")).tac()
                } else {
                    Code::P(Sx::list(vec![lambda(Sx::list(vec![]), forms)])).tac()
                }
            }
        }
    }
}

impl Tr<'_> {
    pub fn count(&mut self, c: impl Into<String>) {
        *self.constructs.entry(c.into()).or_default() += 1;
    }

    /// the first antiquotation ,e in the formula at sp whose e runs effects: the statement is
    /// mm0-rs's, so e is never run here. A , that starts no expression of effects is notation or pure
    pub fn effectful_antiquote(&mut self, sp: Span) -> Option<String> {
        let text = self.text;
        (sp.start..sp.end.saturating_sub(1)).find_map(|i| {
            if text[i] != b',' {
                return None;
            }
            let mut p = mm1_parser::Parser { source: text, errors: vec![], imports: vec![], idx: i + 1, restart_pos: None };
            let e = p.sexpr().ok()?;
            let snap = self.snapshot();
            self.fns.push(BTreeSet::new());
            let c = self.eval(&e, &mut vec![]);
            self.fns.pop();
            self.restore(snap);
            matches!(c, Ok(Code::E(_))).then(|| self.span(e.span).to_string())
        })
    }

    fn snapshot(&self) -> Snapshot {
        Snapshot { constructs: self.constructs.clone(), used: self.used.clone(), used_m: self.used_m.clone(), refs: self.refs.clone() }
    }

    fn restore(&mut self, s: Snapshot) {
        *self.constructs = s.constructs;
        self.used = s.used;
        self.used_m = s.used_m;
        self.refs = s.refs;
    }

    pub fn span(&self, sp: Span) -> &str {
        std::str::from_utf8(&self.text[sp.start..sp.end]).unwrap_or("?")
    }

    pub fn atom_name(&self, e: &SExpr) -> Option<String> {
        match e.k {
            SExprKind::Atom(Atom::Ident) => Some(self.span(e.span).to_string()),
            SExprKind::Atom(Atom::Quote) => Some("quote".into()),
            SExprKind::Atom(Atom::Unquote) => Some("unquote".into()),
            SExprKind::Atom(Atom::Nfx) => Some(":nfx".into()),
            _ => None,
        }
    }

    fn gensym(&mut self, p: &str) -> String {
        self.fresh += 1;
        format!("%{p}{}", self.fresh)
    }

    fn local<'l>(locals: &'l [Local], name: &str) -> Option<&'l LK> {
        locals.iter().rev().find(|l| l.name == name).map(|l| &l.kind)
    }

    /// whether e names a global function of variable arity, or set-goals
    fn variadic(&self, e: &SExpr, locals: &[Local]) -> bool {
        let SExprKind::Atom(Atom::Ident) = e.k else { return false };
        let x = self.span(e.span);
        Self::local(locals, x).is_none()
            && match self.globals.resolve(self.file, x) {
                Some(def) => self.globals.variadic.contains(&(def, x.to_string())),
                None => x == "set-goals",
            }
    }

    /// what the global name file sees is: a ported tactic, or its def's kind
    pub fn gkind(&self, name: &str) -> Option<GKind> {
        if let Some(def) = self.globals.resolve(self.file, name) {
            return Some(self.globals.kinds.borrow().get(&(def, name.to_string())).cloned().unwrap_or(GKind::Fn(Sig::default())));
        }
        match name {
            "fresh" => Some(GKind::Fn(Sig { eff: true, called: BTreeSet::new() })),
            "foldl" => Some(GKind::Fn(Sig { eff: false, called: [2].into() })),
            _ => None,
        }
    }

    pub fn global(&mut self, name: &str) -> Sx {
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
        if let Some((_, to)) = EFF_BUILTINS.iter().find(|(from, _)| *from == name) {
            self.count(format!("effectful builtin {name}"));
            return Sx::atom(*to);
        }
        self.count(format!("UNMAPPED name {name}"));
        Sx::atom(name)
    }

    pub fn literal(&mut self, e: &SExpr) -> Option<Sx> {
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

    /// codes evaluated left to right, then k of their values: the effectful ones bound to new names
    fn bind(&mut self, codes: Vec<Code>, k: impl FnOnce(Vec<Sx>) -> Code) -> Code {
        let mut vals = vec![];
        let mut binds = vec![];
        // among effects, MM1's error fails the tactic in its place instead of stopping the run
        let eff = codes.iter().any(Code::is_e);
        let is_error = |x: &Sx| is_call_of(x, "error");
        for c in codes {
            let c = match c {
                Code::P(x) if eff && is_error(&x) => Code::E(Code::P(x).tac()),
                c => c,
            };
            match c {
                Code::P(x) => vals.push(x),
                Code::E(m) => {
                    let v = self.gensym("v");
                    vals.push(Sx::atom(&v));
                    binds.push((v, m));
                }
            }
        }
        let body = k(vals);
        if binds.is_empty() {
            return body;
        }
        let mut t = body.tac();
        for (v, m) in binds.into_iter().rev() {
            t = call("tac-bind", vec![m, lambda(Sx::list(vec![Sx::atom(v)]), vec![t])]);
        }
        Code::E(t)
    }

    /// a variable's value
    fn var(&mut self, name: &str, locals: &[Local]) -> Code {
        match Self::local(locals, name) {
            Some(LK::Fn { eff: true }) => Code::P(call("mm1-efn", vec![Sx::atom(ident(name))])),
            Some(_) => Code::P(Sx::atom(ident(name))),
            None => {
                let kind = self.gkind(name);
                let g = self.global(name);
                match kind {
                    Some(GKind::Fn(Sig { eff: true, .. })) => Code::P(call("mm1-efn", vec![g])),
                    Some(GKind::Cell) => Code::E(call("mm1-get!", vec![g])),
                    _ if EFF_BUILTINS.iter().any(|(f, _)| *f == name) => Code::P(call("mm1-efn", vec![g])),
                    _ => Code::P(g),
                }
            }
        }
    }

    /// e, when it names a parameter its function calls as a pure one, is called
    fn param_called(&mut self, e: Option<&SExpr>, locals: &[Local]) {
        let Some(e) = e else { return };
        if !matches!(e.k, SExprKind::Atom(Atom::Ident)) {
            return;
        }
        if let Some(LK::Param { owner, idx, dynamic: false }) = Self::local(locals, self.span(e.span)) {
            let (owner, idx) = (*owner, *idx);
            self.fns[owner].insert(idx);
        }
    }

    /// the kind of a variable bound to code c: a function that may be effectful, a ref, a value
    fn value_kind(c: &Code) -> LK {
        match c {
            Code::P(x) if is_call_of(x, "mm1-efn") => LK::Param { owner: 0, idx: usize::MAX, dynamic: true },
            Code::P(x) if is_call_of(x, "lambda") => LK::Fn { eff: false },
            Code::E(x) if is_call_of(x, "mm1-ref!") || is_call_of(x, "mm1-atom-map!") => LK::Ref,
            _ => LK::Val,
        }
    }

    /// whether name is bound to a ref here, as (ref! v) and (atom-map! ...) bind it
    fn known_ref(&self, name: &str, locals: &[Local]) -> bool {
        match Self::local(locals, name) {
            Some(k) => matches!(k, LK::Ref),
            None => matches!(self.gkind(name), Some(GKind::Ref)),
        }
    }

    /// whether the value x, of expression e, may be an effectful function: only a lambda written
    /// there, a pure function's name and data are known not to be
    fn efn(&self, x: &Sx, e: &SExpr, locals: &[Local]) -> bool {
        if is_call_of(x, "mm1-efn") {
            return true;
        }
        if is_call_of(x, "lambda") || matches!(x, Sx::Pre(..)) {
            return false;
        }
        match e.k {
            SExprKind::Atom(Atom::Ident) => {
                let name = self.span(e.span);
                match Self::local(locals, name) {
                    Some(k) => matches!(k, LK::Param { dynamic: true, .. } | LK::Val | LK::Ref),
                    None => matches!(self.gkind(name), Some(GKind::Value | GKind::Cell | GKind::Ref)),
                }
            }
            SExprKind::List(_) | SExprKind::DottedList(..) => true,
            _ => false,
        }
    }

    /// e evaluated; locals are the Lisp variables in scope
    pub fn eval(&mut self, e: &SExpr, locals: &mut Vec<Local>) -> Res<Code> {
        if let Some(l) = self.literal(e) {
            return Ok(Code::P(l));
        }
        match &e.k {
            SExprKind::Atom(Atom::Ident) => {
                let name = self.span(e.span).to_string();
                Ok(self.var(&name, locals))
            }
            SExprKind::Undef => {
                self.count("#undef");
                Ok(Code::P(Sx::atom("mm1-undef")))
            }
            SExprKind::List(es) if es.is_empty() => Ok(Code::P(Sx::atom("'()"))),
            SExprKind::List(es) => {
                if self.is_curly(e) {
                    self.count("{x op y} infix");
                }
                let head = self.atom_name(&es[0]);
                let local = |h: &str, locals: &Vec<Local>| Self::local(locals, h).is_some();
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
                    Some("def") => Err(format!("a def outside a body: {}", self.span(e.span))),
                    Some("fn") if es.len() >= 3 => {
                        self.count("fn");
                        self.lambda(&es[1], &es[2..], locals)
                    }
                    Some(h @ ("let" | "letrec")) if es.len() >= 3 && !local(h, locals) => self.let_form(h, es, locals),
                    Some("match") if es.len() >= 2 && !local("match", locals) => self.match_form(es, locals),
                    Some("focus") if !local("focus", locals) => {
                        self.count("focus");
                        let body = self.body_with(&es[1..], locals, true)?;
                        Ok(Code::E(call("mm1-focus", vec![body.tac()])))
                    }
                    Some("begin") if !local("begin", locals) => {
                        self.count("begin");
                        Ok(match self.body(&es[1..], locals)? {
                            Body::P(xs) => Code::P(call("begin", xs)),
                            Body::E(t) => Code::E(t),
                        })
                    }
                    Some("if") if !local("if", locals) => {
                        self.count("if");
                        self.if_form(es, locals)
                    }
                    Some(h @ ("and" | "or")) if !local(h, locals) => {
                        self.count(h.to_string());
                        self.and_or(h, &es[1..], locals)
                    }
                    Some(h @ ("unquote" | ":nfx" | "let" | "letrec" | "match" | "def!" | "mvar!"))
                        if !local(h, locals) =>
                    {
                        self.count(format!("UNMAPPED form {h}"));
                        let mut xs = vec![Sx::atom(h)];
                        for x in &es[1..] {
                            xs.push(self.eval(x, locals)?.pure().unwrap_or(Sx::atom("?")));
                        }
                        Ok(Code::P(Sx::list(xs)))
                    }
                    _ => self.app(es, locals),
                }
            }
            SExprKind::Formula(f) => {
                // parsed by the notations in scope when it runs, as mm0-rs parses it where it is
                self.count("formula evaluated as Lisp");
                formula_text(self.text, f.0).map(|x| Code::E(call("mm1-formula", vec![Sx::Atom(x)])))
            }
            SExprKind::DocComment(_, x) => self.eval(x, locals),
            _ => {
                self.count("UNMAPPED expression");
                Ok(Code::P(Sx::atom(self.span(e.span))))
            }
        }
    }

    fn evals(&mut self, es: &[SExpr], locals: &mut Vec<Local>) -> Res<Vec<Code>> {
        es.iter().map(|x| self.eval(x, locals)).collect()
    }

    /// an application (h a ...)
    fn app(&mut self, es: &[SExpr], locals: &mut Vec<Local>) -> Res<Code> {
        let args = &es[1..];
        let Some(h) = (match es[0].k {
            SExprKind::Atom(Atom::Ident) => Some(self.span(es[0].span).to_string()),
            _ => None,
        }) else {
            // a computed function: an effectful lambda is called for its tactic, one computed by
            // effects may be effectful
            let head = match self.eval(&es[0], locals)? {
                Code::P(Sx::List(xs, _)) if matches!(xs.first(), Some(Sx::Atom(h)) if h == "mm1-efn") => {
                    let codes = self.evals(args, locals)?;
                    let f = xs[1].clone();
                    return Ok(self.bind(codes, |xs| Code::E(Sx::list([vec![f], xs].concat()))));
                }
                head => head,
            };
            // only a lambda written there is known to be pure; a call may return an effectful one
            let dynamic = !matches!(&head, Code::P(x) if is_call_of(x, "lambda"));
            let mut codes = vec![head];
            codes.extend(self.evals(args, locals)?);
            return Ok(self.bind(codes, |xs| {
                if dynamic { Code::E(call("mm1-call", xs)) } else { Code::P(Sx::list(xs)) }
            }));
        };
        let codes = self.evals(args, locals)?;
        if let Some(k) = Self::local(locals, &h).cloned() {
            let f = Sx::atom(ident(&h));
            return Ok(match k {
                LK::Param { owner, idx, dynamic: false } => {
                    self.fns[owner].insert(idx);
                    self.bind(codes, |xs| Code::P(Sx::list([vec![f], xs].concat())))
                }
                LK::Param { dynamic: true, .. } => self.bind(codes, |xs| Code::E(call("mm1-call", [vec![f], xs].concat()))),
                LK::Fn { eff: true } => self.bind(codes, |xs| Code::E(Sx::list([vec![f], xs].concat()))),
                LK::Fn { eff: false } => self.bind(codes, |xs| Code::P(Sx::list([vec![f], xs].concat()))),
                // a value of a match, a let or a def: a function from data, which may be effectful
                LK::Val | LK::Ref => {
                    self.count("call of a value");
                    self.bind(codes, |xs| Code::E(call("mm1-call", [vec![f], xs].concat())))
                }
            });
        }
        if let Some((_, to)) = EFF_BUILTINS.iter().find(|(f, _)| *f == h) {
            self.count(format!("effectful builtin {h}"));
            return Ok(self.bind(codes, |xs| Code::E(call(to, xs))));
        }
        if let Some(&(_, pure, eff, pos)) = HIGHER.iter().find(|(f, ..)| *f == h) {
            self.param_called(args.get(pos), locals);
            let e = codes.get(pos).is_some_and(|c| match c { Code::P(x) => self.efn(x, &args[pos], locals), Code::E(_) => true });
            self.count(format!("builtin {h}"));
            // ya-lisp's map takes 1 list; a function of variable arity takes any number by spread
            let (pure, eff) = if h == "map" && codes.len() > 2 {
                ("mm1-map-lists", eff)
            } else if h == "apply" && args.first().is_some_and(|a| self.variadic(a, locals)) {
                ("mm1-apply-variadic", "mm1-apply-variadic%m")
            } else {
                (pure, eff)
            };
            return Ok(self.bind(codes, |xs| if e { Code::E(call(eff, xs)) } else { Code::P(call(pure, xs)) }));
        }
        let kind = self.gkind(&h);
        // MM1's builtins read through refs; list and cons keep them
        let mut codes = codes;
        if kind.is_none() && !matches!(h.as_str(), "list" | "cons") && BUILTINS.iter().any(|(f, _)| *f == h) {
            for (c, a) in codes.iter_mut().zip(args) {
                if let SExprKind::Atom(Atom::Ident) = a.k {
                    let x = self.span(a.span).to_string();
                    if self.known_ref(&x, locals) {
                        self.count("builtin reading through a ref");
                        let r = if Self::local(locals, &x).is_some() { Sx::atom(ident(&x)) } else { self.global(&x) };
                        *c = Code::E(call("mm1-get!", vec![r]));
                    }
                }
            }
        }
        let g = self.global(&h);
        Ok(match kind {
            Some(GKind::Fn(Sig { eff: true, .. })) => self.bind(codes, |xs| Code::E(Sx::list([vec![g], xs].concat()))),
            Some(GKind::Fn(Sig { called, .. })) if !called.is_empty() => {
                // a parameter given at a called position is called
                for &i in &called {
                    self.param_called(args.get(i), locals);
                }
                let e = called.iter().any(|&i| {
                    codes.get(i).is_some_and(|c| match c { Code::P(x) => self.efn(x, &args[i], locals), Code::E(_) => true })
                });
                if e {
                    self.used_m.insert(h.clone());
                    let gm = Sx::atom(format!("{}%m", ident(&h)));
                    self.bind(codes, |xs| Code::E(Sx::list([vec![gm], xs].concat())))
                } else {
                    self.bind(codes, |xs| Code::P(Sx::list([vec![g], xs].concat())))
                }
            }
            Some(GKind::Cell) => {
                let mut cs = vec![Code::E(call("mm1-get!", vec![g]))];
                cs.extend(codes);
                self.bind(cs, |xs| Code::E(call("mm1-call", xs)))
            }
            // a function from data, which may be effectful
            Some(GKind::Value) => {
                self.count("call of a value");
                self.bind(codes, |xs| Code::E(call("mm1-call", [vec![g], xs].concat())))
            }
            _ => self.bind(codes, |xs| Code::P(Sx::list([vec![g], xs].concat()))),
        })
    }

    fn if_form(&mut self, es: &[SExpr], locals: &mut Vec<Local>) -> Res<Code> {
        let codes = self.evals(&es[1..], locals)?;
        if codes.iter().all(|c| !c.is_e()) {
            let mut xs: Vec<Sx> = codes.into_iter().filter_map(Code::pure).collect();
            if let Some(c) = xs.first_mut() {
                *c = truth(c.clone());
            }
            return Ok(Code::P(call("if", xs)));
        }
        let mut it = codes.into_iter();
        let c = it.next().ok_or("if without a condition")?;
        let arms: Vec<Sx> = it.map(Code::tac).collect();
        let arms = if arms.len() == 1 { vec![arms[0].clone(), Code::P(Sx::atom("mm1-undef")).tac()] } else { arms };
        Ok(self.bind(vec![c], |xs| Code::E(call("if", [xs.into_iter().map(truth).collect(), arms].concat()))))
    }

    /// MM1's and: the last value or #false; or: the first true value
    fn and_or(&mut self, h: &str, es: &[SExpr], locals: &mut Vec<Local>) -> Res<Code> {
        let codes = self.evals(es, locals)?;
        if codes.iter().all(|c| !c.is_e()) {
            // every value but the last is tested
            let mut xs: Vec<Sx> = codes.into_iter().filter_map(Code::pure).collect();
            let n = xs.len();
            for x in xs.iter_mut().take(n.saturating_sub(1)) {
                *x = truth(x.clone());
            }
            return Ok(Code::P(call(h, xs)));
        }
        let mut rest: Option<Sx> = None;
        for c in codes.into_iter().rev() {
            rest = Some(match rest {
                None => c.tac(),
                Some(r) => {
                    let v = self.gensym("v");
                    let x = Sx::atom(&v);
                    let t = if h == "and" {
                        call("if", vec![truth(x), r, Code::P(Sx::atom("#false")).tac()])
                    } else {
                        call("if", vec![truth(x.clone()), Code::P(x).tac(), r])
                    };
                    call("tac-bind", vec![c.tac(), lambda(Sx::list(vec![Sx::atom(v)]), vec![t])])
                }
            });
        }
        Ok(Code::E(rest.unwrap_or_else(|| Code::P(Sx::atom(if h == "and" { "#true" } else { "#false" })).tac())))
    }

    /// formals as ya-lisp writes them, each a local of kind
    pub fn formals(&mut self, e: &SExpr, locals: &mut Vec<Local>, kind: &mut dyn FnMut() -> LK) -> Res<Sx> {
        let mut name = |x: &SExpr, locals: &mut Vec<Local>| -> Res<Sx> {
            let n = self.atom_name(x).ok_or_else(|| format!("not a formal: {}", self.span(x.span)))?;
            let x = Sx::atom(ident(&n));
            locals.push(Local { name: n, kind: kind() });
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

    /// the parameters of a function: positional, the rest list last
    fn params(&mut self, sig: &[SExpr], tail: Option<&SExpr>, locals: &mut Vec<Local>, dynamic: bool) -> Res<Sx> {
        let owner = self.fns.len() - 1;
        let mut i = 0;
        let mut kind = || {
            i += 1;
            LK::Param { owner, idx: i - 1, dynamic }
        };
        let xs = sig.iter().map(|x| self.formals(x, locals, &mut kind)).collect::<Res<Vec<_>>>()?;
        Ok(match tail {
            Some(t) => {
                let t = self.formals(t, locals, &mut kind)?;
                if xs.is_empty() { t } else { Sx::Dotted(xs, Box::new(t)) }
            }
            None => Sx::list(xs),
        })
    }

    /// (fn FORMALS BODY ...): its parameters may hold effectful functions
    fn lambda(&mut self, formals: &SExpr, body: &[SExpr], locals: &mut Vec<Local>) -> Res<Code> {
        let n = locals.len();
        self.fns.push(BTreeSet::new());
        let owner = self.fns.len() - 1;
        let mut i = 0;
        let mut kind = || {
            i += 1;
            LK::Param { owner, idx: i - 1, dynamic: true }
        };
        let f = self.formals(formals, locals, &mut kind);
        let b = f.and_then(|f| Ok((f, self.body(body, locals)?)));
        self.fns.pop();
        locals.truncate(n);
        let (f, b) = b?;
        Ok(Code::P(match b {
            Body::P(xs) => lambda(f, xs),
            Body::E(t) => call("mm1-efn", vec![lambda(f, vec![lazy(t)])]),
        }))
    }

    /// a body: its defs bind for what follows them
    pub fn body(&mut self, es: &[SExpr], locals: &mut Vec<Local>) -> Res<Body> {
        self.body_with(es, locals, false)
    }

    /// a body; in focus, each value that is not #undef is refined against the goals
    fn body_with(&mut self, es: &[SExpr], locals: &mut Vec<Local>, focus: bool) -> Res<Body> {
        let n = locals.len();
        let r = self.body_items(es, locals, focus);
        locals.truncate(n);
        let items = r?;
        if !focus && items.iter().all(|i| matches!(i, Ok(Def { value: Code::P(_), .. }) | Err(Code::P(_)))) {
            return Ok(Body::P(
                items
                    .into_iter()
                    .map(|i| match i {
                        Ok(d) => d.form,
                        Err(c) => c.pure().expect("pure"),
                    })
                    .collect(),
            ));
        }
        let mut rest: Option<Sx> = None;
        for i in items.into_iter().rev() {
            let r = rest.take();
            rest = Some(match i {
                Err(c) => {
                    let c = if focus && !matches!(&c, Code::P(Sx::Atom(a)) if a == "mm1-undef") {
                        Code::E(call("tac-bind", vec![c.tac(), Sx::atom("mm1-refine-value")]))
                    } else {
                        c
                    };
                    match r {
                        None => c.tac(),
                        Some(r) => match c {
                            Code::P(x) if !is_call_of(&x, "error") => call("begin", vec![x, r]),
                            c => call("tac-bind", vec![c.tac(), lambda(Sx::list(vec![Sx::atom("%_")]), vec![r])]),
                        },
                    }
                }
                Ok(d) => {
                    let r = r.unwrap_or_else(|| Code::P(Sx::atom("mm1-undef")).tac());
                    let x = Sx::atom(ident(&d.name));
                    match d.value {
                        Code::P(v) => call(if d.func { "letrec" } else { "let" }, vec![Sx::list(vec![Sx::list(vec![x, v])]), r]),
                        Code::E(m) => call("tac-bind", vec![m, lambda(Sx::list(vec![x]), vec![r])]),
                    }
                }
            });
        }
        Ok(Body::E(rest.unwrap_or_else(|| Code::P(Sx::atom("mm1-undef")).tac())))
    }

    /// the items of a body: a def, or an expression's code
    fn body_items(&mut self, es: &[SExpr], locals: &mut Vec<Local>, _focus: bool) -> Res<Vec<Result<Def, Code>>> {
        let mut out = vec![];
        for e in es {
            let e = match &e.k {
                SExprKind::DocComment(_, x) => &**x,
                _ => e,
            };
            let is_def = matches!(&e.k, SExprKind::List(xs) if xs.first().and_then(|h| self.atom_name(h)).as_deref() == Some("def"))
                && Self::local(locals, "def").is_none();
            if is_def {
                let SExprKind::List(xs) = &e.k else { unreachable!() };
                let d = self.def(xs, locals)?;
                locals.push(Local { name: d.name.clone(), kind: d.kind.clone() });
                out.push(Ok(d));
            } else {
                out.push(Err(self.eval(e, locals)?));
            }
        }
        Ok(out)
    }

    /// a function's value: (lambda FORMALS BODY ...), or one returning a tactic; name, when it
    /// has one, is in scope in it with its own kind
    fn function(&mut self, name: Option<&str>, sig: &[SExpr], tail: Option<&SExpr>, body: &[SExpr], locals: &mut Vec<Local>) -> Res<(Sx, bool)> {
        let mut eff = false;
        loop {
            let n = locals.len();
            let snap = self.snapshot();
            if let Some(f) = name {
                locals.push(Local { name: f.to_string(), kind: LK::Fn { eff } });
            }
            self.fns.push(BTreeSet::new());
            let r = self.params(sig, tail, locals, true).and_then(|f| Ok((f, self.body(body, locals)?)));
            self.fns.pop();
            locals.truncate(n);
            let (f, b) = r?;
            match b {
                Body::P(xs) if !eff => return Ok((lambda(f, xs), false)),
                Body::E(t) if eff => return Ok((lambda(f, vec![lazy(t)]), true)),
                b if eff => return Ok((lambda(f, vec![lazy(b.tac())]), true)),
                // the pure pass is dropped: its counts and uses with it
                _ => {
                    self.restore(snap);
                    eff = true;
                }
            }
        }
    }

    /// (def x v), (def (f x ...) body ...) or (def x e ...) in a body
    fn def(&mut self, es: &[SExpr], locals: &mut Vec<Local>) -> Res<Def> {
        self.count("def");
        match &es.get(1).map(|e| &e.k) {
            Some(SExprKind::List(sig) | SExprKind::DottedList(sig, _)) if !sig.is_empty() => {
                let f = self.atom_name(&sig[0]).ok_or("a def without a name")?;
                let tail = match &es[1].k {
                    SExprKind::DottedList(_, t) => Some(&**t),
                    _ => None,
                };
                let (lam, eff) = self.function(Some(&f), &sig[1..], tail, &es[2..], locals)?;
                let form = match &lam {
                    Sx::List(xs, _) => match &xs[1] {
                        Sx::List(ps, _) => Sx::list([vec![Sx::atom("define"), Sx::list([vec![Sx::atom(ident(&f))], ps.clone()].concat())], xs[2..].to_vec()].concat()),
                        Sx::Dotted(ps, t) => Sx::list([vec![Sx::atom("define"), Sx::Dotted([vec![Sx::atom(ident(&f))], ps.clone()].concat(), t.clone())], xs[2..].to_vec()].concat()),
                        t => Sx::list([vec![Sx::atom("define"), Sx::Dotted(vec![Sx::atom(ident(&f))], Box::new(t.clone()))], xs[2..].to_vec()].concat()),
                    },
                    _ => unreachable!(),
                };
                Ok(Def { name: f, value: Code::P(lam), form, func: true, kind: LK::Fn { eff } })
            }
            Some(_) if es.len() == 3 => {
                let x = self.atom_name(&es[1]).ok_or("a def without a name")?;
                let v = self.eval(&es[2], locals)?;
                let kind = Self::value_kind(&v);
                let form = Sx::list(vec![Sx::atom("define"), Sx::atom(ident(&x)), v.clone().pure().unwrap_or(Sx::atom("?"))]);
                Ok(Def { name: x, value: v, form, func: false, kind })
            }
            // (def x e ...): the value of the body e ..., whose defs are local to it
            Some(_) if es.len() > 3 => {
                self.count("def of a body");
                let x = self.atom_name(&es[1]).ok_or("a def without a name")?;
                let (value, form) = match self.body(&es[2..], locals)? {
                    Body::P(xs) => {
                        let v = Sx::list(vec![lambda(Sx::list(vec![]), xs)]);
                        (Code::P(v.clone()), Sx::list(vec![Sx::atom("define"), Sx::atom(ident(&x)), v]))
                    }
                    Body::E(t) => (Code::E(t), Sx::atom("?")),
                };
                Ok(Def { name: x, value, form, func: false, kind: LK::Val })
            }
            _ => Err(format!("a def that is not mapped: ({})", es.iter().map(|e| self.span(e.span)).collect::<Vec<_>>().join(" "))),
        }
    }

    /// MM1's let binds in sequence (let*); letrec binds its names for every value
    fn let_form(&mut self, head: &str, es: &[SExpr], locals: &mut Vec<Local>) -> Res<Code> {
        self.count(head.to_string());
        let SExprKind::List(binds) = &es[1].k else {
            return Err(format!("{head} without a binding list: {}", self.span(es[0].span)));
        };
        let n = locals.len();
        let r = self.let_binds(head, binds, &es[2..], locals);
        locals.truncate(n);
        r
    }

    fn let_binds(&mut self, head: &str, binds: &[SExpr], body: &[SExpr], locals: &mut Vec<Local>) -> Res<Code> {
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
        if head == "letrec" {
            // the functions' kinds to a fixpoint, as a global's: a function is effectful once one
            // it calls is, so from all pure the kinds only grow and at most 1 pass per function is
            // redone; the passes before the last leave no trace. A pass that fails on a guess is
            // redone once with every function effectful, kept if that is a fixpoint
            let top: Vec<bool> = pairs.iter().map(|(_, sig, _)| sig.is_some()).collect();
            let mut effs: Vec<bool> = vec![false; pairs.len()];
            let mut tried_top = false;
            loop {
                let n = locals.len();
                locals.extend(pairs.iter().zip(&effs).map(|((x, sig, _), &eff)| Local {
                    name: x.clone(),
                    kind: if sig.is_some() { LK::Fn { eff } } else { LK::Val },
                }));
                let snap = self.snapshot();
                let r = self.let_values(head, &pairs, locals);
                let found = r.as_ref().map(|out| out.iter().map(|(_, _, k)| matches!(k, LK::Fn { eff: true })).collect::<Vec<_>>());
                match found {
                    Ok(found) if found != effs && !tried_top => {
                        self.restore(snap);
                        locals.truncate(n);
                        effs = found;
                    }
                    Err(_) if !tried_top && effs != top => {
                        self.restore(snap);
                        locals.truncate(n);
                        effs = top.clone();
                        tried_top = true;
                    }
                    // with every function effectful, one found pure would be called wrong
                    Ok(found) if found != effs => {
                        return Err("a letrec group whose kinds have no fixpoint the transpiler finds, not mapped".into());
                    }
                    _ => {
                        let out = r?;
                        return self.let_body(head, out, body, locals);
                    }
                }
            }
        }
        let out = self.let_values(head, &pairs, locals)?;
        self.let_body(head, out, body, locals)
    }

    /// the values of let's bindings in order, each let binding in scope after it
    fn let_values(&mut self, head: &str, pairs: &[(String, Option<&SExpr>, &[SExpr])], locals: &mut Vec<Local>) -> Res<Vec<(String, Code, LK)>> {
        let mut out: Vec<(String, Code, LK)> = vec![];
        for &(ref x, sig, body) in pairs {
            let x = x.clone();
            let (v, kind) = match sig.map(|s| &s.k) {
                Some(SExprKind::List(s)) => {
                    self.count("let binding a function");
                    let (lam, eff) = self.function(None, &s[1..], None, body, locals)?;
                    (Code::P(lam), LK::Fn { eff })
                }
                Some(SExprKind::DottedList(s, tail)) => {
                    self.count("let binding a function");
                    let (lam, eff) = self.function(None, &s[1..], Some(tail), body, locals)?;
                    (Code::P(lam), LK::Fn { eff })
                }
                _ => match body {
                    [v] => {
                        let c = self.eval(v, locals)?;
                        let k = Self::value_kind(&c);
                        (c, k)
                    }
                    _ => match self.body(body, locals)? {
                        Body::P(xs) => (Code::P(Sx::list(vec![lambda(Sx::list(vec![]), xs)])), LK::Val),
                        Body::E(t) => (Code::E(t), LK::Val),
                    },
                },
            };
            if head == "let" {
                locals.push(Local { name: x.clone(), kind: kind.clone() });
            } else if let Some(l) = locals.iter_mut().rev().find(|l| l.name == x) {
                l.kind = kind.clone();
            }
            out.push((x, v, kind));
        }
        Ok(out)
    }

    /// let's code: the values of its bindings, then its body in their scope
    fn let_body(&mut self, head: &str, out: Vec<(String, Code, LK)>, body: &[SExpr], locals: &mut Vec<Local>) -> Res<Code> {
        let b = self.body(body, locals)?;
        let to = if head == "let" { "let*" } else { "letrec" };
        if let (Body::P(xs), true) = (&b, out.iter().all(|(_, v, _)| !v.is_e())) {
            let bs = out.into_iter().map(|(x, v, _)| Sx::list(vec![Sx::atom(ident(&x)), v.pure().expect("pure")])).collect();
            return Ok(Code::P(Sx::list([vec![Sx::atom(to), Sx::list(bs)], xs.clone()].concat())));
        }
        if head == "letrec" && out.iter().any(|(_, v, _)| v.is_e()) {
            self.count("UNMAPPED letrec binding an effectful value");
        }
        let mut t = b.tac();
        if head == "let" && out.iter().all(|(_, v, _)| !v.is_e()) {
            let bs = out.into_iter().map(|(x, v, _)| Sx::list(vec![Sx::atom(ident(&x)), v.pure().expect("pure")])).collect();
            return Ok(Code::E(call("let*", vec![Sx::list(bs), t])));
        }
        if head == "letrec" {
            let bs = out.into_iter().map(|(x, v, _)| Sx::list(vec![Sx::atom(ident(&x)), v.pure().unwrap_or(Sx::atom("?"))])).collect();
            return Ok(Code::E(call("letrec", vec![Sx::list(bs), t])));
        }
        for (x, v, _) in out.into_iter().rev() {
            t = match v {
                Code::P(v) => call("let", vec![Sx::list(vec![Sx::list(vec![Sx::atom(ident(&x)), v])]), t]),
                Code::E(m) => call("tac-bind", vec![m, lambda(Sx::list(vec![Sx::atom(ident(&x))]), vec![t])]),
            };
        }
        Ok(Code::E(t))
    }

    /// (match e [PAT BODY ...] ...) as a cond over the value; no arm matching is an error, as in MM1
    fn match_form(&mut self, es: &[SExpr], locals: &mut Vec<Local>) -> Res<Code> {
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
            locals.extend(binds.iter().map(|(x, _)| Local { name: x.clone(), kind: LK::Val }));
            let body = self.body(&xs[1..], locals);
            locals.truncate(n);
            let test = match tests.len() {
                0 => Sx::atom("#true"),
                1 => tests.pop().expect("1 test"),
                _ => Sx::list([vec![Sx::atom("and")], tests].concat()),
            };
            arms.push((test, binds, body?));
        }
        let eff = e.is_e() || arms.iter().any(|(_, _, b)| matches!(b, Body::E(_)));
        let wrap = |binds: Vec<(String, Sx)>, body: Vec<Sx>| {
            if binds.is_empty() {
                body
            } else {
                let bs = binds.into_iter().map(|(x, acc)| Sx::list(vec![Sx::atom(ident(&x)), acc])).collect();
                vec![Sx::list([vec![Sx::atom("let*"), Sx::list(bs)], body].concat())]
            }
        };
        let mut cond = vec![Sx::atom("cond")];
        for (test, binds, body) in arms {
            let body = if eff { vec![body.tac()] } else { match body { Body::P(xs) => xs, Body::E(_) => unreachable!() } };
            cond.push(Sx::list([vec![test], wrap(binds, body)].concat()));
        }
        let fail = if eff { "mm1-error" } else { "error" };
        cond.push(Sx::list(vec![Sx::atom("else"), Sx::list(vec![Sx::atom(fail), Sx::atom("\"match: no arm matches\""), Sx::atom(&v)])]));
        let cond = Sx::list(cond);
        Ok(match e {
            Code::P(e) => {
                let x = Sx::list(vec![Sx::atom("let"), Sx::list(vec![Sx::list(vec![Sx::atom(&v), e])]), cond]);
                if eff { Code::E(x) } else { Code::P(x) }
            }
            Code::E(m) => Code::E(call("tac-bind", vec![m, lambda(Sx::list(vec![Sx::atom(&v)]), vec![cond])])),
        })
    }

    /// the tests and bindings of pattern p on the value at acc
    /// a metavariable's boundness, which the store does not keep: only _ matches it
    fn no_bound_flag(&self, p: &SExpr) -> Res<()> {
        match self.atom_name(p).as_deref() {
            Some("_") => Ok(()),
            _ => Err(format!("an mvar pattern's boundness {} is not mapped, only _", self.span(p.span))),
        }
    }

    fn pattern(&mut self, p: &SExpr, acc: Sx, tests: &mut Vec<Sx>, binds: &mut Vec<(String, Sx)>) -> Res<()> {
        if let Some(l) = self.literal(p) {
            tests.push(call("mm1-equal?", vec![acc, l]));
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
                let mut unquotes = vec![];
                let d = self.data(&xs[1], &mut vec![], &mut unquotes)?;
                if !unquotes.is_empty() {
                    return Err(format!("match: an unquote in a quoted pattern: {}", self.span(p.span)));
                }
                tests.push(call("mm1-equal?", vec![acc, Sx::Pre("'", Box::new(d))]));
                Ok(())
            }
            // (mvar), (mvar s bd): a metavariable, of sort s; its boundness is not kept
            SExprKind::List(xs) if !xs.is_empty() && self.atom_name(&xs[0]).as_deref() == Some("mvar") && (xs.len() == 1 || xs.len() == 3) => {
                self.count("match pattern mvar");
                tests.push(call("mm1-mvar?", vec![acc.clone()]));
                if xs.len() == 3 {
                    self.pattern(&xs[1], call("mm1-mvar-sort", vec![acc.clone()]), tests, binds)?;
                    self.no_bound_flag(&xs[2])?;
                }
                Ok(())
            }
            // (mvar . rest): rest is (s bd)
            SExprKind::DottedList(xs, tail) if xs.len() == 1 && self.atom_name(&xs[0]).as_deref() == Some("mvar") => {
                self.count("match pattern mvar");
                tests.push(call("mm1-mvar?", vec![acc.clone()]));
                match &tail.k {
                    SExprKind::List(r) if r.len() == 2 => {
                        self.no_bound_flag(&r[1])?;
                        self.pattern(&r[0], call("mm1-mvar-sort", vec![acc]), tests, binds)
                    }
                    _ => {
                        self.no_bound_flag(tail)?;
                        Ok(())
                    }
                }
            }
            // (goal t): an open goal of type t
            SExprKind::List(xs) if !xs.is_empty() && self.atom_name(&xs[0]).as_deref() == Some("goal") && xs.len() == 2 => {
                self.count("match pattern goal");
                tests.push(call("mm1-goal?", vec![acc.clone()]));
                self.pattern(&xs[1], call("mm1-goal-value-type", vec![acc]), tests, binds)
            }
            // (or p ...) of patterns that bind nothing
            SExprKind::List(xs) if !xs.is_empty() && self.atom_name(&xs[0]).as_deref() == Some("or") && xs.len() > 1 => {
                self.count("match pattern or");
                let mut alts = vec![];
                for p in &xs[1..] {
                    let (mut ts, mut bs) = (vec![], vec![]);
                    self.pattern(p, acc.clone(), &mut ts, &mut bs)?;
                    if !bs.is_empty() {
                        return Err(format!("match: an or pattern that binds, not mapped: {}", self.span(p.span)));
                    }
                    alts.push(if ts.is_empty() { Sx::atom("#true") } else { call("and", ts) });
                }
                tests.push(call("or", alts));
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
                    tests.push(call("mm1-pair?", vec![acc.clone()]));
                    self.pattern(x, call("car", vec![acc.clone()]), tests, binds)?;
                    acc = call("cdr", vec![acc]);
                }
                match &p.k {
                    SExprKind::DottedList(_, tail) => self.pattern(tail, acc, tests, binds),
                    _ => {
                        tests.push(call("mm1-null?", vec![acc]));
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

    /// 'e: MM1's quote is a quasiquote; an effectful unquote is bound before it
    fn quoted(&mut self, e: &SExpr, locals: &mut Vec<Local>) -> Res<Code> {
        let mut unquotes = vec![];
        let x = self.data(e, locals, &mut unquotes)?;
        self.count(if unquotes.is_empty() { "quote" } else { "quasiquote" });
        let q = Sx::Pre(if unquotes.is_empty() { "'" } else { "`" }, Box::new(x));
        let mut t: Option<Sx> = None;
        for (v, m) in unquotes.into_iter().rev().filter_map(|(v, c)| match c {
            Code::E(m) => Some((v, m)),
            Code::P(_) => None,
        }) {
            let inner = t.take().unwrap_or_else(|| Code::P(q.clone()).tac());
            t = Some(call("tac-bind", vec![m, lambda(Sx::list(vec![Sx::atom(v)]), vec![inner])]));
        }
        Ok(match t {
            Some(t) => Code::E(t),
            None => Code::P(q),
        })
    }

    /// quoted data; a list written with MM1's @ is the nested list it reads as, and keeps the @ only
    /// where refine alone reads the data (keep_at). unquotes gets each unquote's name and code
    pub fn data(&mut self, e: &SExpr, locals: &mut Vec<Local>, unquotes: &mut Vec<(String, Code)>) -> Res<Sx> {
        if let Some(l) = self.literal(e) {
            return Ok(l);
        }
        match &e.k {
            SExprKind::Atom(_) => Ok(Sx::atom(self.atom_name(e).expect("an atom"))),
            SExprKind::List(es) if es.len() == 2 && matches!(es[0].k, SExprKind::Atom(Atom::Unquote)) => {
                self.count("unquote");
                let keep = std::mem::replace(&mut self.keep_at, false);
                let x = self.eval(&es[1], locals);
                self.keep_at = keep;
                let x = x?;
                let v = match &x {
                    Code::P(x) => x.clone(),
                    Code::E(_) => Sx::atom(self.gensym("u")),
                };
                let name = match &v {
                    Sx::Atom(a) => a.clone(),
                    _ => String::new(),
                };
                unquotes.push((name, x));
                Ok(Sx::Pre(",", Box::new(v)))
            }
            SExprKind::List(es) if es.len() == 2 && matches!(es[0].k, SExprKind::Atom(Atom::Quote)) => {
                self.count("quote inside a quote");
                Ok(Sx::Pre("'", Box::new(self.data(&es[1], locals, unquotes)?)))
            }
            SExprKind::List(es) => {
                let at = es.last().is_some_and(|l| matches!(l.k, SExprKind::List(_)) && self.text.get(l.span.start) == Some(&b'@'));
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
            SExprKind::Undef => {
                self.count("#undef");
                unquotes.push((String::new(), Code::P(Sx::atom("mm1-undef"))));
                Ok(Sx::Pre(",", Box::new(Sx::atom("mm1-undef"))))
            }
            _ => {
                self.count("UNMAPPED datum");
                Ok(Sx::atom(self.span(e.span)))
            }
        }
    }

    /// a theorem's proof: a quote, or (fresh QUOTE), is data refine alone reads; Lisp that runs
    /// effects is a tactic whose value is refined, as MM1 refines a proof's value
    pub fn proof(&mut self, v: &SExpr) -> Res<Sx> {
        let is_quote = |e: &SExpr| matches!(&e.k, SExprKind::List(xs) if xs.len() == 2 && matches!(xs[0].k, SExprKind::Atom(Atom::Quote)));
        self.keep_at = is_quote(v)
            || matches!(&v.k, SExprKind::List(xs) if xs.len() == 2 && self.atom_name(&xs[0]).as_deref() == Some("fresh") && is_quote(&xs[1]));
        self.fns.push(BTreeSet::new());
        let x = self.eval(v, &mut vec![]);
        self.fns.pop();
        self.keep_at = false;
        Ok(match x? {
            Code::P(x) => x,
            // fresh closes every goal or fails, so its value is not refined
            Code::E(x) if is_call_of(&x, "fresh") => x,
            Code::E(x) => {
                self.count("proof running effects");
                call("mm1-proof", vec![x])
            }
        })
    }
}

impl Tr<'_> {
    /// a top-level form of a do block; id names a ref its def makes (the library and the global)
    pub fn top(&mut self, e: &SExpr, id: &str) -> Res<Top> {
        let es = match &e.k {
            SExprKind::List(es) if es.first().and_then(|h| self.atom_name(h)).as_deref() == Some("def") => es,
            _ => {
                self.count("top-level expression as a step");
                self.fns.push(BTreeSet::new());
                let c = self.eval(e, &mut vec![]);
                self.fns.pop();
                return Ok(Top { forms: vec![step(c?.tac())], kind: None });
            }
        };
        self.count("def");
        match &es.get(1).map(|e| &e.k) {
            Some(SExprKind::List(sig) | SExprKind::DottedList(sig, _)) if !sig.is_empty() => {
                let f = self.atom_name(&sig[0]).ok_or("a def without a name")?;
                let tail = match &es[1].k {
                    SExprKind::DottedList(_, t) => Some(&**t),
                    _ => None,
                };
                let sig_of = |ps: &Sx, name: String| match ps {
                    Sx::List(ps, _) => Sx::list([vec![Sx::atom(name)], ps.clone()].concat()),
                    Sx::Dotted(ps, t) => Sx::Dotted([vec![Sx::atom(name)], ps.clone()].concat(), t.clone()),
                    t => Sx::Dotted(vec![Sx::atom(name)], Box::new(t.clone())),
                };
                // a function of variable arity is made by mm1-fix-variadic: ya-lisp compiles no
                // recursive one, and its apply takes at most 5 arguments, which MM1's apply of
                // such a function often passes more than
                let fix = tail.is_some();
                if fix {
                    self.count("function of variable arity");
                }
                let define = |ps: &Sx, name: String, body: Vec<Sx>| {
                    if fix {
                        // (lambda (f %args) (let* ((x (list-ref %args 0)) ... (rest (list-tail %args N))) body ...))
                        let (fixed, rest) = match ps {
                            Sx::Dotted(xs, t) => (xs.clone(), (**t).clone()),
                            t => (vec![], t.clone()),
                        };
                        let args = Sx::atom("%args");
                        let mut binds: Vec<Sx> = fixed
                            .iter()
                            .enumerate()
                            .map(|(i, x)| Sx::list(vec![x.clone(), call("list-ref", vec![args.clone(), Sx::atom(i.to_string())])]))
                            .collect();
                        binds.push(Sx::list(vec![rest, call("list-tail", vec![args.clone(), Sx::atom(fixed.len().to_string())])]));
                        let body = Sx::list([vec![Sx::atom("let*"), Sx::list(binds)], body].concat());
                        let w = lambda(Sx::list(vec![Sx::atom(&name), args]), vec![body]);
                        call("define", vec![Sx::atom(&name), call("mm1-fix-variadic", vec![w])])
                    } else {
                        Sx::list([vec![Sx::atom("define"), sig_of(ps, name)], body].concat())
                    }
                };
                // the pure form, which tells what calls it
                let snap = self.snapshot();
                let (ps, b, called) = self.global_fn(&sig[1..], tail, &es[2..], false)?;
                match b {
                    Body::P(forms) => {
                        let mut out = vec![define(&ps, ident(&f), forms)];
                        if !called.is_empty() {
                            self.count("function given functions, with an effectful form");
                            let (ps, b, _) = self.global_fn(&sig[1..], tail, &es[2..], true)?;
                            out.push(define(&ps, format!("{}%m", ident(&f)), vec![lazy(b.tac())]));
                        }
                        Ok(Top { forms: out, kind: Some(GKind::Fn(Sig { eff: false, called })) })
                    }
                    Body::E(_) => {
                        // the pure pass is dropped: its counts and uses with it
                        self.restore(snap);
                        self.count("effectful function");
                        let (ps, b, _) = self.global_fn(&sig[1..], tail, &es[2..], true)?;
                        let form = define(&ps, ident(&f), vec![lazy(b.tac())]);
                        Ok(Top { forms: vec![form], kind: Some(GKind::Fn(Sig { eff: true, called: BTreeSet::new() })) })
                    }
                }
            }
            Some(_) if es.len() == 3 => {
                let x = self.atom_name(&es[1]).ok_or("a def without a name")?;
                let define = |v: Sx| Sx::list(vec![Sx::atom("define"), Sx::atom(ident(&x)), v]);
                let quoted_id = Sx::Pre("'", Box::new(Sx::atom(id)));
                // (ref! v) and (atom-map! ...) of pure values: a ref whose id is fixed
                if let SExprKind::List(xs) = &es[2].k {
                    let h = xs.first().and_then(|h| match h.k {
                        SExprKind::Atom(Atom::Ident) => Some(self.span(h.span).to_string()),
                        _ => None,
                    });
                    if let Some(h @ ("ref!" | "atom-map!")) = h.as_deref() {
                        self.fns.push(BTreeSet::new());
                        let codes = self.evals(&xs[1..], &mut vec![]);
                        self.fns.pop();
                        let codes = codes?;
                        if codes.iter().all(|c| !c.is_e()) && (h == "atom-map!" || codes.len() <= 1) {
                            self.count(format!("static {h}"));
                            let vs: Vec<Sx> = codes.into_iter().filter_map(Code::pure).collect();
                            let v = if h == "ref!" {
                                call("mm1-static-ref", vec![Sx::atom("F"), quoted_id, vs.into_iter().next().unwrap_or(Sx::atom("mm1-undef"))])
                            } else {
                                call("mm1-static-map", [vec![Sx::atom("F"), quoted_id], vs].concat())
                            };
                            return Ok(Top { forms: vec![define(v)], kind: Some(GKind::Ref) });
                        }
                    }
                }
                self.fns.push(BTreeSet::new());
                let v = self.eval(&es[2], &mut vec![]);
                self.fns.pop();
                Ok(match v? {
                    // a lambda that runs effects: an effectful function
                    Code::P(Sx::List(xs, _)) if matches!(xs.first(), Some(Sx::Atom(h)) if h == "mm1-efn") => {
                        Top { forms: vec![define(xs[1].clone())], kind: Some(GKind::Fn(Sig { eff: true, called: BTreeSet::new() })) }
                    }
                    // a pure lambda: a pure function, its parameters called as maybe effectful
                    Code::P(v) if is_call_of(&v, "lambda") => Top { forms: vec![define(v)], kind: Some(GKind::Fn(Sig::default())) },
                    Code::P(v) => Top { forms: vec![define(v)], kind: Some(GKind::Value) },
                    Code::E(t) => self.cell(&x, id, t),
                })
            }
            // (def x e ...): the value of the body e ..., whose defs are local to it
            Some(_) if es.len() > 3 => {
                self.count("def of a body");
                let x = self.atom_name(&es[1]).ok_or("a def without a name")?;
                self.fns.push(BTreeSet::new());
                let b = self.body(&es[2..], &mut vec![]);
                self.fns.pop();
                Ok(match b? {
                    Body::P(xs) => {
                        let v = Sx::list(vec![lambda(Sx::list(vec![]), xs)]);
                        Top { forms: vec![Sx::list(vec![Sx::atom("define"), Sx::atom(ident(&x)), v])], kind: Some(GKind::Value) }
                    }
                    Body::E(t) => self.cell(&x, id, t),
                })
            }
            _ => Err(format!("a def that is not mapped: ({})", es.iter().map(|e| self.span(e.span)).collect::<Vec<_>>().join(" "))),
        }
    }

    /// x, a value running effects computes: a ref of a fixed id, written by a step
    fn cell(&mut self, x: &str, id: &str, t: Sx) -> Top {
        self.count("global computed by effects");
        let x = Sx::atom(ident(x));
        let def = call("define", vec![x.clone(), call("mm1-static-ref", vec![Sx::atom("F"), Sx::Pre("'", Box::new(Sx::atom(id))), Sx::atom("mm1-undef")])]);
        let set = lambda(Sx::list(vec![Sx::atom("%v")]), vec![call("mm1-set!", vec![x, Sx::atom("%v")])]);
        Top { forms: vec![def, step(call("tac-bind", vec![t, set]))], kind: Some(GKind::Cell) }
    }

    /// a global function's parameters, body and called parameters; in its effectful form its
    /// parameters may hold effectful functions
    fn global_fn(&mut self, sig: &[SExpr], tail: Option<&SExpr>, body: &[SExpr], dynamic: bool) -> Res<(Sx, Body, BTreeSet<usize>)> {
        let mut locals = vec![];
        self.fns.push(BTreeSet::new());
        let r = self.params(sig, tail, &mut locals, dynamic).and_then(|ps| Ok((ps, self.body(body, &mut locals)?)));
        let called = self.fns.pop().expect("a frame");
        let (ps, b) = r?;
        Ok((ps, b, called))
    }
}

/// (lisp-step F TACTIC): run when the file's forms are, in order
fn step(t: Sx) -> Sx {
    call("lisp-step", vec![Sx::atom("F"), t])
}
