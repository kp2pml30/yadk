//! S-expressions as they are printed into ya-lisp files, and a reader for MMU text

use std::fmt::Write as _;

pub const WIDTH: usize = 110;
const TAB: usize = 4;
const MAX_INDENT: usize = 8;

#[derive(Clone, Debug)]
pub enum Sx {
    /// printed verbatim: a symbol, number, string or `#"…"` formula
    Atom(String),
    /// with `at`, the last element is a list printed after `@` without its parentheses
    List(Vec<Sx>, bool),
    Dotted(Vec<Sx>, Box<Sx>),
    /// `'x`, `` `x ``, `,x`
    Pre(&'static str, Box<Sx>),
}

impl Sx {
    pub fn atom(s: impl Into<String>) -> Sx {
        Sx::Atom(s.into())
    }

    pub fn list(xs: Vec<Sx>) -> Sx {
        Sx::List(xs, false)
    }

    /// the elements of a list with its `@` tails spliced in, `None` standing for `@`
    fn tokens(xs: &[Sx], at: bool) -> Vec<Option<&Sx>> {
        let mut out = vec![];
        let mut xs = xs;
        let mut at = at;
        loop {
            match (at, xs.split_last()) {
                (true, Some((Sx::List(inner, inner_at), init))) => {
                    out.extend(init.iter().map(Some));
                    out.push(None);
                    xs = inner;
                    at = *inner_at;
                }
                _ => {
                    out.extend(xs.iter().map(Some));
                    return out;
                }
            }
        }
    }

    pub fn flat(&self, out: &mut String) {
        match self {
            Sx::Atom(s) => out.push_str(s),
            Sx::List(xs, at) => {
                out.push('(');
                for (i, t) in Self::tokens(xs, *at).into_iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    match t {
                        Some(t) => t.flat(out),
                        None => out.push('@'),
                    }
                }
                out.push(')');
            }
            Sx::Dotted(xs, tail) => {
                out.push('(');
                for x in xs {
                    x.flat(out);
                    out.push(' ');
                }
                out.push_str(". ");
                tail.flat(out);
                out.push(')');
            }
            Sx::Pre(p, x) => {
                out.push_str(p);
                x.flat(out);
            }
        }
    }

    pub fn flat_string(&self) -> String {
        let mut s = String::new();
        self.flat(&mut s);
        s
    }

    fn flat_len(&self) -> usize {
        self.flat_string().chars().count()
    }

    /// printed at column col, continuation lines indented by indent tabs
    pub fn pretty(&self, indent: usize, col: usize, out: &mut String) {
        // past MAX_INDENT a term stays on 1 line: deep generated proofs would be mostly tabs
        if col + self.flat_len() <= WIDTH || indent >= MAX_INDENT {
            return self.flat(out);
        }
        match self {
            Sx::Atom(_) | Sx::Dotted(..) => self.flat(out),
            Sx::Pre(p, x) => {
                out.push_str(p);
                x.pretty(indent, col + p.len(), out);
            }
            Sx::List(xs, at) => {
                let toks = Self::tokens(xs, *at);
                out.push('(');
                let mut col = col + 1;
                let inner = (indent + 1) * TAB;
                for (i, t) in toks.into_iter().enumerate() {
                    let w = t.map_or(1, Sx::flat_len);
                    if i > 0 {
                        if col + 1 + w <= WIDTH {
                            out.push(' ');
                            col += 1;
                        } else {
                            out.push('\n');
                            out.push_str(&"\t".repeat(indent + 1));
                            col = inner;
                        }
                    }
                    match t {
                        None => {
                            out.push('@');
                            col += 1;
                        }
                        Some(t) => {
                            let start = out.len();
                            t.pretty(indent + 1, col, out);
                            col = match out[start..].rfind('\n') {
                                Some(nl) => {
                                    let line = &out[start + nl + 1..];
                                    line.chars().filter(|&c| c == '\t').count() * TAB
                                        + line.chars().filter(|&c| c != '\t').count()
                                }
                                None => col + out[start..].chars().count(),
                            };
                        }
                    }
                }
                out.push(')');
            }
        }
    }

    pub fn pretty_string(&self, indent: usize) -> String {
        let mut s = String::new();
        self.pretty(indent, indent * TAB, &mut s);
        s
    }
}

/// the S-expressions of MMU text, `--` comments skipped
pub fn read_mmu(text: &str) -> Result<Vec<Sx>, String> {
    let b = text.as_bytes();
    let mut i = 0;
    let mut stack: Vec<Vec<Sx>> = vec![vec![]];
    while i < b.len() {
        match b[i] {
            b' ' | b'\t' | b'\n' | b'\r' => i += 1,
            b'-' if b.get(i + 1) == Some(&b'-') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' => {
                stack.push(vec![]);
                i += 1;
            }
            b')' => {
                let xs = stack.pop().ok_or("unbalanced )")?;
                stack.last_mut().ok_or_else(|| format!("unbalanced ) at byte {i}"))?.push(Sx::list(xs));
                i += 1;
            }
            _ => {
                let start = i;
                while i < b.len() && !matches!(b[i], b' ' | b'\t' | b'\n' | b'\r' | b'(' | b')') {
                    i += 1;
                }
                stack.last_mut().expect("nonempty").push(Sx::atom(&text[start..i]));
            }
        }
    }
    match stack.pop() {
        Some(top) if stack.is_empty() => Ok(top),
        _ => Err("unbalanced (".into()),
    }
}

pub fn comment_lines(text: &str, indent: usize, out: &mut String) {
    for line in text.trim_end().lines() {
        let line = line.trim_end();
        let line = line.strip_prefix(' ').unwrap_or(line);
        let _ = writeln!(out, "{}#{}{}", "\t".repeat(indent), if line.is_empty() { "" } else { " " }, line);
    }
}
