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

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Tok<'a> {
    Open,
    Close,
    Atom(&'a str),
}

fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r')
}

/// the tokens of MMU text, `--` comments skipped
pub fn tokens(text: &str) -> impl Iterator<Item = Tok<'_>> {
    let b = text.as_bytes();
    let mut i = 0;
    std::iter::from_fn(move || {
        loop {
            match *b.get(i)? {
                c if is_space(c) => i += 1,
                b'-' if b.get(i + 1) == Some(&b'-') => {
                    while i < b.len() && b[i] != b'\n' {
                        i += 1;
                    }
                }
                b'(' => {
                    i += 1;
                    return Some(Tok::Open);
                }
                b')' => {
                    i += 1;
                    return Some(Tok::Close);
                }
                _ => {
                    let start = i;
                    while i < b.len() && !is_space(b[i]) && !matches!(b[i], b'(' | b')') {
                        i += 1;
                    }
                    return Some(Tok::Atom(&text[start..i]));
                }
            }
        }
    })
}

/// the S-expressions of MMU text, `--` comments skipped
pub fn read_mmu(text: &str) -> Result<Vec<Sx>, String> {
    let mut stack: Vec<Vec<Sx>> = vec![vec![]];
    for t in tokens(text) {
        match t {
            Tok::Open => stack.push(vec![]),
            Tok::Close => {
                let xs = stack.pop().expect("nonempty");
                stack.last_mut().ok_or("unbalanced )")?.push(Sx::list(xs));
            }
            Tok::Atom(a) => stack.last_mut().expect("nonempty").push(Sx::atom(a)),
        }
    }
    match stack.pop() {
        Some(top) if stack.is_empty() => Ok(top),
        _ => Err("unbalanced (".into()),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Lex {
    Gap,
    Atom,
    /// a `-` that starts a token
    Dash,
    Comment,
}

/// MMU text written in chunks, split into its top-level lists: f gets each one's text as it closes;
/// top-level atoms and comments are skipped as `read_mmu`'s callers skip them
pub struct MmuItems<F> {
    f: F,
    item: Vec<u8>,
    depth: usize,
    lex: Lex,
    err: Option<String>,
}

impl<F: FnMut(&str) -> Result<(), String>> MmuItems<F> {
    pub fn new(f: F) -> Self {
        MmuItems { f, item: vec![], depth: 0, lex: Lex::Gap, err: None }
    }

    fn byte(&mut self, c: u8) -> Result<(), String> {
        if self.lex == Lex::Dash {
            self.lex = if c == b'-' { Lex::Comment } else { Lex::Atom };
        }
        match (self.lex, c) {
            (Lex::Comment, b'\n') => self.lex = Lex::Gap,
            (Lex::Comment, _) => {}
            (_, b'(') => {
                self.lex = Lex::Gap;
                self.depth += 1;
            }
            (_, b')') => {
                self.lex = Lex::Gap;
                self.depth = self.depth.checked_sub(1).ok_or("unbalanced )")?;
                if self.depth == 0 {
                    self.item.push(c);
                    let text = std::str::from_utf8(&self.item).map_err(|e| format!("MMU text: {e}"))?;
                    (self.f)(text)?;
                    self.item.clear();
                    return Ok(());
                }
            }
            (_, c) if is_space(c) => self.lex = Lex::Gap,
            (Lex::Gap, b'-') => self.lex = Lex::Dash,
            _ => self.lex = Lex::Atom,
        }
        if self.depth > 0 {
            self.item.push(c);
        }
        Ok(())
    }

    /// the first error of f or of the text's nesting
    pub fn finish(self) -> Result<(), String> {
        match self.err {
            Some(e) => Err(e),
            None if self.depth > 0 => Err("unbalanced (".into()),
            None => Ok(()),
        }
    }
}

impl<F: FnMut(&str) -> Result<(), String>> std::io::Write for MmuItems<F> {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        if self.err.is_none() {
            if let Err(e) = buf.iter().try_for_each(|&c| self.byte(c)) {
                self.err = Some(e);
            }
        }
        match &self.err {
            Some(e) => Err(std::io::Error::other(e.clone())),
            None => Ok(buf.len()),
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

pub fn comment_lines(text: &str, indent: usize, out: &mut String) {
    for line in text.trim_end().lines() {
        let line = line.trim_end();
        let line = line.strip_prefix(' ').unwrap_or(line);
        let _ = writeln!(out, "{}#{}{}", "\t".repeat(indent), if line.is_empty() { "" } else { " " }, line);
    }
}

#[cfg(test)]
mod tests {
    use std::io::Write;

    use super::*;

    /// the items of text written in chunks of n bytes
    fn split(text: &str, n: usize) -> Result<Vec<String>, String> {
        let mut out = vec![];
        let mut items = MmuItems::new(|i: &str| {
            out.push(i.to_string());
            Ok(())
        });
        let written = text.as_bytes().chunks(n).try_for_each(|c| items.write_all(c));
        items.finish()?;
        written.map_err(|e| e.to_string())?;
        Ok(out)
    }

    #[test]
    fn items_at_every_chunk_size() {
        let text = "-- a comment (with ( parens\n(sort s)\n\n(def a-b () (s ())\n  -- ) inside\n  ((x s)) ())x--y\n(theorem t--u ((-- y\n) -x) () -)";
        let want =
            ["(sort s)", "(def a-b () (s ())\n  -- ) inside\n  ((x s)) ())", "(theorem t--u ((-- y\n) -x) () -)"];
        for n in 1..=text.len() {
            assert_eq!(split(text, n).unwrap(), want, "chunks of {n}");
        }
        let toks: Vec<_> = tokens(want[2]).collect();
        assert_eq!(toks, [
            Tok::Open,
            Tok::Atom("theorem"),
            Tok::Atom("t--u"),
            Tok::Open,
            Tok::Open,
            Tok::Close,
            Tok::Atom("-x"),
            Tok::Close,
            Tok::Open,
            Tok::Close,
            Tok::Atom("-"),
            Tok::Close
        ]);
        assert_eq!(read_mmu(want[1]).unwrap()[0].flat_string(), "(def a-b () (s ()) ((x s)) ())");
    }

    #[test]
    fn unbalanced() {
        assert_eq!(split("(a) b)", 2), Err("unbalanced )".into()));
        assert_eq!(split("(a (b)", 2), Err("unbalanced (".into()));
        assert_eq!(split("(a -- )\n", 2), Err("unbalanced (".into()));
    }

    #[test]
    fn errors_stop_the_writer() {
        let mut seen = 0;
        let mut items = MmuItems::new(|_: &str| {
            seen += 1;
            Err("no".to_string())
        });
        assert!(items.write_all(b"(a)").is_err());
        assert!(items.write_all(b"(b)").is_err());
        assert_eq!(items.finish(), Err("no".into()));
        assert_eq!(seen, 1);
    }

    #[test]
    fn a_huge_item() {
        let n = 1 << 20;
        let text = format!("{}{}{} (x)", "(a ".repeat(n), "b ".repeat(n), ")".repeat(n));
        let items = split(&text, 4096).unwrap();
        assert_eq!(items.len(), 2);
        assert_eq!(items[0].len(), text.len() - " (x)".len());
        assert_eq!(items[1], "(x)");
    }
}
