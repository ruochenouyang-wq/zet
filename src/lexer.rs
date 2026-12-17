//! Clean deterministic lexer for Zet (`.zet`).

use crate::ast::Span;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    // Keywords
    Import,
    Budget,
    Without,
    Def,
    DefUnique,
    Theorem,
    SoftType,
    Cluster,
    Instance,
    SimpAdd,
    InductionRule,
    AssertBudget,
    Let,
    Fresh,
    Conv,
    By,
    Calc,
    ByCluster,
    Forall,
    Exists,
    ExistsUnique,
    In,
    Set,
    Wff,
    // Identifiers & Literals
    Ident(String),
    StrLit(String),
    Underscore,
    // Punctuation & Operators
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    ColonEq,
    Semi,
    Dot,
    Plus,
    At,       // @
    Le,       // <=
    Subtype,  // <:
    LArrow,   // <-
    Arrow,    // ->
    Iff,      // <->
    And,      // /\
    Or,       // \/
    Not,      // ~
    Eq,       // =
    Eof,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub fn lex(src: &str) -> Result<Vec<Token>, String> {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut i = 0;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut tokens = Vec::new();

    while i < n {
        let c = bytes[i];
        // Whitespace
        if c == b' ' || c == b'\t' || c == b'\r' {
            i += 1;
            col += 1;
            continue;
        }
        if c == b'\n' {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }
        // Line comment `-- ...`
        if c == b'-' && i + 1 < n && bytes[i + 1] == b'-' {
            i += 2;
            col += 2;
            while i < n && bytes[i] != b'\n' {
                i += 1;
                col += 1;
            }
            continue;
        }

        let span = Span { line, col };

        // String literal `"..."`
        if c == b'"' {
            i += 1;
            col += 1;
            let mut raw = Vec::new();
            let mut closed = false;
            while i < n {
                let b = bytes[i];
                if b == b'"' {
                    i += 1;
                    col += 1;
                    closed = true;
                    break;
                } else if b == b'\\' && i + 1 < n {
                    let esc = bytes[i + 1];
                    match esc {
                        b'"' => raw.push(b'"'),
                        b'\\' => raw.push(b'\\'),
                        b'n' => raw.push(b'\n'),
                        b't' => raw.push(b'\t'),
                        other => return Err(format!("{}:{}: unknown escape \\{}", line, col, other as char)),
                    }
                    i += 2;
                    col += 2;
                } else if b == b'\n' {
                    return Err(format!("{}:{}: unclosed string literal", span.line, span.col));
                } else {
                    raw.push(b);
                    i += 1;
                    col += 1;
                }
            }
            if !closed {
                return Err(format!("{}:{}: unclosed string literal", span.line, span.col));
            }
            let s = String::from_utf8(raw)
                .map_err(|_| format!("{}:{}: invalid UTF-8 in string literal", span.line, span.col))?;
            tokens.push(Token { kind: TokenKind::StrLit(s), span });
            continue;
        }

        // Multi-char operators
        if c == b'<' && i + 2 < n && bytes[i + 1] == b'-' && bytes[i + 2] == b'>' {
            tokens.push(Token { kind: TokenKind::Iff, span });
            i += 3; col += 3; continue;
        }
        if c == b'<' && i + 1 < n && bytes[i + 1] == b'=' {
            tokens.push(Token { kind: TokenKind::Le, span });
            i += 2; col += 2; continue;
        }
        if c == b'<' && i + 1 < n && bytes[i + 1] == b':' {
            tokens.push(Token { kind: TokenKind::Subtype, span });
            i += 2; col += 2; continue;
        }
        if c == b'<' && i + 1 < n && bytes[i + 1] == b'-' {
            tokens.push(Token { kind: TokenKind::LArrow, span });
            i += 2; col += 2; continue;
        }
        if c == b'-' && i + 1 < n && bytes[i + 1] == b'>' {
            tokens.push(Token { kind: TokenKind::Arrow, span });
            i += 2; col += 2; continue;
        }
        if c == b':' && i + 1 < n && bytes[i + 1] == b'=' {
            tokens.push(Token { kind: TokenKind::ColonEq, span });
            i += 2; col += 2; continue;
        }
        if c == b'/' && i + 1 < n && bytes[i + 1] == b'\\' {
            tokens.push(Token { kind: TokenKind::And, span });
            i += 2; col += 2; continue;
        }
        if c == b'\\' && i + 1 < n && bytes[i + 1] == b'/' {
            tokens.push(Token { kind: TokenKind::Or, span });
            i += 2; col += 2; continue;
        }

        // Single-char punctuation
        let single = match c {
            b'(' => Some(TokenKind::LParen),
            b')' => Some(TokenKind::RParen),
            b'{' => Some(TokenKind::LBrace),
            b'}' => Some(TokenKind::RBrace),
            b'[' => Some(TokenKind::LBracket),
            b']' => Some(TokenKind::RBracket),
            b',' => Some(TokenKind::Comma),
            b':' => Some(TokenKind::Colon),
            b';' => Some(TokenKind::Semi),
            b'.' => Some(TokenKind::Dot),
            b'+' => Some(TokenKind::Plus),
            b'@' => Some(TokenKind::At),
            b'~' => Some(TokenKind::Not),
            b'=' => Some(TokenKind::Eq),
            _ => None,
        };
        if let Some(kind) = single {
            tokens.push(Token { kind, span });
            i += 1; col += 1; continue;
        }

        // Identifiers & keywords
        if c.is_ascii_alphabetic() || c == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
                col += 1;
            }
            let word = &src[start..i];
            // Check `exists!`
            if word == "exists" && i < n && bytes[i] == b'!' {
                i += 1;
                col += 1;
                tokens.push(Token { kind: TokenKind::ExistsUnique, span });
                continue;
            }
            let kind = match word {
                "import" => TokenKind::Import,
                "budget" => TokenKind::Budget,
                "without" => TokenKind::Without,
                "def" => TokenKind::Def,
                "def_unique" => TokenKind::DefUnique,
                "theorem" => TokenKind::Theorem,
                "soft_type" => TokenKind::SoftType,
                "cluster" => TokenKind::Cluster,
                "instance" => TokenKind::Instance,
                "simp_add" => TokenKind::SimpAdd,
                "induction_rule" => TokenKind::InductionRule,
                "assert_budget" => TokenKind::AssertBudget,
                "let" => TokenKind::Let,
                "fresh" => TokenKind::Fresh,
                "conv" => TokenKind::Conv,
                "by" => TokenKind::By,
                "calc" => TokenKind::Calc,
                "by_cluster" => TokenKind::ByCluster,
                "forall" => TokenKind::Forall,
                "exists" => TokenKind::Exists,
                "in" => TokenKind::In,
                "set" => TokenKind::Set,
                "wff" => TokenKind::Wff,
                "_" => TokenKind::Underscore,
                other => TokenKind::Ident(other.to_string()),
            };
            tokens.push(Token { kind, span });
            continue;
        }

        return Err(format!("{}:{}: unexpected character '{}'", line, col, c as char));
    }

    tokens.push(Token { kind: TokenKind::Eof, span: Span { line, col } });
    Ok(tokens)
}
