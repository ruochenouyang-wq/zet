//! Recursive-descent parser for Zet (`.zet`).
//!
//! Grammar overview:
//!   program   := item* EOF
//!   item      := `import` STR `;`
//!              | `budget` `[` budget_expr `]` `{` item* `}`
//!              | `def` IDENT binder* `:` sort `:=` expr `;`
//!              | `theorem` IDENT binder* hyp* `:` expr `:=` proof `;`
//!              | `assert_budget` IDENT `<=` `[` budget_expr `]` `;`
//!   binder    := `{` (`.`? IDENT)+ `:` sort `}`
//!              | `(` IDENT+ `:` sort IDENT* `)`
//!   hyp       := `(` IDENT `:` expr `)`
//!   expr      := iff_expr
//!   iff_expr  := imp_expr (`<->` imp_expr)*
//!   imp_expr  := or_expr (`->` imp_expr)?
//!   or_expr   := and_expr (`\/` and_expr)*
//!   and_expr  := prefix_expr (`/\` prefix_expr)*
//!   prefix_expr := `~` prefix_expr
//!                | (`forall` | `exists` | `exists!`) IDENT+ `,` expr
//!                | atom_expr ((`=` | `in`) atom_expr)?
//!   atom_expr := `(` expr `)` | `_` | IDENT (`(` (expr (`,` expr)*)? `)`)?
//!   proof     := `let` IDENT (`:` expr)? `:=` proof `;` proof
//!              | `fresh` IDENT+ `;` proof
//!              | `conv` `(` expr `,` proof `)`
//!              | IDENT (`(` proof_call_args `)`)?
//!   proof_call_args := (expr_list)? (`;` proof_list)?

use crate::ast::*;
use crate::lexer::{Token, TokenKind};

const MAX_PARSE_DEPTH: usize = 96;

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, pos: 0, depth: 0 }
    }

    fn enter(&mut self, sp: Span) -> Result<(), String> {
        self.depth += 1;
        if self.depth > MAX_PARSE_DEPTH {
            Err(format!("{}:{}: exceeded maximum nesting depth ({})", sp.line, sp.col, MAX_PARSE_DEPTH))
        } else {
            Ok(())
        }
    }

    fn leave(&mut self) {
        self.depth -= 1;
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.pos]
    }

    fn peek_kind(&self) -> &TokenKind {
        &self.tokens[self.pos].kind
    }

    fn peek_next_kind(&self) -> &TokenKind {
        if self.pos + 1 < self.tokens.len() {
            &self.tokens[self.pos + 1].kind
        } else {
            &TokenKind::Eof
        }
    }

    fn span(&self) -> Span {
        self.peek().span
    }

    fn bump(&mut self) -> Token {
        let tok = self.tokens[self.pos].clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn expect(&mut self, expected: &TokenKind) -> Result<Span, String> {
        let tok = self.peek().clone();
        if &tok.kind == expected {
            self.bump();
            Ok(tok.span)
        } else {
            Err(format!(
                "{}:{}: expected {:?}, got {:?}",
                tok.span.line, tok.span.col, expected, tok.kind
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<(String, Span), String> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Ident(s) => {
                self.bump();
                Ok((s, tok.span))
            }
            _ => Err(format!(
                "{}:{}: expected identifier, got {:?}",
                tok.span.line, tok.span.col, tok.kind
            )),
        }
    }

    fn parse_sort(&mut self) -> Result<Sort, String> {
        let tok = self.bump();
        match tok.kind {
            TokenKind::Wff => Ok(Sort::Wff),
            TokenKind::Set => Ok(Sort::Set),
            _ => Err(format!(
                "{}:{}: expected sort 'wff' or 'set', got {:?}",
                tok.span.line, tok.span.col, tok.kind
            )),
        }
    }

    fn parse_ident_list_bracketed(&mut self) -> Result<Vec<String>, String> {
        self.expect(&TokenKind::LBracket)?;
        let mut names = Vec::new();
        if self.peek_kind() != &TokenKind::RBracket {
            loop {
                let (nm, _) = self.expect_ident()?;
                names.push(nm);
                if self.peek_kind() == &TokenKind::Comma {
                    self.bump();
                } else {
                    break;
                }
            }
        }
        self.expect(&TokenKind::RBracket)?;
        Ok(names)
    }

    /// Parse budget expression inside `[ ... ]`:
    ///   - `FOL`, `BST`, `Z`, `Z_Reg`, `ZF`, `ZFC`, `Inacc1`, `Inacc2`, `TG`
    ///   - `ax_ext, ax_emp` (explicit comma-separated axiom list)
    ///   - `<base> + [ax_ac]` / `<base> without [ax_rep, ax_ac]` (chainable)
    fn parse_budget_bracketed(&mut self) -> Result<BudgetExpr, String> {
        self.expect(&TokenKind::LBracket)?;
        let (first, _) = self.expect_ident()?;
        let mut expr = if self.peek_kind() == &TokenKind::Comma || first.starts_with("ax_") {
            let mut axs = vec![first];
            while self.peek_kind() == &TokenKind::Comma {
                self.bump();
                let (nm, _) = self.expect_ident()?;
                axs.push(nm);
            }
            BudgetExpr::Explicit(axs)
        } else {
            BudgetExpr::Profile(first)
        };
        let mut ops = 0usize;
        loop {
            match self.peek_kind() {
                TokenKind::Plus => {
                    let op_sp = self.bump().span;
                    self.enter(op_sp)?;
                    ops += 1;
                    let axs = if self.peek_kind() == &TokenKind::LBracket {
                        self.parse_ident_list_bracketed()?
                    } else {
                        let (nm, _) = self.expect_ident()?;
                        vec![nm]
                    };
                    expr = BudgetExpr::Add(Box::new(expr), axs);
                }
                TokenKind::Without => {
                    let op_sp = self.bump().span;
                    self.enter(op_sp)?;
                    ops += 1;
                    let axs = if self.peek_kind() == &TokenKind::LBracket {
                        self.parse_ident_list_bracketed()?
                    } else {
                        let (nm, _) = self.expect_ident()?;
                        vec![nm]
                    };
                    expr = BudgetExpr::Without(Box::new(expr), axs);
                }
                _ => break,
            }
        }
        self.depth -= ops;
        self.expect(&TokenKind::RBracket)?;
        Ok(expr)
    }

    fn parse_program(&mut self) -> Result<Program, String> {
        let mut items = Vec::new();
        while self.peek_kind() != &TokenKind::Eof {
            items.push(self.parse_item()?);
        }
        Ok(Program { items })
    }

    fn parse_item(&mut self) -> Result<Item, String> {
        let sp = self.span();
        self.enter(sp)?;
        let res = self.parse_item_inner();
        self.leave();
        res
    }

    fn parse_item_inner(&mut self) -> Result<Item, String> {
        let sp = self.span();
        match self.peek_kind().clone() {
            TokenKind::Import => {
                self.bump();
                let tok = self.bump();
                let path = match tok.kind {
                    TokenKind::StrLit(s) => s,
                    _ => return Err(format!("{}:{}: expected string literal after 'import'", tok.span.line, tok.span.col)),
                };
                self.expect(&TokenKind::Semi)?;
                Ok(Item::Import { path, span: sp })
            }
            TokenKind::Budget => {
                self.bump();
                let budget = self.parse_budget_bracketed()?;
                self.expect(&TokenKind::LBrace)?;
                let mut items = Vec::new();
                while self.peek_kind() != &TokenKind::RBrace {
                    if self.peek_kind() == &TokenKind::Eof {
                        return Err(format!("{}:{}: unclosed 'budget' block", sp.line, sp.col));
                    }
                    items.push(self.parse_item()?);
                }
                self.expect(&TokenKind::RBrace)?;
                Ok(Item::BudgetBlock { budget, items, span: sp })
            }
            TokenKind::Def => {
                self.bump();
                let (name, _) = self.expect_ident()?;
                let (params, hyps) = self.parse_binders_and_hyps(false)?;
                if !hyps.is_empty() {
                    return Err(format!("{}:{}: 'def' cannot declare proof hypotheses", sp.line, sp.col));
                }
                self.expect(&TokenKind::Colon)?;
                let ret_sort = self.parse_sort()?;
                self.expect(&TokenKind::ColonEq)?;
                let body = self.parse_expr()?;
                self.expect(&TokenKind::Semi)?;
                Ok(Item::Def { name, params, ret_sort, body, span: sp })
            }
            TokenKind::At => {
                self.bump();
                self.expect(&TokenKind::LBracket)?;
                let (attr, asp) = self.expect_ident()?;
                if attr != "simp" {
                    return Err(format!("{}:{}: unknown attribute '@[{}]' (supported: @[simp])", asp.line, asp.col, attr));
                }
                self.expect(&TokenKind::RBracket)?;
                self.expect(&TokenKind::Theorem)?;
                let (name, _) = self.expect_ident()?;
                let (params, hyps) = self.parse_binders_and_hyps(true)?;
                self.expect(&TokenKind::Colon)?;
                let concl = self.parse_expr()?;
                self.expect(&TokenKind::ColonEq)?;
                let proof = self.parse_proof()?;
                self.expect(&TokenKind::Semi)?;
                Ok(Item::Theorem { name, params, hyps, concl, proof, is_simp: true, span: sp })
            }
            TokenKind::Theorem => {
                self.bump();
                let (name, _) = self.expect_ident()?;
                let (params, hyps) = self.parse_binders_and_hyps(true)?;
                self.expect(&TokenKind::Colon)?;
                let concl = self.parse_expr()?;
                self.expect(&TokenKind::ColonEq)?;
                let proof = self.parse_proof()?;
                self.expect(&TokenKind::Semi)?;
                Ok(Item::Theorem { name, params, hyps, concl, proof, is_simp: false, span: sp })
            }
            TokenKind::DefUnique => {
                self.bump();
                let (name, _) = self.expect_ident()?;
                let (params, hyps) = self.parse_binders_and_hyps(false)?;
                if !hyps.is_empty() {
                    return Err(format!("{}:{}: 'def_unique' cannot declare proof hypotheses", sp.line, sp.col));
                }
                self.expect(&TokenKind::Colon)?;
                let ret_sort = self.parse_sort()?;
                if ret_sort != Sort::Wff {
                    return Err(format!("{}:{}: 'def_unique' must return 'wff' (conservative relational encoding)", sp.line, sp.col));
                }
                self.expect(&TokenKind::ColonEq)?;
                let body = self.parse_expr()?;
                self.expect(&TokenKind::By)?;
                let witness_proof = if self.peek_kind() == &TokenKind::LBrace {
                    self.parse_tactic_block(self.span())?
                } else {
                    self.parse_proof()?
                };
                self.expect(&TokenKind::Semi)?;
                Ok(Item::DefUnique { name, params, body, witness_proof, span: sp })
            }
            TokenKind::SoftType => {
                self.bump();
                let (name, _) = self.expect_ident()?;
                let alias_of = if self.peek_kind() == &TokenKind::ColonEq {
                    self.bump();
                    let (target, _) = self.expect_ident()?;
                    Some(target)
                } else {
                    None
                };
                self.expect(&TokenKind::Semi)?;
                Ok(Item::SoftTypeDecl { name, alias_of, span: sp })
            }
            TokenKind::Cluster => {
                self.bump();
                let (kw, ksp) = self.expect_ident()?;
                let kind = match kw.as_str() {
                    "sub" => ClusterKind::Sub,
                    "term" => ClusterKind::Term,
                    "attr" => ClusterKind::Attr,
                    other => return Err(format!("{}:{}: expected 'sub', 'term', or 'attr' after 'cluster', got '{}'", ksp.line, ksp.col, other)),
                };
                let (sub_pred, sup_pred) = if kind == ClusterKind::Sub {
                    let (sub_nm, _) = self.expect_ident()?;
                    self.expect(&TokenKind::Subtype)?;
                    let (sup_nm, _) = self.expect_ident()?;
                    (Some(sub_nm), Some(sup_nm))
                } else {
                    (None, None)
                };
                self.expect(&TokenKind::By)?;
                let (thm_name, _) = self.expect_ident()?;
                self.expect(&TokenKind::Semi)?;
                Ok(Item::Cluster { kind, label: None, sub_pred, sup_pred, thm_name, span: sp })
            }
            TokenKind::Instance => {
                self.bump();
                let (label, _) = self.expect_ident()?;
                self.expect(&TokenKind::By)?;
                let (thm_name, _) = self.expect_ident()?;
                self.expect(&TokenKind::Semi)?;
                Ok(Item::Cluster { kind: ClusterKind::Instance, label: Some(label), sub_pred: None, sup_pred: None, thm_name, span: sp })
            }
            TokenKind::SimpAdd => {
                self.bump();
                let (thm_name, _) = self.expect_ident()?;
                self.expect(&TokenKind::Semi)?;
                Ok(Item::SimpAdd { thm_name, span: sp })
            }
            TokenKind::InductionRule => {
                self.bump();
                let (thm_name, _) = self.expect_ident()?;
                self.expect(&TokenKind::Semi)?;
                Ok(Item::InductionRule { thm_name, span: sp })
            }
            TokenKind::AssertBudget => {
                self.bump();
                let (thm_name, _) = self.expect_ident()?;
                self.expect(&TokenKind::Le)?;
                let budget = self.parse_budget_bracketed()?;
                self.expect(&TokenKind::Semi)?;
                Ok(Item::AssertBudget { thm_name, budget, span: sp })
            }
            other => Err(format!(
                "{}:{}: unexpected token {:?} at top level",
                sp.line, sp.col, other
            )),
        }
    }

    /// Parse parameter binders `{x .y: set}`, `(a b: set)`, `(ph: wff x y)` and (if allowed)
    /// hypotheses `(h: expr)` before the top-level `:` of the return type / conclusion.
    fn parse_binders_and_hyps(&mut self, allow_hyps: bool) -> Result<(Vec<Param>, Vec<HypDecl>), String> {
        let mut params = Vec::new();
        let mut hyps = Vec::new();
        loop {
            match self.peek_kind() {
                TokenKind::LBrace => {
                    if !hyps.is_empty() {
                        return Err(format!(
                            "{}:{}: parameter binders must precede hypotheses",
                            self.span().line, self.span().col
                        ));
                    }
                    self.bump();
                    let mut group = Vec::new();
                    while self.peek_kind() != &TokenKind::Colon {
                        let is_dummy = if self.peek_kind() == &TokenKind::Dot {
                            self.bump();
                            true
                        } else {
                            false
                        };
                        let (nm, bsp) = self.expect_ident()?;
                        group.push((nm, is_dummy, bsp));
                    }
                    self.expect(&TokenKind::Colon)?;
                    let sort = self.parse_sort()?;
                    self.expect(&TokenKind::RBrace)?;
                    for (nm, is_dummy, bsp) in group {
                        params.push(Param {
                            name: nm,
                            sort,
                            kind: if is_dummy { BinderKind::Dummy } else { BinderKind::Bound },
                            span: bsp,
                        });
                    }
                }
                TokenKind::LParen => {
                    // Disambiguate `(a b: set x)` parameter binder vs `(h: <formula>)` hypothesis!
                    // Look ahead after `(` and first ident(s) + `:`: if next token is `wff` or `set`, it's a param binder!
                    let save = self.pos;
                    self.bump(); // `(`
                    let mut names = Vec::new();
                    let mut is_param = false;
                    while let TokenKind::Ident(nm) = self.peek_kind().clone() {
                        let bsp = self.span();
                        self.bump();
                        names.push((nm, bsp));
                    }
                    if !names.is_empty() && self.peek_kind() == &TokenKind::Colon {
                        let after_colon = self.peek_next_kind().clone();
                        if matches!(after_colon, TokenKind::Wff | TokenKind::Set) {
                            is_param = true;
                        }
                    }

                    if is_param {
                        self.expect(&TokenKind::Colon)?;
                        let sort = self.parse_sort()?;
                        let mut deps = Vec::new();
                        while self.peek_kind() != &TokenKind::RParen {
                            let (dep, _) = self.expect_ident()?;
                            deps.push(dep);
                        }
                        self.expect(&TokenKind::RParen)?;
                        for (nm, bsp) in names {
                            params.push(Param {
                                name: nm,
                                sort,
                                kind: BinderKind::Regular { deps: deps.clone() },
                                span: bsp,
                            });
                        }
                    } else {
                        if !allow_hyps {
                            return Err(format!(
                                "{}:{}: expected parameter binder `(x: set)` or `(ph: wff)`",
                                self.tokens[save].span.line, self.tokens[save].span.col
                            ));
                        }
                        // Backtrack and parse hypothesis `(h: expr)` or soft-type binder `(n m: Nat)`
                        self.pos = save;
                        let hsp = self.expect(&TokenKind::LParen)?;
                        let mut hnames = Vec::new();
                        let (first_h, _) = self.expect_ident()?;
                        hnames.push(first_h);
                        while self.peek_kind() != &TokenKind::Colon {
                            let (more_h, _) = self.expect_ident()?;
                            hnames.push(more_h);
                        }
                        self.expect(&TokenKind::Colon)?;
                        let formula = self.parse_expr()?;
                        self.expect(&TokenKind::RParen)?;
                        for hname in hnames {
                            hyps.push(HypDecl { name: hname, formula: formula.clone(), span: hsp });
                        }
                    }
                }
                _ => break,
            }
        }
        Ok((params, hyps))
    }

    // --- Expressions (precedence: <-> < -> < \/ < /\ < ~ / quantifiers < = / in < atom) ---

    fn parse_expr(&mut self) -> Result<Expr, String> {
        let sp = self.span();
        self.enter(sp)?;
        let res = self.parse_iff();
        self.leave();
        res
    }

    fn parse_iff(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_imp()?;
        let mut links = 0usize;
        while self.peek_kind() == &TokenKind::Iff {
            let sp = self.bump().span;
            self.enter(sp)?;
            links += 1;
            let rhs = self.parse_imp()?;
            lhs = Expr::App { head: "wb".to_string(), args: vec![lhs, rhs], span: sp };
        }
        self.depth -= links;
        Ok(lhs)
    }

    fn parse_imp(&mut self) -> Result<Expr, String> {
        let mut parts = vec![self.parse_or()?];
        let mut spans = Vec::new();
        while self.peek_kind() == &TokenKind::Arrow {
            let sp = self.bump().span;
            self.enter(sp)?;
            spans.push(sp);
            parts.push(self.parse_or()?);
        }
        self.depth -= spans.len();
        let mut acc = parts.pop().unwrap();
        for (lhs, sp) in parts.into_iter().zip(spans.into_iter()).rev() {
            acc = Expr::App { head: "wi".to_string(), args: vec![lhs, acc], span: sp };
        }
        Ok(acc)
    }

    fn parse_or(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_and()?;
        let mut links = 0usize;
        while self.peek_kind() == &TokenKind::Or {
            let sp = self.bump().span;
            self.enter(sp)?;
            links += 1;
            let rhs = self.parse_and()?;
            lhs = Expr::App { head: "wo".to_string(), args: vec![lhs, rhs], span: sp };
        }
        self.depth -= links;
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_prefix()?;
        let mut links = 0usize;
        while self.peek_kind() == &TokenKind::And {
            let sp = self.bump().span;
            self.enter(sp)?;
            links += 1;
            let rhs = self.parse_prefix()?;
            lhs = Expr::App { head: "wa".to_string(), args: vec![lhs, rhs], span: sp };
        }
        self.depth -= links;
        Ok(lhs)
    }

    fn parse_prefix(&mut self) -> Result<Expr, String> {
        let sp = self.span();
        self.enter(sp)?;
        let res = self.parse_prefix_inner();
        self.leave();
        res
    }

    fn parse_prefix_inner(&mut self) -> Result<Expr, String> {
        match self.peek_kind().clone() {
            TokenKind::Not => {
                let sp = self.bump().span;
                let sub = self.parse_prefix()?;
                Ok(Expr::App { head: "wn".to_string(), args: vec![sub], span: sp })
            }
            TokenKind::Forall | TokenKind::Exists | TokenKind::ExistsUnique => {
                let qtok = self.bump();
                let qhead = match qtok.kind {
                    TokenKind::Forall => "wal",
                    TokenKind::Exists => "wex",
                    TokenKind::ExistsUnique => "weu",
                    _ => unreachable!(),
                };
                let mut vars = Vec::new();
                while let TokenKind::Ident(_) = self.peek_kind() {
                    let (v, vsp) = self.expect_ident()?;
                    self.enter(vsp)?;
                    vars.push((v, vsp));
                }
                if vars.is_empty() {
                    return Err(format!("{}:{}: quantifier requires at least one bound variable", qtok.span.line, qtok.span.col));
                }
                self.expect(&TokenKind::Comma)?;
                let mut body = self.parse_expr()?;
                self.depth -= vars.len();
                for (v, vsp) in vars.into_iter().rev() {
                    body = Expr::App {
                        head: qhead.to_string(),
                        args: vec![Expr::Var(v, vsp), body],
                        span: qtok.span,
                    };
                }
                Ok(body)
            }
            _ => {
                let lhs = self.parse_atom()?;
                match self.peek_kind() {
                    TokenKind::Eq => {
                        let sp = self.bump().span;
                        let rhs = self.parse_atom()?;
                        Ok(Expr::App { head: "weq".to_string(), args: vec![lhs, rhs], span: sp })
                    }
                    TokenKind::In => {
                        let sp = self.bump().span;
                        let rhs = self.parse_atom()?;
                        Ok(Expr::App { head: "wel".to_string(), args: vec![lhs, rhs], span: sp })
                    }
                    _ => Ok(lhs),
                }
            }
        }
    }

    fn parse_atom(&mut self) -> Result<Expr, String> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::LParen => {
                self.bump();
                let e = self.parse_expr()?;
                self.expect(&TokenKind::RParen)?;
                Ok(e)
            }
            TokenKind::Underscore => {
                self.bump();
                Ok(Expr::Hole(tok.span))
            }
            TokenKind::Ident(nm) => {
                self.bump();
                if self.peek_kind() == &TokenKind::LParen {
                    self.bump();
                    let mut args = Vec::new();
                    if self.peek_kind() != &TokenKind::RParen {
                        loop {
                            args.push(self.parse_expr()?);
                            if self.peek_kind() == &TokenKind::Comma {
                                self.bump();
                            } else {
                                break;
                            }
                        }
                    }
                    self.expect(&TokenKind::RParen)?;
                    Ok(Expr::App { head: nm, args, span: tok.span })
                } else {
                    Ok(Expr::Var(nm, tok.span))
                }
            }
            _ => Err(format!(
                "{}:{}: expected expression, got {:?}",
                tok.span.line, tok.span.col, tok.kind
            )),
        }
    }

    // --- Proof Terms ---

    fn parse_proof(&mut self) -> Result<ProofTerm, String> {
        let sp = self.span();
        self.enter(sp)?;
        let res = self.parse_proof_inner(sp);
        self.leave();
        res
    }

    fn parse_proof_inner(&mut self, sp: Span) -> Result<ProofTerm, String> {
        match self.peek_kind().clone() {
            TokenKind::By => {
                self.bump();
                self.parse_tactic_block(sp)
            }
            TokenKind::Calc => {
                self.bump();
                let steps = self.parse_calc_steps(sp)?;
                Ok(ProofTerm::Calc { steps, span: sp })
            }
            TokenKind::ByCluster => {
                self.bump();
                Ok(ProofTerm::ByCluster(sp))
            }
            TokenKind::LParen => {
                self.bump();
                let inner = self.parse_proof()?;
                self.expect(&TokenKind::RParen)?;
                Ok(inner)
            }
            TokenKind::Let => {
                self.bump();
                let (name, _) = self.expect_ident()?;
                let ty = if self.peek_kind() == &TokenKind::Colon {
                    self.bump();
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                self.expect(&TokenKind::ColonEq)?;
                let value = Box::new(self.parse_proof()?);
                self.expect(&TokenKind::Semi)?;
                let body = Box::new(self.parse_proof()?);
                Ok(ProofTerm::Let { name, ty, value, body, span: sp })
            }
            TokenKind::Fresh => {
                self.bump();
                let mut vars = Vec::new();
                while let TokenKind::Ident(_) = self.peek_kind() {
                    let (v, vsp) = self.expect_ident()?;
                    self.enter(vsp)?;
                    vars.push(v);
                }
                if vars.is_empty() {
                    return Err(format!("{}:{}: 'fresh' requires at least one variable name", sp.line, sp.col));
                }
                self.expect(&TokenKind::Semi)?;
                let mut body = self.parse_proof()?;
                self.depth -= vars.len();
                for v in vars.into_iter().rev() {
                    body = ProofTerm::Fresh { name: v, body: Box::new(body), span: sp };
                }
                Ok(body)
            }
            TokenKind::Conv => {
                self.bump();
                self.expect(&TokenKind::LParen)?;
                let target = self.parse_expr()?;
                self.expect(&TokenKind::Comma)?;
                let subproof = Box::new(self.parse_proof()?);
                self.expect(&TokenKind::RParen)?;
                Ok(ProofTerm::Conv { target, subproof, span: sp })
            }
            TokenKind::Ident(name) => {
                self.bump();
                if self.peek_kind() == &TokenKind::LParen {
                    self.bump();
                    let mut expr_args = Vec::new();
                    let mut proof_args = Vec::new();
                    if self.peek_kind() != &TokenKind::RParen {
                        if self.peek_kind() == &TokenKind::Semi {
                            // `thm(; p1, p2)` — all expr args inferred!
                            self.bump();
                            if self.peek_kind() != &TokenKind::RParen {
                                loop {
                                    proof_args.push(self.parse_proof()?);
                                    if self.peek_kind() == &TokenKind::Comma {
                                        self.bump();
                                    } else {
                                        break;
                                    }
                                }
                            }
                        } else {
                            // Parse comma-separated expr args until `;` or `)`
                            loop {
                                expr_args.push(self.parse_expr()?);
                                if self.peek_kind() == &TokenKind::Comma {
                                    self.bump();
                                } else {
                                    break;
                                }
                            }
                            if self.peek_kind() == &TokenKind::Semi {
                                self.bump();
                                if self.peek_kind() != &TokenKind::RParen {
                                    loop {
                                        proof_args.push(self.parse_proof()?);
                                        if self.peek_kind() == &TokenKind::Comma {
                                            self.bump();
                                        } else {
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    self.expect(&TokenKind::RParen)?;
                    Ok(ProofTerm::Apply { name, expr_args, proof_args, span: sp })
                } else {
                    Ok(ProofTerm::HypRef(name, sp))
                }
            }
            other => Err(format!(
                "{}:{}: expected proof term, got {:?}",
                sp.line, sp.col, other
            )),
        }
    }

    fn parse_tactic_block(&mut self, sp: Span) -> Result<ProofTerm, String> {
        self.expect(&TokenKind::LBrace)?;
        let mut tactics = Vec::new();
        while self.peek_kind() != &TokenKind::RBrace {
            if self.peek_kind() == &TokenKind::Eof {
                return Err(format!("{}:{}: unclosed tactic block '{{'", sp.line, sp.col));
            }
            if tactics.len() >= 1024 {
                return Err(format!("{}:{}: tactic block exceeded 1024 tactics", self.span().line, self.span().col));
            }
            tactics.push(self.parse_tactic()?);
            if self.peek_kind() == &TokenKind::Semi {
                self.bump();
            } else if self.peek_kind() != &TokenKind::RBrace {
                return Err(format!(
                    "{}:{}: expected ';' or '}}' after tactic, got {:?}",
                    self.span().line, self.span().col, self.peek_kind()
                ));
            }
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(ProofTerm::By { tactics, span: sp })
    }

    fn parse_opt_expr_args(&mut self) -> Result<Vec<Expr>, String> {
        let mut args = Vec::new();
        if self.peek_kind() == &TokenKind::LParen {
            self.bump();
            if self.peek_kind() != &TokenKind::RParen {
                loop {
                    args.push(self.parse_expr()?);
                    if self.peek_kind() == &TokenKind::Comma {
                        self.bump();
                    } else {
                        break;
                    }
                }
            }
            self.expect(&TokenKind::RParen)?;
        }
        Ok(args)
    }

    fn parse_tactic(&mut self) -> Result<Tactic, String> {
        let sp = self.span();
        self.enter(sp)?;
        let res = self.parse_tactic_inner(sp);
        self.leave();
        res
    }

    fn parse_tactic_inner(&mut self, sp: Span) -> Result<Tactic, String> {
        match self.peek_kind().clone() {
            TokenKind::LBrace => {
                if let ProofTerm::By { tactics, .. } = self.parse_tactic_block(sp)? {
                    Ok(Tactic::Focus { tactics, span: sp })
                } else {
                    unreachable!()
                }
            }
            TokenKind::SoftType | TokenKind::ByCluster => {
                self.bump();
                Ok(Tactic::SoftType { span: sp })
            }
            TokenKind::Calc => {
                self.bump();
                let steps = self.parse_calc_steps(sp)?;
                Ok(Tactic::Calc { steps, span: sp })
            }
            TokenKind::Ident(kw) => {
                self.bump();
                match kw.as_str() {
                    "intro" | "intros" => {
                        let mut names = Vec::new();
                        while let TokenKind::Ident(_) = self.peek_kind() {
                            if names.len() >= 64 {
                                return Err(format!("{}:{}: too many identifiers in 'intro'", sp.line, sp.col));
                            }
                            let (nm, _) = self.expect_ident()?;
                            names.push(nm);
                        }
                        if names.is_empty() {
                            names.push("_h".to_string());
                        }
                        Ok(Tactic::Intro { names, span: sp })
                    }
                    "apply" => {
                        let (term, _) = self.expect_ident()?;
                        let expr_args = self.parse_opt_expr_args()?;
                        Ok(Tactic::Apply { term, expr_args, span: sp })
                    }
                    "exact" => {
                        let proof = self.parse_proof()?;
                        Ok(Tactic::Exact { proof, span: sp })
                    }
                    "rw" => {
                        self.expect(&TokenKind::LBracket)?;
                        let rev = if self.peek_kind() == &TokenKind::LArrow {
                            self.bump();
                            true
                        } else {
                            false
                        };
                        let (rule, _) = self.expect_ident()?;
                        let expr_args = self.parse_opt_expr_args()?;
                        self.expect(&TokenKind::RBracket)?;
                        let at_hyp = if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "at") {
                            self.bump();
                            let (hn, _) = self.expect_ident()?;
                            Some(hn)
                        } else {
                            None
                        };
                        Ok(Tactic::Rw { rev, rule, expr_args, at_hyp, span: sp })
                    }
                    "simp" => {
                        let extras = if self.peek_kind() == &TokenKind::LBracket {
                            self.parse_ident_list_bracketed()?
                        } else {
                            Vec::new()
                        };
                        Ok(Tactic::Simp { extras, span: sp })
                    }
                    "cases" => {
                        let (hyp, _) = self.expect_ident()?;
                        let mut with_names = Vec::new();
                        if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "with") {
                            self.bump();
                            while let TokenKind::Ident(_) = self.peek_kind() {
                                if with_names.len() >= 16 {
                                    return Err(format!("{}:{}: too many names after 'with'", sp.line, sp.col));
                                }
                                let (nm, _) = self.expect_ident()?;
                                with_names.push(nm);
                            }
                        }
                        Ok(Tactic::Cases { hyp, with_names, span: sp })
                    }
                    "induction" => {
                        let mut hyp = None;
                        let mut using_thm = None;
                        if matches!(self.peek_kind(), TokenKind::Ident(s) if s != "using") {
                            let (hn, _) = self.expect_ident()?;
                            hyp = Some(hn);
                        }
                        if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "using") {
                            self.bump();
                            let (tn, _) = self.expect_ident()?;
                            using_thm = Some(tn);
                        }
                        Ok(Tactic::Induction { hyp, using_thm, span: sp })
                    }
                    "use" => {
                        let witness = self.parse_expr()?;
                        Ok(Tactic::Use { witness, span: sp })
                    }
                    "have" => {
                        let (name, _) = self.expect_ident()?;
                        self.expect(&TokenKind::Colon)?;
                        let ty = self.parse_expr()?;
                        self.expect(&TokenKind::ColonEq)?;
                        let proof = self.parse_proof()?;
                        Ok(Tactic::Have { name, ty, proof, span: sp })
                    }
                    "split" | "constructor" => Ok(Tactic::Split { span: sp }),
                    "left" => Ok(Tactic::Left { span: sp }),
                    "right" => Ok(Tactic::Right { span: sp }),
                    "unfold" => {
                        let (def_name, _) = self.expect_ident()?;
                        let at_hyp = if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "at") {
                            self.bump();
                            let (hn, _) = self.expect_ident()?;
                            Some(hn)
                        } else {
                            None
                        };
                        Ok(Tactic::Unfold { def_name, at_hyp, span: sp })
                    }
                    "refl" | "rfl" => Ok(Tactic::Refl { span: sp }),
                    "assumption" => Ok(Tactic::Assumption { span: sp }),
                    "by_contra" => {
                        let name = if let TokenKind::Ident(_) = self.peek_kind() {
                            self.expect_ident()?.0
                        } else {
                            "_hc".to_string()
                        };
                        Ok(Tactic::ByContra { name, span: sp })
                    }
                    "contradiction" => Ok(Tactic::Contradiction { span: sp }),
                    "trivial" => Ok(Tactic::Trivial { span: sp }),
                    "eq_chain" | "congr" => Ok(Tactic::EqChain { span: sp }),
                    "arith" | "omega_arith" => Ok(Tactic::Arith { span: sp }),
                    "tauto" => Ok(Tactic::Tauto { span: sp }),
                    other => Err(format!(
                        "{}:{}: unknown tactic '{}'",
                        sp.line, sp.col, other
                    )),
                }
            }
            other => Err(format!(
                "{}:{}: expected tactic, got {:?}",
                sp.line, sp.col, other
            )),
        }
    }

    fn parse_calc_steps(&mut self, sp: Span) -> Result<Vec<CalcStep>, String> {
        self.expect(&TokenKind::LBrace)?;
        let mut steps = Vec::new();
        while self.peek_kind() != &TokenKind::RBrace {
            if self.peek_kind() == &TokenKind::Eof {
                return Err(format!("{}:{}: unclosed 'calc' block", sp.line, sp.col));
            }
            if steps.len() >= 128 {
                return Err(format!("{}:{}: 'calc' block exceeded 128 steps", self.span().line, self.span().col));
            }
            let ssp = self.span();
            // Parse lhs atom/expr up to `=`, `->`, or `<->`
            let full = self.parse_expr()?;
            let (lhs_raw, rel, rhs) = match full {
                Expr::App { ref head, ref args, .. } if head == "weq" && args.len() == 2 => {
                    (args[0].clone(), CalcRel::Eq, args[1].clone())
                }
                Expr::App { ref head, ref args, .. } if head == "wi" && args.len() == 2 => {
                    (args[0].clone(), CalcRel::Imp, args[1].clone())
                }
                Expr::App { ref head, ref args, .. } if head == "wb" && args.len() == 2 => {
                    (args[0].clone(), CalcRel::Iff, args[1].clone())
                }
                _ => {
                    return Err(format!(
                        "{}:{}: 'calc' step must have form `lhs = rhs`, `lhs -> rhs`, or `lhs <-> rhs`",
                        ssp.line, ssp.col
                    ));
                }
            };
            let lhs = match lhs_raw {
                Expr::Hole(_) => None,
                other => Some(other),
            };
            self.expect(&TokenKind::ColonEq)?;
            let proof = self.parse_proof()?;
            steps.push(CalcStep { lhs, rel, rhs, proof, span: ssp });
            if self.peek_kind() == &TokenKind::Semi {
                self.bump();
            } else if self.peek_kind() != &TokenKind::RBrace {
                return Err(format!(
                    "{}:{}: expected ';' or '}}' after calc step",
                    self.span().line, self.span().col
                ));
            }
        }
        self.expect(&TokenKind::RBrace)?;
        if steps.is_empty() {
            return Err(format!("{}:{}: 'calc' block cannot be empty", sp.line, sp.col));
        }
        Ok(steps)
    }
}

pub fn parse_source(src: &str) -> Result<Program, String> {
    let tokens = crate::lexer::lex(src)?;
    let mut parser = Parser::new(tokens);
    parser.parse_program()
}
