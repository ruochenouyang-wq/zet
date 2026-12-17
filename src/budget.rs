//! Exact 27-axiom strength budget bitmask lattice for Zet.
//!
//! Monotonic chain:
//!   FOL (14) ⊂ BST (20) ⊂ Z (21) ⊂ Z_Reg (22) ⊂ ZF (23) ⊂ ZFC (24) ⊂ Inacc1 (25) ⊂ Inacc2 (26) ⊂ TG (27)

use std::fmt;

/// All 27 frozen primitive axioms in `spec/zet_zfc.mm0` (exact declaration order).
pub const ALL_AXIOMS: [&str; 27] = [
    // 14 FOL axioms (bits 0..14)
    "ax_1", "ax_2", "ax_3", "ax_mp",
    "ax_gen", "ax_4", "ax_5",
    "ax_6", "ax_7", "ax_8", "ax_9", "ax_10", "ax_11", "ax_12",
    // 13 Set-theoretic / large-cardinal axioms (bits 14..27)
    "ax_ext", "ax_emp", "ax_pair", "ax_un", "ax_pow", "ax_sep",
    "ax_inf", "ax_reg", "ax_rep", "ax_ac",
    "ax_inacc1", "ax_inacc2", "ax_tg",
];

pub const FOL_COUNT: usize = 14;

/// Exact bitmask over the 27 frozen axioms in `spec/zet_zfc.mm0`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct BudgetMask(pub u32);

impl BudgetMask {
    pub const EMPTY: BudgetMask = BudgetMask(0);
    pub const FOL: BudgetMask = BudgetMask((1u32 << FOL_COUNT) - 1);

    pub fn from_axiom_name(name: &str) -> Option<BudgetMask> {
        ALL_AXIOMS
            .iter()
            .position(|&a| a == name)
            .map(|idx| BudgetMask(1u32 << idx))
    }

    pub fn from_profile(name: &str) -> Option<BudgetMask> {
        let m = match name {
            "FOL" => Self::FOL.0,
            "BST" => Self::FOL.0 | Self::bits(&["ax_ext", "ax_emp", "ax_pair", "ax_un", "ax_pow", "ax_sep"]),
            "Z" => Self::from_profile("BST")?.0 | Self::bit("ax_inf"),
            "Z_Reg" => Self::from_profile("Z")?.0 | Self::bit("ax_reg"),
            "ZF" => Self::from_profile("Z_Reg")?.0 | Self::bit("ax_rep"),
            "ZFC" => Self::from_profile("ZF")?.0 | Self::bit("ax_ac"),
            "Inacc1" => Self::from_profile("ZFC")?.0 | Self::bit("ax_inacc1"),
            "Inacc2" => Self::from_profile("Inacc1")?.0 | Self::bit("ax_inacc2"),
            "TG" => Self::from_profile("Inacc2")?.0 | Self::bit("ax_tg"),
            _ => return None,
        };
        Some(BudgetMask(m))
    }

    fn bit(name: &str) -> u32 {
        Self::from_axiom_name(name).expect("valid static axiom").0
    }

    fn bits(names: &[&str]) -> u32 {
        names.iter().fold(0u32, |acc, n| acc | Self::bit(n))
    }

    #[inline]
    pub fn union(self, other: BudgetMask) -> BudgetMask {
        BudgetMask(self.0 | other.0)
    }

    #[inline]
    pub fn diff(self, other: BudgetMask) -> BudgetMask {
        BudgetMask(self.0 & !other.0)
    }

    #[inline]
    pub fn is_subset_of(self, allowed: BudgetMask) -> bool {
        (self.0 & !allowed.0) == 0
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub fn axiom_names(self) -> Vec<&'static str> {
        let mut out = Vec::new();
        for (i, &nm) in ALL_AXIOMS.iter().enumerate() {
            if (self.0 & (1u32 << i)) != 0 {
                out.push(nm);
            }
        }
        out
    }

    pub fn set_axiom_names(self) -> Vec<&'static str> {
        let mut out = Vec::new();
        for (i, &nm) in ALL_AXIOMS.iter().enumerate().skip(FOL_COUNT) {
            if (self.0 & (1u32 << i)) != 0 {
                out.push(nm);
            }
        }
        out
    }

    /// Return the lowest named tier profile containing `self`.
    pub fn minimal_tier_name(self) -> &'static str {
        for prof in ["FOL", "BST", "Z", "Z_Reg", "ZF", "ZFC", "Inacc1", "Inacc2", "TG"] {
            if self.is_subset_of(Self::from_profile(prof).unwrap()) {
                return prof;
            }
        }
        "TG"
    }

    /// Monotone deterministic strength ranking for weakest-footprint candidate selection:
    /// `(minimal_tier_index, popcount(mask), raw_bitmask)`.
    /// Satisfies `strength_rank(a) <= strength_rank(a | b)` for all `a, b`.
    pub fn strength_rank(self) -> (u8, u32, u32) {
        let tier = match self.minimal_tier_name() {
            "FOL" => 0,
            "BST" => 1,
            "Z" => 2,
            "Z_Reg" => 3,
            "ZF" => 4,
            "ZFC" => 5,
            "Inacc1" => 6,
            "Inacc2" => 7,
            _ => 8,
        };
        (tier, self.0.count_ones(), self.0)
    }

    /// Emit deterministic JSON budget entry compatible with `tools/audit_mmb_axioms.py`.
    ///
    /// Note: Oracle 2 unions plain JSON lists with `FOL_AXIOMS` for backward compatibility,
    /// so whenever any FOL axiom is excluded (`!FOL ⊆ self`), we emit the exact dictionary form
    /// `{"base": "FOL", "add": [...], "without": [...]}` so Oracle 2 enforces FOL exclusions too.
    pub fn to_manifest_json(self) -> String {
        for prof in ["FOL", "BST", "Z", "Z_Reg", "ZF", "ZFC", "Inacc1", "Inacc2", "TG"] {
            if self == Self::from_profile(prof).unwrap() {
                return format!("\"{}\"", prof);
            }
        }
        let fmt_list = |mut names: Vec<&'static str>| -> String {
            names.sort_unstable();
            let quoted: Vec<String> = names.into_iter().map(|s| format!("\"{}\"", s)).collect();
            format!("[{}]", quoted.join(", "))
        };
        if Self::FOL.is_subset_of(self) {
            fmt_list(self.axiom_names())
        } else {
            let add = self.set_axiom_names();
            let without = Self::FOL.diff(self).axiom_names();
            format!(
                "{{\"base\": \"FOL\", \"add\": {}, \"without\": {}}}",
                fmt_list(add),
                fmt_list(without)
            )
        }
    }
}

impl fmt::Debug for BudgetMask {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "BudgetMask({:?})", self.axiom_names())
    }
}

impl fmt::Display for BudgetMask {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let set_axs = self.set_axiom_names();
        let missing_fol = Self::FOL.diff(*self).axiom_names();
        if missing_fol.is_empty() {
            if set_axs.is_empty() {
                write!(f, "FOL")
            } else {
                write!(f, "{} [{}]", self.minimal_tier_name(), set_axs.join(", "))
            }
        } else if set_axs.is_empty() {
            write!(f, "FOL without [{}]", missing_fol.join(", "))
        } else {
            write!(
                f,
                "{} [{}] without [{}]",
                self.minimal_tier_name(),
                set_axs.join(", "),
                missing_fol.join(", ")
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn monotonic_lattice() {
        let chain = ["FOL", "BST", "Z", "Z_Reg", "ZF", "ZFC", "Inacc1", "Inacc2", "TG"];
        for pair in chain.windows(2) {
            let a = BudgetMask::from_profile(pair[0]).unwrap();
            let b = BudgetMask::from_profile(pair[1]).unwrap();
            assert!(a.is_subset_of(b) && a != b, "{} not strict subset of {}", pair[0], pair[1]);
        }
        assert_eq!(BudgetMask::from_profile("TG").unwrap().axiom_names().len(), 27);
    }
}
