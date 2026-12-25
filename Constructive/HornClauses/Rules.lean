/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Lookup

/-!
# Binary trees, patterns, rules, derivations

The syntax of the tables, without a model.

* `T`: binary trees. Every finite object of the syntax is coded by a tree.
* `Pat`: a tree with variables; `Pat.inst ts p`: the tree that `p` is at the values `ts` of the variables.
* `Rule`: finitely many premises and a conclusion, over `nv` variables.
* `Der rs t`: the tree `t` is derivable by the rules `rs` (a Horn program whose terms are trees).

`Constructive.HornClauses.DerivableSet` shows that the codes of the derivable trees of a finite list of rules form a
set of `U1`. The relations of the syntax are then given by one list of rules (`Constructive.HornClauses.Program`).
-/

namespace Constructive

open Constructible

/-- **Binary trees.** -/
inductive T : Type
  | leaf : T
  | node (a b : T) : T
  deriving DecidableEq

/-- **Patterns**: trees with variables. -/
inductive Pat : Type
  | var (i : Nat) : Pat
  | leaf : Pat
  | node (a b : Pat) : Pat

/-- The instance of a pattern at the values `ts` of the variables. -/
def Pat.inst (ts : List T) : Pat → T
  | .var i => ts[i]?.getD .leaf
  | .leaf => .leaf
  | .node a b => .node (a.inst ts) (b.inst ts)

/-- The variables of the pattern are below `n`. -/
def Pat.Lt (n : Nat) : Pat → Prop
  | .var i => i < n
  | .leaf => True
  | .node a b => a.Lt n ∧ b.Lt n

instance Pat.decLt (n : Nat) : ∀ p : Pat, Decidable (p.Lt n)
  | .var i => inferInstanceAs (Decidable (i < n))
  | .leaf => inferInstanceAs (Decidable True)
  | .node a b => @instDecidableAnd _ _ (Pat.decLt n a) (Pat.decLt n b)

/-- **A rule**: premises and a conclusion over `nv` variables. -/
structure Rule : Type where
  nv : Nat
  prem : List Pat
  concl : Pat

/-- The variables of the rule are below `nv`. -/
def Rule.Ok (r : Rule) : Prop := r.concl.Lt r.nv ∧ ∀ p ∈ r.prem, p.Lt r.nv

instance (r : Rule) : Decidable r.Ok := inferInstanceAs (Decidable (_ ∧ _))

/-- **Derivability by a list of rules.** -/
inductive Der (rs : List Rule) : T → Prop
  | mk (r : Rule) (ts : List T) : r ∈ rs → ts.length = r.nv → (∀ p ∈ r.prem, Der rs (p.inst ts)) →
      Der rs (r.concl.inst ts)

/-- Derivability is monotone in the rules. -/
theorem Der.mono {rs rs' : List Rule} (h : ∀ r ∈ rs, r ∈ rs') {t : T} (d : Der rs t) : Der rs' t := by
  induction d with
  | mk r ts hr hl _ ih => exact Der.mk r ts (h r hr) hl ih

/-! ## Numerals as trees -/

/-- The numeral `n`. -/
def T.num : Nat → T
  | 0 => .leaf
  | n + 1 => .node .leaf (T.num n)

theorem T.num_inj : ∀ {n m : Nat}, T.num n = T.num m → n = m
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | n + 1, m + 1, h => congrArg (· + 1) (T.num_inj (n := n) (m := m) (T.node.inj h).2)

/-- The numeral `n` as a pattern. -/
def Pat.num : Nat → Pat
  | 0 => .leaf
  | n + 1 => .node .leaf (Pat.num n)

theorem Pat.inst_num (ts : List T) : ∀ n, (Pat.num n).inst ts = T.num n
  | 0 => rfl
  | n + 1 => congrArg (T.node .leaf) (Pat.inst_num ts n)

end Constructive
