/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.StageFormula.Sound

/-!
# The formula of `z = Def(A)` relative to a domain

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; the classical `L.rel_iff_chain` is recovered at `Univ.classic em o`.

`defEqF` is a formula over `[z, A, K, ω, 0, 1, 2, 3, 4]` with two unbounded existential quantifiers
(the valuation set `X` and the satisfaction relation `T`) and one unbounded universal quantifier (the
exactness of `X`); everything else is `Δ₀`. `sat_defEqF`: **in a transitive domain `D`
containing the parameters, `defEqF` means `N.DefEqSem D`** (and so, in a limit stage above `ω`,
`z = Def(A)`, `defEqSem_sound`). `sat_stageEqF`: the same for `stageEqF` and `N.StageEqSem`.

The proofs go along the formula, by one lemma for each connective and quantifier in a transitive domain
(`satD_…`); a `Δ₀` part is read in the whole universe (`satD_of`).

Counterpart: Devlin, *Constructibility*, II.2 (the formula `y = Def(x)` is `Σ₁`, with `Δ₀` matrix);
Paulson, Isabelle/ZF `DPow_absolute.thy`.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- `fFun` over `[s, n, A]` read at `[1, 0, 5]`. -/
def ren105 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 5
  | j => j

/-- `correctF` over `[t, C, V, M, ω, 0 … 4]` read at `[0, 4, 1, 3, 5, 6, 7, 8, 9, 10]`. -/
def renCorr : Nat → Nat
  | 0 => 0
  | 1 => 4
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | j => j + 1

/-- `defF` over `[y, M, T, V, K, ω, 0]` read at `[0, 4, 1, 2, 5, 6, 7]`. -/
def renDef : Nat → Nat
  | 0 => 0
  | 1 => 4
  | 2 => 1
  | 3 => 2
  | 4 => 5
  | j => j + 1

/-- `consF` over `[s', x, s, ω, M, 0]` read at `[0, 1, 3, 10, 8, 11]`. -/
def renCons5 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 10
  | 4 => 8
  | 5 => 11
  | j => j

/-- Over `[z, M, K, ω, 0 … 4]`: some `V` and `T` witness `z = Def(M)`. -/
def defEqF : Form :=
  .ex (.ex (.and
    (Form.ball 1 (Form.bex 6 (Form.rename ren105 Form.fFun))) (.and
    (Form.all (.imp (Form.bex 6 (Form.rename ren105 Form.fFun)) (.mem 0 2))) (.and
    (Form.rename renCorr correctF) (.and
    (Form.ball 2 (Form.rename renDef L.defF))
    (Form.ball 4 (Form.ball 2 (Form.bex 4 (.and (Form.ball 0 (.mem 0 7))
      (Form.ball 6 (.iff (.mem 0 1) (Form.bex 5 (.and (Form.rename renCons5 L.consF)
        (L.fRel 5 4 0))))))))))))))

theorem fFun_vlt : Form.vlt 3 Form.fFun = true := by decide
theorem correctF_vlt : Form.vlt 10 correctF = true := by decide
theorem defF_vlt : Form.vlt 7 L.defF = true := by decide

/-! ## The formula of `y = L_b` -/

/-- `defEqF` over `[z, M, K, ω, 0 … 4]` read at `[4, 0, 12, 13, 14, …, 18]`. -/
def renDE : Nat → Nat
  | 0 => 4
  | 1 => 0
  | j + 2 => j + 12

theorem defEqF_vlt : Form.vlt 9 defEqF = true := by decide

/-- Context `[z, u, p, γ, f, b', y, b, K, ω, 0 … 4]`: if `γ = ∅` then `z = ∅`. -/
def zeroF : Form := .imp (Form.ball 3 (.neg (.eq 0 0))) (Form.ball 0 (.neg (.eq 0 0)))

/-- Same context: if `γ = γ' ∪ {γ'}` with `γ' ∈ b'`, then `z = Def(f(γ'))`. -/
def succF : Form :=
  Form.ball 5 (.imp (Form.fSuccF 0 4) (Form.ball 5 (Form.ball 0 (Form.ball 0
    (.imp (Form.fPair 2 3 0) (Form.rename renDE defEqF))))))

/-- Same context: `γ` is a nonzero limit. -/
def limHF : Form := .and (Form.bex 3 (.eq 0 0)) (Form.ball 3 (Form.bex 4 (Form.fSuccF 1 0)))

/-- Same context: every `x ∈ z` lies in some `f(γ')`, `γ' ∈ γ`. -/
def unionSubF : Form :=
  Form.ball 0 (Form.bex 4 (Form.bex 6 (Form.bex 0 (Form.bex 0
    (.and (Form.fPair 2 3 0) (.mem 4 0))))))

/-- Same context: every `f(γ')`, `γ' ∈ γ`, is contained in `z`. -/
def subUnionF : Form :=
  Form.ball 3 (Form.ball 5 (Form.ball 0 (Form.ball 0
    (.imp (Form.fPair 2 3 0) (Form.ball 0 (.mem 0 5))))))

/-- The conditions at `(γ, z)`. -/
def condF : Form := .and zeroF (.and succF (.imp limHF (.and unionSubF subUnionF)))

/-- Context `[f, b', y, b, K, ω, 0 … 4]`: every `(γ, z) ∈ f` with `γ ∈ b'` satisfies the
conditions. -/
def stepF : Form :=
  Form.ball 1 (Form.ball 1 (Form.ball 0 (Form.ball 0 (.imp (Form.fPair 2 3 0) condF))))

/-- Same context: `f` is total on `b'`. -/
def totF : Form := Form.ball 1 (Form.bex 1 (Form.bex 0 (Form.bex 0 (Form.fPair 2 3 0))))

/-- `fOrd` read at the variable `1`. -/
def ren1 (j : Nat) : Nat := j + 1

theorem fOrd_vlt : Form.vlt 1 fOrd = true := by decide

/-- **The formula of `y = L_b`** over `[y, b, K, ω, 0 … 4]`. -/
def stageEqF : Form :=
  .and (Form.rename ren1 fOrd)
    (.ex (.ex (.and (Form.fSuccF 3 1) (.and totF (.and stepF (L.fRel 0 3 2))))))

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form fOrd correctF delta0_correctF consF_vlt ren105 renCorr renDef renCons5 defEqF fFun_vlt
  correctF_vlt defF_vlt renDE defEqF_vlt zeroF succF limHF unionSubF subUnionF condF stepF totF ren1 fOrd_vlt stageEqF)
open Hierarchy.L (fRel consF defF delta0_fRel delta0_consF delta0_defF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-! ## The meaning of a formula in a transitive domain -/

section Domain

variable {M} {D : S → Prop} {φ ψ : Form} {v : List S} {P Q : Prop}

/-- A `Δ₀` formula has the same meaning in a transitive domain as in the universe, at values in the domain. -/
theorem satD_of (htr : ∀ y z, D y → M.mem z y → D z) (hv : ∀ y ∈ v, D y) (hφ : Form.Delta0 φ)
    (h : M.SatU φ v ↔ P) : SatR D M.mem Eq φ v ↔ P := (SatR_delta0_absolute D M.mem htr hφ v hv).trans h

theorem satD_J (h : SatR D M.mem Eq φ v ↔ P) : SatR D M.mem Eq φ v ↔ J P :=
  ⟨fun k => ret (h.1 k), fun k => elim k h.2⟩

theorem satD_and (h₁ : SatR D M.mem Eq φ v ↔ J P) (h₂ : SatR D M.mem Eq ψ v ↔ J Q) :
    SatR D M.mem Eq (.and φ ψ) v ↔ J (P ∧ Q) :=
  ⟨fun ⟨a, b⟩ => bind (h₁.1 a) fun p => map (fun q => ⟨p, q⟩) (h₂.1 b),
    fun k => ⟨h₁.2 (map And.left k), h₂.2 (map And.right k)⟩⟩

theorem satD_imp (h₁ : SatR D M.mem Eq φ v ↔ P) (h₂ : SatR D M.mem Eq ψ v ↔ Q) :
    SatR D M.mem Eq (.imp φ ψ) v ↔ (P → Q) := (SatR_imp φ ψ v).trans (imp_congr h₁ h₂)

theorem satD_iff (h₁ : SatR D M.mem Eq φ v ↔ P) (h₂ : SatR D M.mem Eq ψ v ↔ Q) :
    SatR D M.mem Eq (.iff φ ψ) v ↔ (P ↔ Q) := (SatR_iff φ ψ v).trans (iff_congr h₁ h₂)

theorem satD_or (h₁ : SatR D M.mem Eq φ v ↔ J P) (h₂ : SatR D M.mem Eq ψ v ↔ J Q) :
    SatR D M.mem Eq (.or φ ψ) v ↔ J (P ∨ Q) :=
  (SatR_or φ ψ v).trans ⟨fun k => bind k fun k => k.elim (fun a => map Or.inl (h₁.1 a)) fun b => map Or.inr (h₂.1 b),
    map (Or.imp (fun p => h₁.2 (ret p)) fun q => h₂.2 (ret q))⟩

theorem satD_neg (h : SatR D M.mem Eq φ v ↔ P) : SatR D M.mem Eq (.neg φ) v ↔ (P → J False) :=
  imp_congr h Iff.rfl

theorem satD_mem {i j : Nat} {a b : S} (h₁ : v[i]? = some a) (h₂ : v[j]? = some b) :
    SatR D M.mem Eq (.mem i j) v ↔ M.mem a b := SatR_mem_at h₁ h₂

theorem satD_rename_lt {f : Nat → Nat} (n : Nat) (v : List S) {v' : List S} (hb : Form.vlt n φ = true)
    (hf : ∀ i, i < n → v'[f i]? = v[i]?) (h : SatR D M.mem Eq φ v ↔ P) :
    SatR D M.mem Eq (Form.rename f φ) v' ↔ P := (Rel.SatR_rename_lt φ n f v v' hb hf).trans h

omit [Truth] in
theorem forall_cons {x : S} (hx : D x) (hv : ∀ y ∈ v, D y) : ∀ y ∈ x :: v, D y := by
  intro y hy
  cases hy with
  | head => exact hx
  | tail _ hy => exact hv y hy

theorem satD_ex {P : S → Prop} (hv : ∀ y ∈ v, D y)
    (h : ∀ x, (∀ y ∈ x :: v, D y) → (SatR D M.mem Eq φ (x :: v) ↔ J (P x))) :
    SatR D M.mem Eq (.ex φ) v ↔ J (∃ x, D x ∧ P x) :=
  ⟨fun k => bind k fun ⟨x, hx, hs⟩ => map (fun p => ⟨x, hx, p⟩) ((h x (forall_cons hx hv)).1 hs),
    map fun ⟨x, hx, p⟩ => ⟨x, hx, (h x (forall_cons hx hv)).2 (ret p)⟩⟩

theorem satD_all {P : S → Prop} (hv : ∀ y ∈ v, D y)
    (h : ∀ x, (∀ y ∈ x :: v, D y) → (SatR D M.mem Eq φ (x :: v) ↔ P x)) :
    SatR D M.mem Eq (.all φ) v ↔ ∀ x, D x → P x :=
  (SatR_all φ v).trans (forall_congr' fun x => forall_congr' fun hx => h x (forall_cons hx hv))

theorem satD_ball (htr : ∀ y z, D y → M.mem z y → D z) {j : Nat} {y : S} {P : S → Prop}
    (hv : ∀ y ∈ v, D y) (hj : v[j]? = some y)
    (h : ∀ x, (∀ y ∈ x :: v, D y) → (SatR D M.mem Eq φ (x :: v) ↔ P x)) :
    SatR D M.mem Eq (Form.ball j φ) v ↔ ∀ x, M.mem x y → P x :=
  have hy : D y := hv y (List.mem_of_getElem? hj)
  (SatR_ball hj).trans (forall_congr' fun x =>
    ⟨fun k hx => (h x (forall_cons (htr y x hy hx) hv)).1 (k (htr y x hy hx) hx),
      fun k hD hx => (h x (forall_cons hD hv)).2 (k hx)⟩)

theorem satD_bex (htr : ∀ y z, D y → M.mem z y → D z) {j : Nat} {y : S} {P : S → Prop}
    (hv : ∀ y ∈ v, D y) (hj : v[j]? = some y)
    (h : ∀ x, (∀ y ∈ x :: v, D y) → (SatR D M.mem Eq φ (x :: v) ↔ J (P x))) :
    SatR D M.mem Eq (Form.bex j φ) v ↔ J (∃ x, M.mem x y ∧ P x) :=
  have hy : D y := hv y (List.mem_of_getElem? hj)
  (SatR_bex hj).trans ⟨fun k => bind k fun ⟨x, hD, hx, hs⟩ =>
      map (fun p => ⟨x, hx, p⟩) ((h x (forall_cons hD hv)).1 hs),
    map fun ⟨x, hx, p⟩ => ⟨x, htr y x hy hx, hx, (h x (forall_cons (htr y x hy hx) hv)).2 (ret p)⟩⟩

/-- A stage is a transitive domain. -/
theorem stage_trans (δ : V) : ∀ y z, M.stageLt δ y → M.mem z y → M.stageLt δ z :=
  fun _ _ h1 h2 => M.trans_stage h1 h2

end Domain

/-- Bounded quantification over a domain member drops the domain condition. -/
theorem dball_iff {D : S → Prop} (htr : ∀ y z, D y → M.mem z y → D z) {y : S} (hy : D y)
    (P : S → Prop) : (∀ x, D x → M.mem x y → P x) ↔ ∀ x, M.mem x y → P x :=
  ⟨fun h x hx => h x (htr y x hy hx) hx, fun h x _ hx => h x hx⟩

/-- `b` is an ordinal, read at the variable `1` in a stage. -/
theorem sat_ord1 {δ : V} {y b : S} {l : List S} (hb : M.stageLt δ b) :
    M.Sat δ (Form.rename ren1 fOrd) (y :: b :: l) ↔ M.IsOrd b :=
  satD_rename_lt 1 [b] fOrd_vlt (fun i hi => by
    match i, hi with
    | 0, _ => rfl) (M.sat_fOrd_iff δ hb)

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

theorem rel_iff_chain {f γ z : S} :
    M.Rel f γ z ↔ J (∃ p, M.mem p f ∧ ∃ u, M.mem u p ∧ M.mem z u ∧ M.IsPair p γ z) := by
  refine ⟨fun h => bind h fun ⟨p, hp, hpz⟩ => ?_, map fun ⟨p, hp, _, _, _, hpz⟩ => ⟨p, hp, hpz⟩⟩
  exact map (fun ⟨u, hu, hzu⟩ => ⟨p, hp, u, hu, hzu, hpz⟩) (double_mem_pair noLast hpz)

section Values

variable {D : S → Prop} (htr : ∀ y z, D y → M.mem z y → D z) {φ : Form} {v : List S} {f γ : S} {j : Nat}

include htr

/-- **Quantification over the values of `f` at `γ`**: `∀ p ∈ f, ∀ u ∈ p, ∀ z ∈ u, p = (γ, z) → φ`, for `φ` with a
closed meaning `P`. -/
theorem satD_rball {P : S → Prop} [∀ z, Closed (P z)] (hv : ∀ y ∈ γ :: v, D y) (hj : (γ :: v)[j]? = some f)
    (h : ∀ z u p, (∀ y ∈ z :: u :: p :: γ :: v, D y) → (SatR D M.mem Eq φ (z :: u :: p :: γ :: v) ↔ P z)) :
    SatR D M.mem Eq (Form.ball j (Form.ball 0 (Form.ball 0 (.imp (Form.fPair 2 3 0) φ)))) (γ :: v) ↔
      ∀ z, M.Rel f γ z → P z :=
  (satD_ball htr hv hj fun p hp => satD_ball htr hp rfl fun u hu => satD_ball htr hu rfl fun z hz =>
    satD_imp (satD_of htr hz (Form.delta0_fPair 2 3 0) (M.sat_fPair noLast rfl rfl rfl)) (h z u p hz)).trans
  ⟨fun k z hz => elim ((M.rel_iff_chain noLast).1 hz) fun ⟨p, hp, u, hu, hzu, hpz⟩ => k p hp u hu z hzu hpz,
    fun k p hp _ _ z _ hpz => k z (ret ⟨p, hp, hpz⟩)⟩

/-- `∃ p ∈ f, ∃ u ∈ p, ∃ z ∈ u, p = (γ, z) ∧ φ`. -/
theorem satD_rbex {P : S → Prop} (hv : ∀ y ∈ γ :: v, D y) (hj : (γ :: v)[j]? = some f)
    (h : ∀ z u p, (∀ y ∈ z :: u :: p :: γ :: v, D y) → (SatR D M.mem Eq φ (z :: u :: p :: γ :: v) ↔ J (P z))) :
    SatR D M.mem Eq (Form.bex j (Form.bex 0 (Form.bex 0 (.and (Form.fPair 2 3 0) φ)))) (γ :: v) ↔
      J (∃ z, M.Rel f γ z ∧ P z) :=
  (satD_bex htr hv hj fun p hp => satD_bex htr hp rfl fun u hu => satD_bex htr hu rfl fun z hz =>
    satD_and (satD_J (satD_of htr hz (Form.delta0_fPair 2 3 0) (M.sat_fPair noLast rfl rfl rfl))) (h z u p hz)).trans
  ⟨map fun ⟨p, hp, _, _, z, _, hpz, hP⟩ => ⟨z, ret ⟨p, hp, hpz⟩, hP⟩,
    fun k => bind k fun ⟨z, hz, hP⟩ => map (fun ⟨p, hp, u, hu, hzu, hpz⟩ => ⟨p, hp, u, hu, z, hzu, hpz, hP⟩)
      ((M.rel_iff_chain noLast).1 hz)⟩

/-- `∃ p ∈ f, ∃ u ∈ p, ∃ z ∈ u, p = (γ, z)`. -/
theorem satD_dom (hv : ∀ y ∈ γ :: v, D y) (hj : (γ :: v)[j]? = some f) :
    SatR D M.mem Eq (Form.bex j (Form.bex 0 (Form.bex 0 (Form.fPair 2 3 0)))) (γ :: v) ↔
      J (∃ z, M.Rel f γ z) :=
  (satD_bex htr hv hj fun p hp => satD_bex htr hp rfl fun u hu => satD_bex htr hu rfl fun z hz =>
    satD_J (satD_of htr hz (Form.delta0_fPair 2 3 0) (M.sat_fPair noLast rfl rfl rfl))).trans
  ⟨map fun ⟨p, hp, _, _, z, _, hpz⟩ => ⟨z, ret ⟨p, hp, hpz⟩⟩,
    fun k => bind k fun ⟨z, hz⟩ => map (fun ⟨p, hp, u, hu, hzu, hpz⟩ => ⟨p, hp, u, hu, z, hzu, hpz⟩)
      ((M.rel_iff_chain noLast).1 hz)⟩

end Values

/-! ## The clauses of the recursion -/

section Clauses

variable {D : S → Prop} (htr : ∀ y z, D y → M.mem z y → D z) {z u p γ f b' : S} {l : List S}
  (hv : ∀ x ∈ z :: u :: p :: γ :: f :: b' :: l, D x)

include htr hv

omit noLast in
theorem sat_zeroF : SatR D M.mem Eq zeroF (z :: u :: p :: γ :: f :: b' :: l) ↔
    ((∀ x, M.mem x γ → J False) → ∀ x, M.mem x z → J False) := by
  have := M.eqS_closed
  have h : ∀ (x : S) (l : List S), SatR D M.mem Eq (.neg (.eq 0 0)) (x :: l) ↔ J False := fun x l =>
    ⟨fun h => h ((SatR_eq_at (a := x) (b := x) rfl rfl).2 rfl), fun h _ => h⟩
  exact satD_imp (satD_ball htr hv rfl fun x _ => h x _) (satD_ball htr hv rfl fun x _ => h x _)

omit noLast in
theorem sat_limHF : SatR D M.mem Eq limHF (z :: u :: p :: γ :: f :: b' :: l) ↔ M.IsLimSet γ := by
  have := M.eqS_closed
  refine and_congr ((satD_bex htr hv rfl fun x _ => satD_J (P := x = x) (SatR_eq_at rfl rfl)).trans
    ⟨map fun ⟨x, hx, _⟩ => ⟨x, hx⟩, map fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩⟩) ?_
  exact satD_ball htr hv rfl fun γ' h' => satD_bex htr h' rfl fun γ'' h'' =>
    satD_J (satD_of htr h'' (Form.delta0_fSuccF 1 0) (M.sat_fSuccF rfl rfl))

/-- The two halves of the limit clause. -/
theorem sat_limCF : SatR D M.mem Eq (.and unionSubF subUnionF) (z :: u :: p :: γ :: f :: b' :: l) ↔
    M.IsUnionOf f γ z := by
  have e₁ : SatR D M.mem Eq unionSubF (z :: u :: p :: γ :: f :: b' :: l) ↔
      ∀ x, M.mem x z → J (∃ γ', M.mem γ' γ ∧ ∃ z', M.Rel f γ' z' ∧ M.mem x z') :=
    satD_ball htr hv rfl fun x hx => satD_bex htr hx rfl fun γ' h' =>
      M.satD_rbex noLast htr h' rfl fun z' _ _ _ => satD_J (satD_mem rfl rfl)
  have e₂ : SatR D M.mem Eq subUnionF (z :: u :: p :: γ :: f :: b' :: l) ↔
      ∀ γ', M.mem γ' γ → ∀ z', M.Rel f γ' z' → ∀ x, M.mem x z' → M.mem x z :=
    satD_ball htr hv rfl fun γ' h' => M.satD_rball noLast htr h' rfl fun z' _ _ h'' =>
      satD_ball htr h'' rfl fun x _ => satD_mem rfl rfl
  refine (and_congr e₁ e₂).trans ⟨fun ⟨h1, h2⟩ x => ⟨fun hx => ?_, fun h => ?_⟩, fun h => ⟨fun x hx => ?_, ?_⟩⟩
  · exact map (fun ⟨γ', hγ', z', hr, hx'⟩ => ⟨γ', z', hγ', hr, hx'⟩) (h1 x hx)
  · jobtain ⟨γ', z', hγ', hr, hx'⟩ := h
    exact h2 γ' hγ' z' hr x hx'
  · exact map (fun ⟨γ', z', hγ', hr, hx'⟩ => ⟨γ', hγ', z', hr, hx'⟩) ((h x).1 hx)
  · exact fun γ' hγ' z' hr x hx' => (h x).2 (ret ⟨γ', z', hγ', hr, hx'⟩)

end Clauses

namespace NatStages

variable {M} (N : M.NatStages)

/-- The parameters `K, ω, 0 … 4` of `stageEqF`. -/
abbrev stageEqPar (K : S) : List S := [K, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]

variable (noLast : ∀ v, J (∃ w, M.o.lt v w)) {D : S → Prop} (htr : ∀ y z, D y → M.mem z y → D z)

include noLast htr

/-- **The meaning of `defEqF`** in a transitive domain containing the parameters. -/
theorem sat_defEqF {z A K : S} (hv : ∀ x ∈ z :: A :: N.stageEqPar K, D x) :
    SatR D M.mem Eq defEqF (z :: A :: N.stageEqPar K) ↔ N.DefEqSem D K z A := by
  have fn : ∀ (s T X : S),
      M.SatU (Form.bex 6 (Form.rename ren105 Form.fFun)) (s :: T :: X :: z :: A :: N.stageEqPar K) ↔
        J (∃ n, M.mem n N.omega ∧ M.IsFun s n A) := fun s T X =>
    satJ_bex rfl fun n => satJ_of (satU_rename_lt 3 [s, n, A] fFun_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl) (M.sat_fFun noLast s n A))
  have dfn : Form.Delta0 (Form.bex 6 (Form.rename ren105 Form.fFun)) :=
    Form.delta0_bex (Form.delta0_rename Form.delta0_fFun _)
  refine satD_ex hv fun X hX => satD_ex hX fun T hT => satD_J ?_
  refine and_congr (satD_ball htr hT rfl fun s hs => satD_of htr hs dfn (fn s T X)) ?_
  refine and_congr (satD_all hT fun s hs => satD_imp (satD_of htr hs dfn (fn s T X)) (satD_mem rfl rfl)) ?_
  refine and_congr (satD_of htr hT (Form.delta0_rename delta0_correctF _) (satU_rename_lt 10
    [T, K, X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] correctF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
      | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl) (M.sat_correctF noLast ..))) ?_
  refine and_congr (satD_ball htr hT rfl fun y' hy' => satD_of htr hy' (Form.delta0_rename delta0_defF _)
    (satU_rename_lt 7 [y', A, T, X, K, N.omega, N.numeral 0] defF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
      | 5, _ => rfl | 6, _ => rfl) (M.sat_defF noLast ..))) ?_
  refine satD_ball htr hT rfl fun c hc => satD_ball htr hc rfl fun a ha => satD_bex htr ha rfl fun y' hy' =>
    satD_J (and_congr (satD_ball htr hy' rfl fun x _ => satD_mem rfl rfl) ?_)
  refine satD_ball htr hy' rfl fun x hx => satD_iff (satD_mem rfl rfl) (satD_bex htr hx rfl fun s' hs' => ?_)
  refine satD_J (and_congr (satD_of htr hs' (Form.delta0_rename delta0_consF _)
    (satU_rename_lt 6 [s', x, a, N.omega, A, N.numeral 0] consF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)
      (M.sat_consF noLast ..)))
    (satD_of htr hs' (delta0_fRel _ _ _) (M.sat_fRel noLast rfl rfl rfl)))

section Succ

variable {z u p γ f b' y b K : S} {l : List S}
  (hv : ∀ x ∈ z :: u :: p :: γ :: f :: b' :: y :: b :: (N.stageEqPar K ++ l), D x)

include hv

theorem sat_succF :
    SatR D M.mem Eq succF (z :: u :: p :: γ :: f :: b' :: y :: b :: (N.stageEqPar K ++ l)) ↔
      N.SuccClause D K f b' γ z := by
  have e : SatR D M.mem Eq succF (z :: u :: p :: γ :: f :: b' :: y :: b :: (N.stageEqPar K ++ l)) ↔
      ∀ γ', M.mem γ' b' → M.IsSuccSet γ' γ → ∀ z', M.Rel f γ' z' → N.DefEqSem D K z z' :=
    satD_ball htr hv rfl fun γ' h' => satD_imp (satD_of htr h' (Form.delta0_fSuccF 0 4) (M.sat_fSuccF rfl rfl))
      (M.satD_rball noLast htr h' rfl fun z' u' p' hz' => satD_rename_lt 9 (z :: z' :: N.stageEqPar K) defEqF_vlt
        (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
          | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl)
        (N.sat_defEqF noLast htr fun x hx => hz' x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)))
  exact e.trans ⟨fun h γ' z' h1 h2 h3 => h γ' h1 h2 z' h3, fun h γ' h1 h2 z' h3 => h γ' z' h1 h2 h3⟩

theorem sat_condF :
    SatR D M.mem Eq condF (z :: u :: p :: γ :: f :: b' :: y :: b :: (N.stageEqPar K ++ l)) ↔
    ((∀ x, M.mem x γ → J False) → ∀ x, M.mem x z → J False) ∧
      N.SuccClause D K f b' γ z ∧ (M.IsLimSet γ → M.IsUnionOf f γ z) :=
  and_congr (M.sat_zeroF htr hv) (and_congr (N.sat_succF noLast htr hv)
    (satD_imp (M.sat_limHF htr hv) (M.sat_limCF noLast htr hv)))

end Succ

/-- **The formula of `y = L_b` means `StageEqSem`** in a transitive domain `D` that contains the values and in which
`fOrd` defines the ordinals at `b`. -/
theorem sat_stageEqF_dom {y b K : S} (hv : ∀ x ∈ y :: b :: N.stageEqPar K, D x)
    (hord : SatR D M.mem Eq (Form.rename ren1 fOrd) (y :: b :: N.stageEqPar K) ↔ M.IsOrd b) :
    SatR D M.mem Eq stageEqF (y :: b :: N.stageEqPar K) ↔ N.StageEqSem D K y b := by
  refine and_congr hord (satD_ex hv fun b' hb' => satD_ex hb' fun f hf => satD_J ?_)
  refine and_congr (satD_of htr hf (Form.delta0_fSuccF 3 1) (M.sat_fSuccF rfl rfl)) ?_
  refine and_congr (satD_ball htr hf rfl fun γ hγ => M.satD_dom noLast htr hγ rfl) ?_
  refine and_congr ?_ (satD_of htr hf (delta0_fRel 0 3 2) (M.sat_fRel noLast rfl rfl rfl))
  have e : SatR D M.mem Eq stepF (f :: b' :: y :: b :: N.stageEqPar K) ↔ ∀ γ, M.mem γ b' → ∀ z, M.Rel f γ z →
      ((∀ x, M.mem x γ → J False) → ∀ x, M.mem x z → J False) ∧
        N.SuccClause D K f b' γ z ∧ (M.IsLimSet γ → M.IsUnionOf f γ z) :=
    satD_ball htr hf rfl fun γ hγ => M.satD_rball noLast htr hγ rfl fun z u p hz =>
      N.sat_condF noLast htr (l := []) hz
  exact e.trans ⟨fun h γ z h1 h2 => h γ h1 z h2, fun h γ h1 z h2 => h γ z h1 h2⟩

omit htr in
/-- **The formula of `y = L_b` means `StageEqSem` in a stage `L_δ`**, `δ` above the stage of `ω`: for `y`, `b` and `K`
in `L_δ`, `stageEqF` holds in `L_δ` at `[y, b, K, ω, 0 … 4]` iff `N.StageEqSem` holds with quantifiers over `L_δ`. -/
theorem sat_stageEqF {δ : V} (hom : M.o.lt N.om δ) {y b K : S} (hy : M.stageLt δ y)
    (hb : M.stageLt δ b) (hK : M.stageLt δ K) :
    M.Sat δ stageEqF (y :: b :: N.stageEqPar K) ↔ N.StageEqSem (M.stageLt δ) K y b :=
  N.sat_stageEqF_dom noLast (stage_trans δ) (forall_cons hy (forall_cons hb (forall_cons hK (N.params_stage hom))))
    (M.sat_ord1 hb)

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy.L

variable {W : Type u} {o : WO W}

/-- Bounded quantification over a domain member drops the domain condition. -/
theorem dball_iff {D : L o → Prop} (htr : ∀ y z, D y → mem o z y → D z) {y : L o} (hy : D y)
    (P : L o → Prop) : (∀ x, D x → mem o x y → P x) ↔ ∀ x, mem o x y → P x :=
  ⟨fun h x hx => h x (htr y x hy hx) hx, fun h x _ hx => h x hx⟩

theorem rel_iff_chain {f γ z : L o} (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) :
    Rel o f γ z ↔ ∃ p, mem o p f ∧ ∃ u, mem o u p ∧ mem o z u ∧ IsPair o p γ z := by
  recover em => (Univ.classic em o).rel_iff_chain noLast (f := f) (γ := γ) (z := z)

end Constructible.Hierarchy.L
