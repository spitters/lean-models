/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueTower
import SheafModel.GlueSoundness
import SheafModel.FullWithinLemmas

/-!
# Excluded middle in the models of the towers of the sheaf model

For a tower `tw : SheafTower K Goal hG m` of universes in the sheaf model over a preorder `K` with a topology, the
model `tw.model` has `m + 1` universes and its codes are codes of the sheaf model of a level with names. A code of
level `0` of the model *holds* at a later stage when its first component does (`SheafTower.Tr`).

* `SheafSound.locEM_nn`, `SheafSound.locEM_friedman`: the hypothesis `SheafSound.LocEM` on the topology (for every
  monotone family `P` of propositions on the stages below a stage, `P ∨ (P ⇒ Bot)` holds on a cover) for the
  double-negation topology and for Friedman's topology of a proposition.
* `SheafTower.pi_holds`: a product into the propositions holds at a later stage exactly when every value of its
  family holds below it. The proof uses the field `pi_fst` of the tower: the first component of such a product is
  the product of the sheaf model.
* `SheafTower.em_inhabited`: under `SheafSound.LocEM K`, every code that the closed type `EM` denotes in the model
  of the tower has an element; `SheafTower.em` gives such a code at every stage, from the derivation `em_derivable`
  of `EM : Sort 0`, which is within `m + 1` universes by `Der.Within.mono`.
* `SheafTower.nn_em`, `SheafTower.friedman_em` and `SheafTower.nn_em_sound`, `SheafTower.friedman_em_sound`: the
  instances for the two named topologies.
* `SheafTower.falseTy_holds_iff`: the type `∀ R : Sort 0, R` holds at a stage exactly when the empty sieve covers
  it. The empty proposition has a name by the field `nm0` of the tower.

The proofs follow the section `Sheaf` of `SheafModel/GlueSoundness.lean`; the inversions of denotations of its
section `Abstract` hold in every full model and are used as they are.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue TypeTheory Full

/-! ## The hypothesis on the topology for the two named topologies -/

namespace SheafSound

/-- The double-negation topology satisfies the hypothesis of excluded middle. -/
theorem locEM_nn (K : BasePreorder.{v}) : @LocEM K Topology.nn :=
  fun _ P mono => @Loc.mono K Topology.nn _ _ _
    (fun _ _ H => H.elim Or.inl fun n => Or.inr fun t kt pt => (n t kt pt).elim) (loc_em_nn P mono)

/-- Friedman's topology of a proposition `A` satisfies the hypothesis of excluded middle. -/
theorem locEM_friedman (K : BasePreorder.{v}) (A : Prop) : @LocEM K (Topology.friedman A) :=
  fun _ P mono => @Loc.mono K (Topology.friedman A) _ _ _
    (fun _ _ H => H.elim Or.inl fun n => Or.inr fun t kt pt => (bot_friedman_iff A t).2 (n t kt pt))
    (loc_em_friedman A P mono)

end SheafSound

/-! ## The denotations of the subterms of excluded middle in the model of a tower -/

namespace SheafTower

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K] {Goal : Prop}
  {hG : ∀ p : K.P, Bot p → Goal} {m : Nat} (tw : SheafTower.{v, u} K Goal hG m)

local notation "𝔐" => SheafTower.model tw

/-- The model of a tower has a universe of propositions. -/
theorem zero_lt (m : Nat) : 0 < m + 1 := Nat.succ_le_succ (Nat.zero_le m)

/-- A code of level `0` of the model of a tower holds at a later stage: its first component holds. -/
abbrev Tr {p : K.P} (T : ((𝔐).C.S p).U 0) (s : K.P) (k : K.le s p) : Prop :=
  GU.Holds (X := modelLevelE.{v, u} K) T.1 s k

/-- **A product into the propositions holds at a later stage exactly when every value of its family holds below
it.** -/
theorem pi_holds {n : Nat} {l₁ : Nat} {A : Tm n} {B : Tm (n + 1)} {p : K.P} {ρ : Valuation (𝔐).C p n}
    {T : ((𝔐).C.S p).U 0} (hT : DenotesTy (𝔐) (.pi l₁ 0 A B) p ρ 0 T) :
    ∃ (A₀ : ((𝔐).C.S p).U l₁) (B₀ : KripkeFamily (𝔐).C A₀ 0), DenotesTy (𝔐) A p ρ l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : ((𝔐).C.S q).El ((𝔐).C.resU hq A₀)),
        DenotesTy (𝔐) B q (extendValuation (restrictValuation hq ρ) ⟨l₁, (𝔐).C.resU hq A₀, y⟩) 0
          (B₀.fam hq y)) ∧
      ∀ (s : K.P) (k : K.le s p), tw.Tr T s k ↔
        ∀ (t : K.P) (kt : K.le t s) (y : ((𝔐).C.S t).El ((𝔐).C.resU (K.trans kt k) A₀)),
          tw.Tr (B₀.fam (K.trans kt k) y) t (K.refl t) := by
  obtain ⟨A₀, B₀, hA, hB, r⟩ := SheafSound.pi_inv hT
  have cT : ((modelCoreE.{v, u} K).S p).CodeEq (tw.pi.pi rfl A₀ B₀).1 T.1 := tyRel_iff.mp r
  have cP := tw.pi_fst rfl A₀ B₀
  exact ⟨A₀, B₀, hA, hB, fun s k =>
    ((SheafSound.holds_iff_of_codeEq (X := modelLevelE.{v, u} K) (tw.pi.pi rfl A₀ B₀).1 T.1 cT s k).symm.trans
      (SheafSound.holds_iff_of_codeEq (X := modelLevelE.{v, u} K) (tw.pi.pi rfl A₀ B₀).1
        (gPi 0 rfl A₀.1 (tw.D.famFst B₀)) cP s k))⟩

/-- A variable whose value stands for a proposition holds where the proposition holds. -/
theorem var_holds {n : Nat} {i : Fin n} {p : K.P} {ρ : Valuation (𝔐).C p n} {T : ((𝔐).C.S p).U 0}
    (hT : DenotesTy (𝔐) (.var i) p ρ 0 T) {A : ((𝔐).C.S p).U 0}
    (hA : SheafSound.IsProp (M := 𝔐) (zero_lt m) (ρ i) A) (s : K.P) (k : K.le s p) :
    tw.Tr T s k ↔ tw.Tr A s k :=
  (SheafSound.holds_iff_of_codeEq (X := modelLevelE.{v, u} K) A.1 T.1
    (SheafSound.var_codeEq (zero_lt m) hT hA) s k).symm

/-- **Modus ponens**: an implication into a variable that stands for a proposition `Q`. -/
theorem imp_elim {n : Nat} {A : Tm n} {iQ : Fin n} {p : K.P} {ρ : Valuation (𝔐).C p n} {T : ((𝔐).C.S p).U 0}
    (hT : DenotesTy (𝔐) (.pi 0 0 A (.var iQ.succ)) p ρ 0 T) {Q : ((𝔐).C.S p).U 0}
    (hQ : SheafSound.IsProp (M := 𝔐) (zero_lt m) (ρ iQ) Q) :
    ∃ A₀ : ((𝔐).C.S p).U 0, DenotesTy (𝔐) A p ρ 0 A₀ ∧
      ∀ (s : K.P) (k : K.le s p), tw.Tr T s k → tw.Tr A₀ s k → tw.Tr Q s k := by
  obtain ⟨A₀, B₀, hA, hB, ch⟩ := tw.pi_holds hT
  refine ⟨A₀, hA, fun s k HT HA => ?_⟩
  let y : ((𝔐).C.S s).El ((𝔐).C.resU k A₀) :=
    GU.proof (X := modelLevelE.{v, u} K) (GU.res (X := modelLevelE.{v, u} K) A₀.1 k) HA
  have h1 := (ch s k).1 HT s (K.refl s) y
  exact (tw.var_holds (hB s k y) (SheafSound.IsProp.res (zero_lt m) k hQ) s (K.refl s)).1 h1

/-- **The negation of a variable** that stands for a proposition `P` holds at a stage below which `P` holds only
where the empty sieve covers. The codomain is arbitrary. -/
theorem neg_holds {n : Nat} {B : Tm (n + 1)} {i : Fin n} {p : K.P} {ρ : Valuation (𝔐).C p n}
    {T : ((𝔐).C.S p).U 0} (hT : DenotesTy (𝔐) (.pi 0 0 (.var i) B) p ρ 0 T) {P : ((𝔐).C.S p).U 0}
    (hP : SheafSound.IsProp (M := 𝔐) (zero_lt m) (ρ i) P) (s : K.P) (k : K.le s p)
    (H : ∀ (t : K.P) (kt : K.le t s), tw.Tr P t (K.trans kt k) → Bot t) : tw.Tr T s k := by
  obtain ⟨A₀, B₀, hA, hB, ch⟩ := tw.pi_holds hT
  refine (ch s k).2 fun t kt y => ?_
  have HA : tw.Tr A₀ t (K.trans kt k) :=
    GU.holds_of_el (X := modelLevelE.{v, u} K) (GU.res (X := modelLevelE.{v, u} K) A₀.1 (K.trans kt k)) y
  exact SheafSound.holds_of_bot _ t (K.refl t) (H t kt ((tw.var_holds hA hP t _).1 HA))

/-- **The body of excluded middle** `(P → Q) → ((P → ⊥) → Q) → Q` holds, for two variables that stand for
propositions. -/
theorem em_body (hEM : SheafSound.LocEM K) {n : Nat} {iP iQ : Fin n} {Bt : Tm (n + 2)} {p : K.P}
    {ρ : Valuation (𝔐).C p n} {T : ((𝔐).C.S p).U 0}
    (hT : DenotesTy (𝔐) (.pi 0 0 (.pi 0 0 (.var iP) (.var iQ.succ))
      (.pi 0 0 (.pi 0 0 (.pi 0 0 (.var iP.succ) Bt) (.var iQ.succ.succ)) (.var iQ.succ.succ))) p ρ 0 T)
    {P Q : ((𝔐).C.S p).U 0} (hP : SheafSound.IsProp (M := 𝔐) (zero_lt m) (ρ iP) P)
    (hQ : SheafSound.IsProp (M := 𝔐) (zero_lt m) (ρ iQ) Q) : tw.Tr T p (K.refl p) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, ch₁⟩ := tw.pi_holds hT
  refine (ch₁ p (K.refl p)).2 fun s k y => ?_
  have H₁ : tw.Tr A₁ s k :=
    GU.holds_of_el (X := modelLevelE.{v, u} K) (GU.res (X := modelLevelE.{v, u} K) A₁.1 k) y
  obtain ⟨A₂, B₂, hA₂, hB₂, ch₂⟩ := tw.pi_holds (hB₁ s k y)
  refine (ch₂ s (K.refl s)).2 fun t kt y₂ => ?_
  have H₂ : tw.Tr A₂ t kt :=
    GU.holds_of_el (X := modelLevelE.{v, u} K) (GU.res (X := modelLevelE.{v, u} K) A₂.1 kt) y₂
  have hP₁ := SheafSound.IsProp.res (zero_lt m) k hP
  have hQ₁ := SheafSound.IsProp.res (zero_lt m) k hQ
  have hQ₂ := SheafSound.IsProp.res (zero_lt m) kt hQ₁
  refine (tw.var_holds (hB₂ t kt y₂) hQ₂ t (K.refl t)).2 ?_
  obtain ⟨A₃, hA₃, e₃⟩ := tw.imp_elim hA₁ hQ
  obtain ⟨A₄, hA₄, e₄⟩ := tw.imp_elim hA₂ hQ₁
  show tw.Tr Q t (K.trans kt k)
  refine (GU.prop (X := modelLevelE.{v, u} K) Q.1).closed t (K.trans kt k) (Loc.mono ?_
    (hEM t (fun u ku => tw.Tr P u (K.trans ku (K.trans kt k)))
      (fun u ku H w kw => SheafSound.holds_mono P.1 H w kw)))
  intro u ku H
  cases H with
  | inl H =>
    exact e₃ u (K.trans ku (K.trans kt k)) (SheafSound.holds_mono A₁.1 H₁ u (K.trans ku kt))
      ((tw.var_holds hA₃ hP u _).2 H)
  | inr H =>
    exact e₄ u (K.trans ku kt) (SheafSound.holds_mono A₂.1 H₂ u ku) (tw.neg_holds hA₄ hP₁ u (K.trans ku kt) H)

/-- **Excluded middle holds in the model of a tower**, at level `0`. -/
theorem em_holds (hEM : SheafSound.LocEM K) {p : K.P} {ρ : Valuation (𝔐).C p 0} {T : ((𝔐).C.S p).U 0}
    (hT : DenotesTy (𝔐) EM p ρ 0 T) : tw.Tr T p (K.refl p) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, ch₁⟩ := tw.pi_holds hT
  refine (ch₁ p (K.refl p)).2 fun s k y => ?_
  obtain ⟨_, c₁⟩ := SheafSound.sort_codeEq hA₁ k
  have hP := SheafSound.isProp_of_el (zero_lt m) c₁ y
  obtain ⟨A₂, B₂, hA₂, hB₂, ch₂⟩ := tw.pi_holds (hB₁ s k y)
  refine (ch₂ s (K.refl s)).2 fun t kt y₂ => ?_
  obtain ⟨_, c₂⟩ := SheafSound.sort_codeEq hA₂ kt
  exact tw.em_body hEM (iP := Fin.succ fz) (iQ := fz) (hB₂ t kt y₂) (SheafSound.IsProp.res (zero_lt m) kt hP)
    (SheafSound.isProp_of_el (zero_lt m) c₂ y₂)

/-- A code that excluded middle denotes has level `0`. -/
theorem em_level {p : K.P} {ρ : Valuation (𝔐).C p 0} {ℓ : Nat} {T : ((𝔐).C.S p).U ℓ}
    (hT : DenotesTy (𝔐) EM p ρ ℓ T) : 0 = ℓ := by
  obtain ⟨_, _, _, _, r⟩ := SheafSound.pi_inv hT
  exact r.level

/-- **The type `∀ R : Sort 0, R` holds at a stage exactly when the empty sieve covers it**, in the model of a
tower. -/
theorem falseTy_holds_iff {n : Nat} {p : K.P} {ρ : Valuation (𝔐).C p n} {T : ((𝔐).C.S p).U 0}
    (hT : DenotesTy (𝔐) (falseTy : Tm n) p ρ 0 T) :
    GU.Holds (X := modelLevelE.{v, u} K) T.1 p (K.refl p) ↔ Bot p := by
  refine ⟨fun H => ?_, fun b => SheafSound.holds_of_bot _ p (K.refl p) b⟩
  obtain ⟨A₀, B₀, hA, hB, ch⟩ := tw.pi_holds hT
  obtain ⟨_, c⟩ := SheafSound.sort_codeEq hA (K.refl p)
  obtain ⟨y, hy⟩ := SheafSound.exists_isProp (M := 𝔐) (zero_lt m) c
    ⟨emptyCode (modelLevelE.{v, u} K) p 0, tw.nm0 _⟩
  exact (tw.var_holds (hB p (K.refl p) y) hy p (K.refl p)).1 ((ch p (K.refl p)).1 H p (K.refl p) y)

/-! ## The theorems -/

/-- **Excluded middle in the model of a tower**: every code that the closed type `EM` denotes has an element. -/
theorem em_inhabited (hEM : SheafSound.LocEM K) (p : K.P) (ρ : Valuation tw.model.C p 0) (ℓ : Nat)
    (T : (tw.model.C.S p).U ℓ) (hT : DenotesTy tw.model EM p ρ ℓ T) : Nonempty ((tw.model.C.S p).El T) := by
  have e := tw.em_level hT
  subst e
  exact ⟨GU.proof (X := modelLevelE.{v, u} K) T.1 (tw.em_holds hEM hT)⟩

/-- `EM : Sort 0` is derivable within `m + 1` universes. -/
theorem em_derivable_within_succ (m : Nat) : em_derivable.Within (m + 1) :=
  Der.Within.mono (Nat.succ_le_succ (Nat.zero_le m)) em_derivable em_derivable_within

/-- **Excluded middle denotes a code with an element**, at every stage of the model of a tower. -/
theorem em (hEM : SheafSound.LocEM K) (p : K.P) :
    ∃ T : (tw.model.C.S p).U 0, DenotesTy tw.model EM p (emptyValuation p) 0 T ∧
      Nonempty ((tw.model.C.S p).El T) := by
  obtain ⟨T, _, hT, _, _⟩ := soundness_ty tw.model em_derivable (em_derivable_within_succ m) p
    (emptyValuation p) (valid_nil p _)
  exact ⟨T, hT, tw.em_inhabited hEM p _ 0 T hT⟩

end SheafTower

/-! ## The two named topologies -/

section NN

variable {K : BasePreorder.{v}} {Goal : Prop} {m : Nat} [XE : @ExtraBase.{v, u} K Topology.nn]
  {hG : ∀ p : K.P, @Bot K Topology.nn p → Goal} (tw : @SheafTower.{v, u} K Topology.nn XE Goal hG m)

local notation "𝔑" => @SheafTower.model K Topology.nn XE Goal hG m tw

/-- **Excluded middle in the model of a tower for the double-negation topology**: every code that `EM` denotes has
an element. -/
theorem SheafTower.nn_em (p : K.P) (ρ : Valuation (𝔑).C p 0) (ℓ : Nat) (T : ((𝔑).C.S p).U ℓ)
    (hT : DenotesTy (𝔑) EM p ρ ℓ T) : Nonempty (((𝔑).C.S p).El T) :=
  @SheafTower.em_inhabited.{v, u} K Topology.nn XE Goal hG m tw (SheafSound.locEM_nn K) p ρ ℓ T hT

/-- Excluded middle denotes a code with an element, at every stage of the model of a tower, for the double-negation
topology. -/
theorem SheafTower.nn_em_sound (p : K.P) :
    ∃ T : ((𝔑).C.S p).U 0, DenotesTy (𝔑) EM p (emptyValuation p) 0 T ∧ Nonempty (((𝔑).C.S p).El T) :=
  @SheafTower.em.{v, u} K Topology.nn XE Goal hG m tw (SheafSound.locEM_nn K) p

end NN

section Friedman

variable {K : BasePreorder.{v}} {Goal : Prop} {m : Nat} (A : Prop)
  [XE : @ExtraBase.{v, u} K (Topology.friedman A)] {hG : ∀ p : K.P, @Bot K (Topology.friedman A) p → Goal}
  (tw : @SheafTower.{v, u} K (Topology.friedman A) XE Goal hG m)

local notation "𝔉" => @SheafTower.model K (Topology.friedman A) XE Goal hG m tw

/-- **Excluded middle in the model of a tower for Friedman's topology of `A`**: every code that `EM` denotes has an
element. -/
theorem SheafTower.friedman_em (p : K.P) (ρ : Valuation (𝔉).C p 0) (ℓ : Nat) (T : ((𝔉).C.S p).U ℓ)
    (hT : DenotesTy (𝔉) EM p ρ ℓ T) : Nonempty (((𝔉).C.S p).El T) :=
  @SheafTower.em_inhabited.{v, u} K (Topology.friedman A) XE Goal hG m tw (SheafSound.locEM_friedman K A) p ρ ℓ T hT

/-- Excluded middle denotes a code with an element, at every stage of the model of a tower, for Friedman's
topology. -/
theorem SheafTower.friedman_em_sound (p : K.P) :
    ∃ T : ((𝔉).C.S p).U 0, DenotesTy (𝔉) EM p (emptyValuation p) 0 T ∧ Nonempty (((𝔉).C.S p).El T) :=
  @SheafTower.em.{v, u} K (Topology.friedman A) XE Goal hG m tw (SheafSound.locEM_friedman K A) p

end Friedman

end SheafModel
