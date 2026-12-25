/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerConv

/-!
# The universes of the step from `n` universes to `n + 1`

For the core `Tower.core T.C n` of the step over the formers `T` of a full model with `n` universes whose propositions are
the sieves (`P : PropSieve T.C`), the `n + 1` universes of the step (`towerUniv`):

* the universe of a level `ℓ < n` is that of `T` (`univLo`): the code of the step of the universe of `T`;
* the universe of level `n` is new (`univTop`): the presheaf `topU` of the codes of `T` of level `n`, whose code at a
  stage is the small setoid `Fibre.UnivS` of the codes of `T` at that stage, with the equality of codes. Its elements
  are the codes of `T` of level `n` (`towerUniv_top_el`), and the code of the step of an element `X` is `ofCodeT X`.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code SmallSetoid)

namespace Tower

open PresheafModel Fibre

variable {K₁ : BasePreorder.{u + 1}} {n : Nat}

/-! ## Auxiliary lemmas -/

universe v in
theorem dite_pos' {c : Prop} (d : Decidable c) {α : Sort v} (t : c → α) (e : ¬c → α) (hc : c) :
    @dite α c d t e = t hc := by
  cases d with
  | isTrue h => rfl
  | isFalse h => exact absurd hc h

universe v in
theorem dite_neg' {c : Prop} (d : Decidable c) {α : Sort v} (t : c → α) (e : ¬c → α) (hc : ¬c) :
    @dite α c d t e = e hc := by
  cases d with
  | isTrue h => exact absurd h hc
  | isFalse h => rfl

/-- The relation of two elements of the code of a small setoid is the relation of the setoid. -/
theorem embedRel {X : SmallSetoid.{u}} {x y : X.carrier} :
    (Code.embed X).rel (Code.embed X) x y ↔ X.eqv x y :=
  ⟨fun ⟨_, e⟩ => e, fun e => ⟨rfl, e⟩⟩

/-! ## The presheaf of the codes of one level of the model below -/

/-- **The presheaf of the codes of level `ℓ` of a core over `K₁`**, over the lifted preorder: at a stage, the small
setoid of the codes at that stage; the restriction is the restriction of codes. -/
noncomputable def topU (TC : KripkeCore.{u + 1, u + 1} K₁) (ℓ : Nat) (p : (BasePreorder.lift K₁).P) :
    CodePresheaf (BasePreorder.lift K₁) p where
  c := fun q _ => ⟨(TC.S q.down).U ℓ, Code.embed (UnivS TC ℓ q.down), rfl⟩
  ρ := fun q s _ h' X => TC.resU (p := q.down) (q := s.down) h' X
  ρ_rel := fun _ _ _ h' {_ _} r => embedRel.mpr (TC.resU_congr h' (embedRel.mp r))
  ρ_refl := fun _ _ {X} _ => embedRel.mpr (TC.resU_refl X)
  ρ_trans := fun _ _ _ _ h' h'' {X} _ => embedRel.mpr (TC.resU_trans h' h'' X)

/-- The relation of the codes of `topU` at a stage is the equality of codes. -/
theorem topU_rel {TC : KripkeCore.{u + 1, u + 1} K₁} {ℓ : Nat} {p p' q : (BasePreorder.lift K₁).P}
    (h : (BasePreorder.lift K₁).le q p) (h' : (BasePreorder.lift K₁).le q p') {X Y : (TC.S q.down).U ℓ} :
    CodeRel ((topU TC ℓ p).c q h) ((topU TC ℓ p').c q h') X Y ↔ (TC.S q.down).CodeEq X Y :=
  embedRel

/-- The presheaf of the codes at a later stage is the restriction of the presheaf of the codes. -/
theorem topU_along (TC : KripkeCore.{u + 1, u + 1} K₁) (ℓ : Nat) {p q : (BasePreorder.lift K₁).P}
    (hq : (BasePreorder.lift K₁).le q p) :
    CodePresheaf.Rel ((BasePreorder.lift K₁).refl q) (CodePresheaf.res hq (topU TC ℓ p)) (topU TC ℓ q) :=
  ⟨fun _ _ => rfl, fun _ _ _ h'' _ _ r => embedRel.mpr (TC.resU_congr h'' (embedRel.mp r))⟩

variable {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)

include P in
/-- Two codes of `T` are equal exactly when their codes of the step are. -/
theorem ofCodeT_eq_iff {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {X Y : (T.C.S p.down).U ℓ} (h : ℓ ≤ n) :
    ((core T.C n).S p).CodeEq (ofCodeT X h) (ofCodeT Y h) ↔ (T.C.S p.down).CodeEq X Y :=
  ⟨fun c => ((T.C.S p.down).codeEq_equiv ℓ).trans (((T.C.S p.down).codeEq_equiv ℓ).symm (codeT_ofCodeT P X h))
      (((T.C.S p.down).codeEq_equiv ℓ).trans ((codeT_eq_iff P _ _ h).mp c) (codeT_ofCodeT P Y h)),
    fun c => ofCodeT_congr P h c⟩

/-! ## The universe of one level -/

/-- The universe of level `ℓ` of the step: the fields of `FullUniv` at one level. -/
structure UnivAt (T : FullFormers.{u + 1, u + 1} False K₁ n) (ℓ : Nat) : Type (u + 2) where
  univ : (p : (BasePreorder.lift K₁).P) → ((core T.C n).S p).U (ℓ + 1)
  univIn : ∀ {p : (BasePreorder.lift K₁).P}, ((core T.C n).S p).U ℓ → ((core T.C n).S p).El (univ p)
  univOut : ∀ {p : (BasePreorder.lift K₁).P}, ((core T.C n).S p).El (univ p) → ((core T.C n).S p).U ℓ
  univOut_in : ∀ {p : (BasePreorder.lift K₁).P} (A : ((core T.C n).S p).U ℓ),
    ((core T.C n).S p).CodeEq (univOut (univIn A)) A
  univ_eqv : ∀ {p : (BasePreorder.lift K₁).P} (x y : ((core T.C n).S p).El (univ p)),
    ((core T.C n).S p).Eqv (univ p) x y ↔ ((core T.C n).S p).CodeEq (univOut x) (univOut y)
  univ_along : ∀ {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p),
    CodeAlong (core T.C n) hq (univ p) (univ q)
  univOut_along : ∀ {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p)
    (a : ((core T.C n).S p).El (univ p)) (a₁ : ((core T.C n).S q).El (univ q)),
    ElAlong (core T.C n) hq a a₁ → CodeAlong (core T.C n) hq (univOut a) (univOut a₁)

/-! ## The universes below `n`: those of the model below -/

/-- The universe of a level `ℓ < n`: the code of the step of the universe of `T`. -/
noncomputable def univLo (T : FullFormers.{u + 1, u + 1} False K₁ n) {ℓ : Nat} (h : ℓ < n)
    (p : (BasePreorder.lift K₁).P) : ((core T.C n).S p).U (ℓ + 1) :=
  ofCodeT (T.univ.univ p.down ℓ h) h

noncomputable def univInLo {ℓ : Nat} (h : ℓ < n) {p : (BasePreorder.lift K₁).P} (A : ((core T.C n).S p).U ℓ) :
    ((core T.C n).S p).El (univLo T h p) :=
  ofElT P h (T.univ.univIn h (codeT P A (Nat.le_of_lt h)))

noncomputable def univOutLo {ℓ : Nat} (h : ℓ < n) {p : (BasePreorder.lift K₁).P}
    (x : ((core T.C n).S p).El (univLo T h p)) : ((core T.C n).S p).U ℓ :=
  ofCodeT (T.univ.univOut h (toElT P h x)) (Nat.le_of_lt h)

theorem univOutLo_in {ℓ : Nat} (h : ℓ < n) {p : (BasePreorder.lift K₁).P} (A : ((core T.C n).S p).U ℓ) :
    ((core T.C n).S p).CodeEq (univOutLo P h (univInLo P h A)) A :=
  (((core T.C n).S p).codeEq_equiv ℓ).trans
    (ofCodeT_congr P (Nat.le_of_lt h)
      (((T.C.S p.down).codeEq_equiv ℓ).trans
        ((T.univ.univ_eqv h _ _).mp (toElT_ofElT P h (T.univ.univIn h (codeT P A (Nat.le_of_lt h)))))
        (T.univ.univOut_in h _)))
    (ofCodeT_codeT P A (Nat.le_of_lt h))

theorem univLo_eqv {ℓ : Nat} (h : ℓ < n) {p : (BasePreorder.lift K₁).P}
    (x y : ((core T.C n).S p).El (univLo T h p)) :
    ((core T.C n).S p).Eqv (univLo T h p) x y ↔ ((core T.C n).S p).CodeEq (univOutLo P h x) (univOutLo P h y) :=
  ⟨fun r => ofCodeT_congr P (Nat.le_of_lt h) ((T.univ.univ_eqv h _ _).mp (Related.eqv
      (Related.trans (toElT_related P h x) (Related.trans ((elT_related_iff P h x y).mp (Related.of_eqv r))
        (Related.symm (toElT_related P h y)))))),
    fun c => Related.eqv ((elT_related_iff P h x y).mpr (Related.trans (Related.symm (toElT_related P h x))
      (Related.trans (Related.of_eqv ((T.univ.univ_eqv h _ _).mpr ((ofCodeT_eq_iff P (Nat.le_of_lt h)).mp c)))
        (toElT_related P h y))))⟩

include P in
theorem univLo_along {ℓ : Nat} (h : ℓ < n) {p q : (BasePreorder.lift K₁).P}
    (hq : (BasePreorder.lift K₁).le q p) : CodeAlong (core T.C n) hq (univLo T h p) (univLo T h q) :=
  (((core T.C n).S q).codeEq_equiv (ℓ + 1)).trans (ofCodeT_res P hq _ h)
    (ofCodeT_congr P h (T.univ.univ_along (p := p.down) (q := q.down) hq h))

theorem univOutLo_along {ℓ : Nat} (h : ℓ < n) {p q : (BasePreorder.lift K₁).P}
    (hq : (BasePreorder.lift K₁).le q p) (a : ((core T.C n).S p).El (univLo T h p))
    (a₁ : ((core T.C n).S q).El (univLo T h q)) (r : ElAlong (core T.C n) hq a a₁) :
    CodeAlong (core T.C n) hq (univOutLo P h a) (univOutLo P h a₁) := by
  have r' : ElAlong T.C (p := p.down) (q := q.down) hq (toElT P h a) (toElT P h a₁) :=
    Related.trans (T.C.resEl_related hq (toElT_related P h a))
      (Related.trans ((Tower.elAlong_iff P hq h a a₁).mp r) (Related.symm (toElT_related P h a₁)))
  exact (((core T.C n).S q).codeEq_equiv ℓ).trans (ofCodeT_res P hq _ (Nat.le_of_lt h))
    (ofCodeT_congr P (Nat.le_of_lt h)
      (T.univ.univOut_along (p := p.down) (q := q.down) hq h (toElT P h a) (toElT P h a₁) r'))

/-- The universe of a level below `n`. -/
noncomputable def univAtLo {ℓ : Nat} (h : ℓ < n) : UnivAt T ℓ where
  univ := univLo T h
  univIn := fun {_} A => univInLo P h A
  univOut := fun {_} x => univOutLo P h x
  univOut_in := fun {_} A => univOutLo_in P h A
  univ_eqv := fun {_} x y => univLo_eqv P h x y
  univ_along := fun {_ _} hq => univLo_along P h hq
  univOut_along := fun {_ _} hq a a₁ r => univOutLo_along P h hq a a₁ r

/-! ## The new universe: the codes of the model below -/

/-- The universe of a level `ℓ ≥ n`: the presheaf of the codes of `T` of level `ℓ`. -/
noncomputable def univTop (T : FullFormers.{u + 1, u + 1} False K₁ n) {ℓ : Nat} (h₁ : n ≤ ℓ)
    (p : (BasePreorder.lift K₁).P) : ((core T.C n).S p).U (ℓ + 1) :=
  hiCode (ℓ := ℓ + 1) (topU T.C ℓ p) (.inr (Nat.lt_succ_of_le h₁))

noncomputable def univInTop {ℓ : Nat} (h₁ : n ≤ ℓ) (h₂ : ℓ ≤ n) {p : (BasePreorder.lift K₁).P}
    (A : ((core T.C n).S p).U ℓ) : ((core T.C n).S p).El (univTop T h₁ p) :=
  ⟨⟨codeT P A h₂, embedRel.mpr ((T.C.S p.down).codeEq_refl _)⟩⟩

noncomputable def univOutTop {ℓ : Nat} (h₁ : n ≤ ℓ) (h₂ : ℓ ≤ n) {p : (BasePreorder.lift K₁).P}
    (x : ((core T.C n).S p).El (univTop T h₁ p)) : ((core T.C n).S p).U ℓ :=
  ofCodeT (T := T) (x : El₁ (topU T.C ℓ p)).down.1 h₂

theorem univOutTop_in {ℓ : Nat} (h₁ : n ≤ ℓ) (h₂ : ℓ ≤ n) {p : (BasePreorder.lift K₁).P}
    (A : ((core T.C n).S p).U ℓ) :
    ((core T.C n).S p).CodeEq (univOutTop h₁ h₂ (univInTop P h₁ h₂ A)) A :=
  ofCodeT_codeT P A h₂

include P in
theorem univTop_eqv {ℓ : Nat} (h₁ : n ≤ ℓ) (h₂ : ℓ ≤ n) {p : (BasePreorder.lift K₁).P}
    (x y : ((core T.C n).S p).El (univTop T h₁ p)) :
    ((core T.C n).S p).Eqv (univTop T h₁ p) x y ↔
      ((core T.C n).S p).CodeEq (univOutTop h₁ h₂ x) (univOutTop h₁ h₂ y) :=
  ⟨fun r => ofCodeT_congr P h₂ (embedRel.mp r), fun c => embedRel.mpr ((ofCodeT_eq_iff P h₂).mp c)⟩

theorem univTop_along {ℓ : Nat} (h₁ : n ≤ ℓ) {p q : (BasePreorder.lift K₁).P}
    (hq : (BasePreorder.lift K₁).le q p) : CodeAlong (core T.C n) hq (univTop T h₁ p) (univTop T h₁ q) :=
  topU_along T.C ℓ hq

include P in
theorem univOutTop_along {ℓ : Nat} (h₁ : n ≤ ℓ) (h₂ : ℓ ≤ n) {p q : (BasePreorder.lift K₁).P}
    (hq : (BasePreorder.lift K₁).le q p) (a : ((core T.C n).S p).El (univTop T h₁ p))
    (a₁ : ((core T.C n).S q).El (univTop T h₁ q)) (r : ElAlong (core T.C n) hq a a₁) :
    CodeAlong (core T.C n) hq (univOutTop h₁ h₂ a) (univOutTop h₁ h₂ a₁) :=
  (((core T.C n).S q).codeEq_equiv ℓ).trans (ofCodeT_res P hq _ h₂)
    (ofCodeT_congr P h₂ (embedRel.mp
      ((PresheafModel.elAlong_iff hq (ℓ := ℓ + 1) (A := topU T.C ℓ p) (A₁ := topU T.C ℓ q) a a₁).mp r).2))

/-- The universe of a level from `n` on (used at the level `n`). -/
noncomputable def univAtTop {ℓ : Nat} (h₁ : n ≤ ℓ) (h₂ : ℓ ≤ n) : UnivAt T ℓ where
  univ := univTop T h₁
  univIn := fun {_} A => univInTop P h₁ h₂ A
  univOut := fun {_} x => univOutTop h₁ h₂ x
  univOut_in := fun {_} A => univOutTop_in P h₁ h₂ A
  univ_eqv := fun {_} x y => univTop_eqv P h₁ h₂ x y
  univ_along := fun {_ _} hq => univTop_along h₁ hq
  univOut_along := fun {_ _} hq a a₁ r => univOutTop_along P h₁ h₂ hq a a₁ r

/-! ## The `n + 1` universes -/

/-- The universe of a level `ℓ < n + 1`: that of `T` below `n`, the codes of `T` at `n`. -/
noncomputable def univAt (ℓ : Nat) (h : ℓ < n + 1) : UnivAt T ℓ :=
  if h' : ℓ < n then univAtLo P h' else univAtTop P (Nat.le_of_not_lt h') (Nat.le_of_lt_succ h)

theorem univAt_lo {ℓ : Nat} (h : ℓ < n + 1) (h' : ℓ < n) : univAt P ℓ h = univAtLo P h' :=
  dite_pos' _ _ _ h'

theorem univAt_top {ℓ : Nat} (h : ℓ < n + 1) (h₁ : n ≤ ℓ) :
    univAt P ℓ h = univAtTop P h₁ (Nat.le_of_lt_succ h) :=
  dite_neg' _ _ _ (Nat.not_lt_of_le h₁)

/-- **The `n + 1` universes of the step**: the universes below `n` are those of `T`, and the elements of the universe
of level `n` are the codes of `T` of level `n`. -/
noncomputable def towerUniv {K₁ : BasePreorder.{u + 1}} {n : Nat} (T : FullFormers.{u + 1, u + 1} False K₁ n)
    (P : PropSieve T.C) : FullUniv (Tower.core T.C n) (n + 1) where
  univ := fun p ℓ h => (univAt P ℓ h).univ p
  univIn := fun {_ _} h A => (univAt P _ h).univIn A
  univOut := fun {_ _} h x => (univAt P _ h).univOut x
  univOut_in := fun {_ _} h A => (univAt P _ h).univOut_in A
  univ_eqv := fun {_ _} h x y => (univAt P _ h).univ_eqv x y
  univ_along := fun {_ _} hq {_} h => (univAt P _ h).univ_along hq
  univOut_along := fun {_ _} hq {_} h a a₁ r => (univAt P _ h).univOut_along hq a a₁ r

/-- **The elements of the top universe of the step are the codes of `T` of level `n`** equal to themselves: the
elements of the presheaf `topU` of the codes of `T`, that is
`ULift {X : (T.C.S p.down).U n // CodeRel _ _ X X}`, where the relation is the equality of codes (`topU_rel`). -/
theorem towerUniv_top_el (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C)
    (p : (BasePreorder.lift K₁).P) :
    ((core T.C n).S p).El ((towerUniv T P).univ p n (Nat.lt_succ_self n)) = El₁ (topU T.C n p) :=
  congrArg (fun U : UnivAt T n => ((core T.C n).S p).El (U.univ p))
    (univAt_top P (Nat.lt_succ_self n) (Nat.le_refl n))

/-- The universe of the step of a level below `n` is the code of the step of the universe of `T`. -/
theorem towerUniv_lo (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C)
    (p : (BasePreorder.lift K₁).P) {ℓ : Nat} (h : ℓ < n + 1) (h' : ℓ < n) :
    (towerUniv T P).univ p ℓ h = ofCodeT (T.univ.univ p.down ℓ h') h' :=
  congrArg (fun U : UnivAt T ℓ => U.univ p) (univAt_lo P h h')

end Tower

end SheafModel
