/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Sheafification
import Sheaf.PresheafProposition

/-!
# Composition of isomorphisms of types

`Ty.Iso.trans` is the composite of two isomorphisms.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K}

/-! ## Isomorphisms -/

section Iso

variable {A B C : Ty Γ}

/-- The composite of two isomorphisms. -/
def Ty.Iso.trans (i : Ty.Iso A B) (j : Ty.Iso B C) : Ty.Iso A C where
  to := fun p γ x => j.to p γ (i.to p γ x)
  inv := fun p γ z => i.inv p γ (j.inv p γ z)
  to_R := fun r _ _ e => j.to_R r (i.to_R r e)
  inv_R := fun r _ _ e => i.inv_R r (j.inv_R r e)
  inv_to := fun p γ x => A.R_trans (i.inv_R (Γ.R_refl p γ) (j.inv_to p γ _)) (i.inv_to p γ x)
  to_inv := fun p γ z => C.R_trans (j.to_R (Γ.R_refl p γ) (i.to_inv p γ _)) (j.to_inv p γ z)

/-- The plus construction applied to the maps of an isomorphism, on families. -/
def plusMap (f : ∀ p γ, A.V p γ → B.V p γ)
    (f_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {x y}, A.R r x y →
      B.R r (f p γ x) (f q γ' y))
    {p : K.P} {γ : Γ.V p} (F : PlusEl A p γ) : PlusEl B p γ :=
  ⟨F.C, fun q h m γ' r => f q γ' (F.x q h m γ' r),
    fun q s h h' m m' γ' γ'' r r' => f_R r' (F.c q s h h' m m' γ' γ'' r r')⟩

/-- The plus construction is functorial on isomorphisms. -/
def Ty.Iso.plus (i : Ty.Iso A B) : Ty.Iso (Ty.plus A) (Ty.plus B) where
  to := fun _ _ F => plusMap i.to i.to_R F
  inv := fun _ _ F => plusMap i.inv i.inv_R F
  to_R := fun _ _ _ e => by
    obtain ⟨T, hT, H⟩ := e
    exact ⟨T, hT, fun t k mt mF mG γt rt => i.to_R (Γ.R_refl t γt) (H t k mt mF mG γt rt)⟩
  inv_R := fun _ _ _ e => by
    obtain ⟨T, hT, H⟩ := e
    exact ⟨T, hT, fun t k mt mF mG γt rt => i.inv_R (Γ.R_refl t γt) (H t k mt mF mG γt rt)⟩
  inv_to := fun _ _ F => ⟨Sieve.top _, Sieve.top_dense _, fun t k _ mF mG γt rt =>
    A.R_trans (i.inv_to t γt _) (F.c t t k (K.refl t) mF mG γt γt rt (Γ.R_refl t γt))⟩
  to_inv := fun _ _ F => ⟨Sieve.top _, Sieve.top_dense _, fun t k _ mF mG γt rt =>
    B.R_trans (i.to_inv t γt _) (F.c t t k (K.refl t) mF mG γt γt rt (Γ.R_refl t γt))⟩

end Iso

/-! ## Binary products -/

section Prod

variable {A B : Ty Γ}

/-- The witnesses of the intersection of two covers: pairs of witnesses. -/
def prodCoverW {p : K.P} (C₁ C₂ : Cover K p) (t : K.P) (ht : K.le t p) : Wit K → Prop
  | .leaf => False
  | .node _ w₁ w₂ => C₁.W t ht w₁ ∧ C₂.W t ht w₂

/-- The upward map of pairs of witnesses. -/
def prodCoverMono {p : K.P} (C₁ C₂ : Cover K p) (t s : K.P) (ht : K.le t p) (hs : K.le s t) :
    (w : Wit K) → prodCoverW C₁ C₂ t ht w → Wit K
  | .leaf, hw => hw.elim
  | .node q w₁ w₂, hw => .node q (C₁.monoW t s ht hs w₁ hw.1) (C₂.monoW t s ht hs w₂ hw.2)

/-- The intersection of two covers. -/
def Cover.prod {p : K.P} (C₁ C₂ : Cover K p) : Cover K p where
  W := prodCoverW C₁ C₂
  monoW := prodCoverMono C₁ C₂
  monoW_spec := fun t s ht hs w hw => by
    cases w with
    | leaf => exact hw.elim
    | node q w₁ w₂ =>
      exact ⟨C₁.monoW_spec t s ht hs w₁ hw.1, C₂.monoW_spec t s ht hs w₂ hw.2⟩
  denseW := by
    refine Sieve.Dense.mono (C₁.sieve_dense.and C₂.sieve_dense) ?_
    intro t _ ⟨⟨m₁⟩, ⟨m₂⟩⟩
    exact ⟨⟨.node t m₁.1 m₂.1, m₁.2, m₂.2⟩⟩

/-- The binary product of two types. -/
abbrev Ty.prod (A B : Ty Γ) : Ty Γ := Ty.sigma A (B.sub (wk A))

/-- The plus construction preserves binary products. -/
def Ty.plusProdIso : Ty.Iso (Ty.plus (Ty.prod A B)) (Ty.prod (Ty.plus A) (Ty.plus B)) where
  to := fun _ _ F => ⟨⟨F.C, fun q h m γ' r => (F.x q h m γ' r).1,
      fun q s h h' m m' γ' γ'' r r' => (F.c q s h h' m m' γ' γ'' r r').fst⟩,
    ⟨F.C, fun q h m γ' r => (F.x q h m γ' r).2,
      fun q s h h' m m' γ' γ'' r r' => (F.c q s h h' m m' γ' γ'' r r').snd⟩⟩
  inv := fun _ _ F => ⟨Cover.prod F.1.C F.2.C,
    fun q h m γ' r => match m with
      | ⟨.leaf, hw⟩ => hw.elim
      | ⟨.node _ w₁ w₂, hw⟩ => ⟨F.1.x q h ⟨w₁, hw.1⟩ γ' r, F.2.x q h ⟨w₂, hw.2⟩ γ' r⟩,
    fun q s h h' m m' γ' γ'' r r' => by
      obtain ⟨w, hw⟩ := m
      obtain ⟨w', hw'⟩ := m'
      cases w with
      | leaf => exact hw.elim
      | node _ w₁ w₂ =>
        cases w' with
        | leaf => exact hw'.elim
        | node _ w₁' w₂' =>
          exact ⟨F.1.c q s h h' ⟨w₁, hw.1⟩ ⟨w₁', hw'.1⟩ γ' γ'' r r',
            F.2.c q s h h' ⟨w₂, hw.2⟩ ⟨w₂', hw'.2⟩ γ' γ'' r r'⟩⟩
  to_R := fun _ _ _ e => by
    obtain ⟨T, hT, H⟩ := e
    exact ⟨⟨T, hT, fun t k mt mF mG γt rt => (H t k mt mF mG γt rt).fst⟩,
      ⟨T, hT, fun t k mt mF mG γt rt => (H t k mt mF mG γt rt).snd⟩⟩
  inv_R := fun _ _ _ e => by
    obtain ⟨⟨T₁, hT₁, H₁⟩, ⟨T₂, hT₂, H₂⟩⟩ := e
    refine ⟨Sieve.and T₁ T₂, hT₁.and hT₂, fun t k mt mF mG γt rt => ?_⟩
    obtain ⟨wF, hwF⟩ := mF
    obtain ⟨wG, hwG⟩ := mG
    cases wF with
    | leaf => exact hwF.elim
    | node _ u₁ u₂ =>
      cases wG with
      | leaf => exact hwG.elim
      | node _ v₁ v₂ =>
        exact ⟨H₁ t k mt.1 ⟨u₁, hwF.1⟩ ⟨v₁, hwG.1⟩ γt rt, H₂ t k mt.2 ⟨u₂, hwF.2⟩ ⟨v₂, hwG.2⟩ γt rt⟩
  inv_to := fun _ _ F => ⟨Sieve.top _, Sieve.top_dense _, fun t k _ mF mG γt rt => by
    obtain ⟨w, hw⟩ := mF
    cases w with
    | leaf => exact hw.elim
    | node _ w₁ w₂ =>
      exact ⟨(F.c t t k (K.refl t) ⟨w₁, hw.1⟩ mG γt γt rt (Γ.R_refl t γt)).fst,
        (F.c t t k (K.refl t) ⟨w₂, hw.2⟩ mG γt γt rt (Γ.R_refl t γt)).snd⟩⟩
  to_inv := fun _ _ F =>
    ⟨⟨Sieve.top _, Sieve.top_dense _, fun t k _ mF mG γt rt => by
      obtain ⟨w, hw⟩ := mF
      cases w with
      | leaf => exact hw.elim
      | node _ w₁ w₂ =>
        exact F.1.c t t k (K.refl t) ⟨w₁, hw.1⟩ mG γt γt rt (Γ.R_refl t γt)⟩,
      ⟨Sieve.top _, Sieve.top_dense _, fun t k _ mF mG γt rt => by
      obtain ⟨w, hw⟩ := mF
      cases w with
      | leaf => exact hw.elim
      | node _ w₁ w₂ =>
        exact F.2.c t t k (K.refl t) ⟨w₂, hw.2⟩ mG γt γt rt (Γ.R_refl t γt)⟩⟩

/-- The associated sheaf preserves binary products. -/
def Ty.sheafifyProdIso :
    Ty.Iso (Ty.sheafify (Ty.prod A B)) (Ty.prod (Ty.sheafify A) (Ty.sheafify B)) :=
  Ty.Iso.trans (Ty.Iso.plus Ty.plusProdIso) Ty.plusProdIso

end Prod

end Sheaf
