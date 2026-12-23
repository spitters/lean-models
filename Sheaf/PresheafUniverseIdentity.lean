/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.PresheafUniverseSigma

/-!
# The universe of presheaves is closed under identity types

The code `Tm.codeId a x y` has at `(p, γ)` and `q ≤ p` the `id` code of the values of `x` and `y` at the restriction of `γ` to
`q`. The relation of identity codes is stable under restriction (`Tm.id_stable`).

* `ElCode.codeIdIso`: the decoding of `Tm.codeId a x y` is isomorphic to the identity type `Ty.id x y`.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid CodedSetoid CodedSetoid.carrier CodedSetoid.code)
open Sheaf.Code

variable {K : BasePreorder.{u + 1}} {Γ : Ctx K}

section Id

variable {a : Tm Γ (Ty.U Γ)}

/-- The relation of the values of two terms of a decoding is stable under restriction. -/
theorem Tm.id_stable (x y : Tm Γ (ElCode a)) {p q : K.P} {h : K.le q p} {γ₁ : Γ.V p}
    {γ₂ : Γ.V q} (r : Γ.R h γ₁ γ₂)
    (H : CodeRel (a.cd p γ₁) (a.cd p γ₁) (x.V p γ₁).down.1 (y.V p γ₁).down.1) :
    CodeRel (a.cd q γ₂) (a.cd q γ₂) (x.V q γ₂).down.1 (y.V q γ₂).down.1 := by
  have E := (a.cd q γ₂).2.2
  have hx := ElCode.rawRes_of_R a r r (x.R r)
  have hy := ElCode.rawRes_of_R a r r (y.R r)
  have m := a.rawRes_rel r r (Γ.R_refl p γ₁) H
  exact rel_trans E E (rel_symm E hx) (rel_trans E E m hy)

/-- The `id` code at a stage and an element of the context. -/
noncomputable def idCode (x y : Tm Γ (ElCode a)) {q : K.P} (γ : Γ.V q) : CodedSetoid.{u} :=
  ⟨PUnit, ⟨Code.id (a.cd q γ).code (x.V q γ).down.1 (y.V q γ).down.1,
    ⟨(a.cd q γ).2.2, (x.V q γ).down.2, (y.V q γ).down.2⟩⟩⟩

/-- Equal `id` codes at elements of the context related over an identity arrow. -/
theorem idCode_eq (x y : Tm Γ (ElCode a)) {q : K.P} {γ₁ γ₂ : Γ.V q}
    (e : Γ.R (K.refl q) γ₁ γ₂) :
    CodeEq (idCode x y γ₁) (idCode x y γ₂) :=
  ⟨(a.R e).1 q (K.refl q), ElCode.rel_of_R a e (x.R e), ElCode.rel_of_R a e (y.R e)⟩

/-- The presheaf of `id` codes at a stage and an element of the context. -/
noncomputable def idPresheaf (x y : Tm Γ (ElCode a)) {p : K.P} (γ : Γ.V p) : CodePresheaf K p where
  c := fun _ h => idCode x y (Γ.res h γ)
  ρ := fun _ _ _ _ u => u
  ρ_rel := fun _ _ h h' {_ _} H => Tm.id_stable x y (resEdge h h' γ) H
  ρ_refl := fun _ _ {_} H => H
  ρ_trans := fun _ _ _ h h' h'' {_} H =>
    Tm.id_stable x y (resEdge h (K.trans h'' h') γ) H

/-- The code of the identity type, as a term of the universe. -/
noncomputable def Tm.codeId (x y : Tm Γ (ElCode a)) : Tm Γ (Ty.U Γ) where
  V := fun _ γ => idPresheaf x y γ
  R := fun {_ _ h γ γ'} r =>
    ⟨fun _ h' => idCode_eq x y (Γ.R_func (Γ.res_R (K.trans h' h) γ)
        (Γ.R_trans r (Γ.res_R h' γ'))),
      fun _ _ h' h'' _ _ H => Tm.id_stable x y (resEdge (K.trans h' h) h'' γ) H⟩

/-- The decoding of the `id` code is the identity type. -/
noncomputable def ElCode.codeIdIso (x y : Tm Γ (ElCode a)) :
    Ty.Iso (ElCode (Tm.codeId x y)) (Ty.id x y) where
  to := fun _ γ u => ⟨⟨ElCode.R_of_rel a _ (Tm.id_stable x y (resReflEdge γ) u.down.2)⟩⟩
  inv := fun _ γ e => ⟨⟨⟨⟩, Tm.id_stable x y (Γ.R_symm (resReflEdge γ))
    (ElCode.rel_of_R a _ e.down.down)⟩⟩
  to_R := fun {_ _ _ _ _} _ {_ _} _ => trivial
  inv_R := fun {_ _ h γ _} _ {e _} _ =>
    Tm.id_stable x y (Γ.res_R h γ) (ElCode.rel_of_R a _ e.down.down)
  inv_to := fun _ _ u => u.down.2
  to_inv := fun _ _ _ => trivial

end Id

end Sheaf
