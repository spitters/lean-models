/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Basic

/-!
# Morphisms of natural models

A morphism of natural models `CwF.Hom M N` over a functor `F : C → D` maps types and terms
naturally (`ty_sub`, `tm_sub`), commutes with `tp`, and preserves the terminal object and
context extension up to the canonical comparison maps: the comparison
`cmp A = ⟨F (p A), F (q A)⟩ : F (ext Γ A) → ext (F Γ) (F A)` has an inverse `extInv A`. This is
the notion of a morphism of categories with families preserving the structure up to isomorphism
(P. Clairambault and P. Dybjer, *The biequivalence of locally cartesian closed categories and
Martin-Löf type theories*, MSCS 2014, §3: pseudo cwf-morphisms; here with the type and term maps
strictly natural). Identity `CwF.Hom.id` and composition `CwF.Hom.comp`.

The preservation of the formers by a morphism is in `Cwf/HomFormers.lean`.
-/

namespace Cwf

open Cat

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ w₂ w₃

namespace CwF

variable {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}} {E : Cat.{u₃, v₃}}

/-- The data of a morphism of natural models: a functor and natural maps of types and terms
commuting with `tp`. -/
structure PreHom (M : CwF.{u₁, v₁, w₁} C) (N : CwF.{u₂, v₂, w₂} D) where
  /-- The functor on contexts. -/
  F : Functor C D
  /-- The map of types. -/
  ty : {ℓ : Nat} → {Γ : C.Obj} → M.Ty ℓ Γ → N.Ty ℓ (F.obj Γ)
  /-- The map of terms. -/
  tm : {ℓ : Nat} → {Γ : C.Obj} → M.Tm ℓ Γ → N.Tm ℓ (F.obj Γ)
  ty_sub : ∀ {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ),
    ty (M.subTy σ A) = N.subTy (F.map σ) (ty A)
  tm_sub : ∀ {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (t : M.Tm ℓ Γ),
    tm (M.subTm σ t) = N.subTm (F.map σ) (tm t)
  tp_tm : ∀ {ℓ : Nat} {Γ : C.Obj} (t : M.Tm ℓ Γ), N.tp (tm t) = ty (M.tp t)

namespace PreHom

variable {M : CwF.{u₁, v₁, w₁} C} {N : CwF.{u₂, v₂, w₂} D} (G : PreHom M N)

theorem tp_tm_q {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    N.tp (G.tm (M.q A)) = N.subTy (G.F.map (M.p A)) (G.ty A) := by
  rw [G.tp_tm, M.tp_q, G.ty_sub]

/-- **The canonical comparison** `F (ext Γ A) → ext (F Γ) (F A)`. -/
def cmp {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    D.Hom (G.F.obj (M.ext Γ A)) (N.ext (G.F.obj Γ) (G.ty A)) :=
  N.pair (G.F.map (M.p A)) (G.tm (M.q A)) (G.tp_tm_q A)

theorem cmp_p {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    D.comp (G.cmp A) (N.p (G.ty A)) = G.F.map (M.p A) :=
  N.p_pair _ _ _

theorem cmp_q {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    N.subTm (G.cmp A) (N.q (G.ty A)) = G.tm (M.q A) :=
  N.q_pair _ _ _


variable {K : CwF.{u₃, v₃, w₃} E}

/-- The identity. -/
@[reducible] def id (M : CwF.{u₁, v₁, w₁} C) : PreHom M M where
  F := Functor.id C
  ty A := A
  tm t := t
  ty_sub _ _ := rfl
  tm_sub _ _ := rfl
  tp_tm _ := rfl

/-- Composition (`G` first, then `H`). -/
@[reducible] def comp (H : PreHom N K) : PreHom M K where
  F := G.F.comp H.F
  ty A := H.ty (G.ty A)
  tm t := H.tm (G.tm t)
  ty_sub σ A := by
    show H.ty (G.ty (M.subTy σ A)) = K.subTy (H.F.map (G.F.map σ)) (H.ty (G.ty A))
    rw [G.ty_sub, H.ty_sub]
  tm_sub σ t := by
    show H.tm (G.tm (M.subTm σ t)) = K.subTm (H.F.map (G.F.map σ)) (H.tm (G.tm t))
    rw [G.tm_sub, H.tm_sub]
  tp_tm t := by
    show K.tp (H.tm (G.tm t)) = H.ty (G.ty (M.tp t))
    rw [H.tp_tm, G.tp_tm]

/-- The comparison of the identity is the identity. -/
theorem cmp_id {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) : (PreHom.id M).cmp A = C.id (M.ext Γ A) :=
  M.pair_p_q A

/-- **The comparison of a composite** is the composite of the comparisons. -/
theorem cmp_comp (H : PreHom N K) {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    (G.comp H).cmp A = E.comp (H.F.map (G.cmp A)) (H.cmp (G.ty A)) := by
  apply K.hom_ext
  · refine (PreHom.cmp_p _ A).trans ?_
    rw [E.assoc, PreHom.cmp_p, ← H.F.map_comp, PreHom.cmp_p]
  · refine (PreHom.cmp_q _ A).trans ?_
    rw [K.subTm_comp, PreHom.cmp_q, ← H.tm_sub, PreHom.cmp_q]

end PreHom

/-- **A morphism of natural models**: the data of `PreHom`, with the terminal object and context
extension preserved up to the canonical comparison maps. -/
structure Hom (M : CwF.{u₁, v₁, w₁} C) (N : CwF.{u₂, v₂, w₂} D) extends PreHom M N where
  /-- The inverse of the comparison `F 1 → 1`. -/
  oneInv : D.Hom N.one (F.obj M.one)
  oneInv_bang : D.comp oneInv (N.bang (F.obj M.one)) = D.id N.one
  bang_oneInv : D.comp (N.bang (F.obj M.one)) oneInv = D.id (F.obj M.one)
  /-- The inverse of the comparison `F (ext Γ A) → ext (F Γ) (F A)`. -/
  extInv : {ℓ : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) →
    D.Hom (N.ext (F.obj Γ) (ty A)) (F.obj (M.ext Γ A))
  extInv_cmp : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ),
    D.comp (extInv A) (toPreHom.cmp A) = D.id (N.ext (F.obj Γ) (ty A))
  cmp_extInv : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ),
    D.comp (toPreHom.cmp A) (extInv A) = D.id (F.obj (M.ext Γ A))

namespace Hom

variable {M : CwF.{u₁, v₁, w₁} C} {N : CwF.{u₂, v₂, w₂} D} {K : CwF.{u₃, v₃, w₃} E}

/-- The inverse comparison lies over `F Γ`. -/
theorem extInv_p (f : Hom M N) {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    D.comp (f.extInv A) (f.F.map (M.p A)) = N.p (f.ty A) := by
  rw [← f.toPreHom.cmp_p A, ← D.assoc, f.extInv_cmp, D.id_comp]

/-- The inverse comparison sends the generic term to the generic term. -/
theorem extInv_q (f : Hom M N) {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    N.subTm (f.extInv A) (f.tm (M.q A)) = N.q (f.ty A) := by
  rw [← f.toPreHom.cmp_q A, ← N.subTm_comp, f.extInv_cmp, N.subTm_id]

/-- **The identity morphism.** -/
@[reducible] def id (M : CwF.{u₁, v₁, w₁} C) : Hom M M where
  toPreHom := PreHom.id M
  oneInv := C.id M.one
  oneInv_bang := (M.bang_unique _).trans (M.bang_unique _).symm
  bang_oneInv := (M.bang_unique _).trans (M.bang_unique _).symm
  extInv A := C.id (M.ext _ A)
  extInv_cmp A := by
    rw [PreHom.cmp_id, C.id_comp]
  cmp_extInv A := by
    rw [PreHom.cmp_id, C.id_comp]

/-- **Composition** of morphisms (`f` first, then `g`). -/
@[reducible] def comp (f : Hom M N) (g : Hom N K) : Hom M K where
  toPreHom := f.toPreHom.comp g.toPreHom
  oneInv := E.comp g.oneInv (g.F.map f.oneInv)
  oneInv_bang := (K.bang_unique _).trans (K.bang_unique _).symm
  bang_oneInv := by
    show E.comp (K.bang (g.F.obj (f.F.obj M.one))) (E.comp g.oneInv (g.F.map f.oneInv)) =
      E.id (g.F.obj (f.F.obj M.one))
    have h1 : K.bang (g.F.obj (f.F.obj M.one)) =
        E.comp (g.F.map (N.bang (f.F.obj M.one))) (K.bang (g.F.obj N.one)) :=
      (K.bang_unique _).trans (K.bang_unique _).symm
    rw [h1, E.assoc, ← E.assoc (K.bang _) g.oneInv, g.bang_oneInv, E.id_comp, ← g.F.map_comp,
      f.bang_oneInv, g.F.map_id]
  extInv A := E.comp (g.extInv (f.ty A)) (g.F.map (f.extInv A))
  extInv_cmp A := by
    rw [PreHom.cmp_comp, E.assoc, ← E.assoc (g.F.map _) (g.F.map _), ← g.F.map_comp,
      f.extInv_cmp, g.F.map_id, E.id_comp, g.extInv_cmp]
  cmp_extInv A := by
    rw [PreHom.cmp_comp, E.assoc, ← E.assoc (g.toPreHom.cmp _) (g.extInv _), g.cmp_extInv,
      E.id_comp, ← g.F.map_comp, f.cmp_extInv, g.F.map_id]

end Hom

end CwF

end Cwf
