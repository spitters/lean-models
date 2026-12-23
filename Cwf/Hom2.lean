/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Hom
import Cwf.Quot

/-!
# The comparison of two-variable contexts

A relation on a type `A` lives over the context of two variables `ext2 Γ A` (`Cwf/Quot.lean`). For
a morphism of natural models `f` over a functor `F`, the canonical comparison
`cmp2 f A : F (ext2 Γ A) → ext2 (F Γ) (F A)` is an isomorphism with inverse `extInv2 f A`
(`extInv2_cmp2`, `cmp2_extInv2`); `extInv2` of the identity is the identity (`extInv2_id`) and
`extInv2` of a composite is the composite (`extInv2_comp`). This is what the preservation of
quotients by morphisms needs.
-/

namespace Cwf

open Cat

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ w₂ w₃

namespace CwF

variable {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}} {E : Cat.{u₃, v₃}}
  {M : CwF.{u₁, v₁, w₁} C} {N : CwF.{u₂, v₂, w₂} D} {K : CwF.{u₃, v₃, w₃} E}

/-- Weakening along the identity is the identity, up to the equation `X = X[id]`. -/
theorem reext_wk_id {ℓ : Nat} {Γ : C.Obj} (X : M.Ty ℓ Γ) :
    C.comp (M.reext (M.subTy_id X).symm) (M.wk (C.id Γ) X) = C.id (M.ext Γ X) := by
  apply M.hom_ext
  · rw [C.assoc, M.wk_p, ← C.assoc, M.reext_p, C.comp_id, C.id_comp]
  · rw [M.subTm_comp, M.wk_q, M.reext_q, M.subTm_id]

namespace Hom

variable (f : M.Hom N)

theorem wkSelf_ty {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    N.wkSelf (f.ty A) = N.subTy (f.extInv A) (f.ty (M.wkSelf A)) := by
  rw [CwF.wkSelf, CwF.wkSelf, f.ty_sub, ← N.subTy_comp, Hom.extInv_p]

/-- **The inverse comparison of two-variable contexts.** -/
def extInv2 {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    D.Hom (N.ext2 (f.F.obj Γ) (f.ty A)) (f.F.obj (M.ext2 Γ A)) :=
  D.comp (N.reext (f.wkSelf_ty A)) (D.comp (N.wk (f.extInv A) (f.ty (M.wkSelf A))) (f.extInv (M.wkSelf A)))

theorem tp_tm_q_wkSelf {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    N.tp (f.tm (M.q (M.wkSelf A))) =
      N.subTy (D.comp (f.F.map (M.p (M.wkSelf A))) (f.toPreHom.cmp A)) (N.wkSelf (f.ty A)) := by
  rw [f.tp_tm, M.tp_q, f.ty_sub, CwF.wkSelf, f.ty_sub, CwF.wkSelf, ← N.subTy_comp, ← N.subTy_comp,
    D.assoc, PreHom.cmp_p]

/-- **The comparison of two-variable contexts.** -/
def cmp2 {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    D.Hom (f.F.obj (M.ext2 Γ A)) (N.ext2 (f.F.obj Γ) (f.ty A)) :=
  N.pair (D.comp (f.F.map (M.p (M.wkSelf A))) (f.toPreHom.cmp A)) (f.tm (M.q (M.wkSelf A)))
    (f.tp_tm_q_wkSelf A)

theorem cmp2_p {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    D.comp (f.cmp2 A) (N.p (N.wkSelf (f.ty A))) =
      D.comp (f.F.map (M.p (M.wkSelf A))) (f.toPreHom.cmp A) :=
  N.p_pair _ _ _

theorem cmp2_q {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    N.subTm (f.cmp2 A) (N.q (N.wkSelf (f.ty A))) = f.tm (M.q (M.wkSelf A)) :=
  N.q_pair _ _ _

theorem extInv2_p {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    D.comp (f.extInv2 A) (f.F.map (M.p (M.wkSelf A))) =
      D.comp (N.p (N.wkSelf (f.ty A))) (f.extInv A) := by
  rw [extInv2, D.assoc, D.assoc, Hom.extInv_p, N.wk_p, ← D.assoc, N.reext_p]

theorem extInv2_q {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    N.subTm (f.extInv2 A) (f.tm (M.q (M.wkSelf A))) = N.q (N.wkSelf (f.ty A)) := by
  rw [extInv2, N.subTm_comp, N.subTm_comp, Hom.extInv_q, N.wk_q, N.reext_q]

/-- `extInv2` is a left inverse of `cmp2`. -/
theorem extInv2_cmp2 {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    D.comp (f.extInv2 A) (f.cmp2 A) = D.id (N.ext2 (f.F.obj Γ) (f.ty A)) := by
  apply N.hom_ext
  · rw [D.assoc, cmp2, N.p_pair, ← D.assoc, extInv2_p, D.assoc, f.extInv_cmp, D.comp_id,
      D.id_comp]
  · rw [N.subTm_comp, cmp2, N.q_pair, extInv2_q, N.subTm_id]

/-- `extInv2` is a right inverse of `cmp2`. -/
theorem cmp2_extInv2 {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    D.comp (f.cmp2 A) (f.extInv2 A) = D.id (f.F.obj (M.ext2 Γ A)) := by
  have key : D.comp (D.comp (f.cmp2 A) (f.extInv2 A)) (f.toPreHom.cmp (M.wkSelf A)) =
      f.toPreHom.cmp (M.wkSelf A) := by
    apply N.hom_ext
    · rw [D.assoc, PreHom.cmp_p, D.assoc, extInv2_p, ← D.assoc, cmp2, N.p_pair, D.assoc,
        f.cmp_extInv, D.comp_id]
    · rw [N.subTm_comp, N.subTm_comp, PreHom.cmp_q, extInv2_q, cmp2, N.q_pair]
  calc D.comp (f.cmp2 A) (f.extInv2 A)
      = D.comp (D.comp (D.comp (f.cmp2 A) (f.extInv2 A)) (f.toPreHom.cmp (M.wkSelf A)))
          (f.extInv (M.wkSelf A)) := by rw [D.assoc, f.cmp_extInv, D.comp_id]
    _ = D.id _ := by rw [key, f.cmp_extInv]

/-- A left inverse and a right inverse of the same morphism are equal. -/
theorem inv_unique {X Y : D.Obj} {a b : D.Hom X Y} {c : D.Hom Y X} (ha : D.comp a c = D.id X)
    (hc : D.comp c b = D.id Y) : a = b := by
  rw [← D.comp_id a, ← hc, ← D.assoc, ha, D.id_comp]

/-- `extInv2` of the identity is the identity. -/
theorem extInv2_id {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    (Hom.id M).extInv2 A = C.id (M.ext2 Γ A) := by
  show C.comp (M.reext _) (C.comp (M.wk (C.id (M.ext Γ A)) (M.wkSelf A)) (C.id _)) = _
  rw [C.comp_id]
  exact reext_wk_id (M.wkSelf A)

/-- The comparison of a composite is the composite of the comparisons. -/
theorem cmp2_comp (g : N.Hom K) {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    (f.comp g).cmp2 A = E.comp (g.F.map (f.cmp2 A)) (g.cmp2 (f.ty A)) := by
  apply K.hom_ext
  · refine (K.p_pair _ _ _).trans ?_
    rw [E.assoc, g.cmp2_p, ← E.assoc, ← g.F.map_comp, f.cmp2_p, g.F.map_comp, E.assoc,
      ← PreHom.cmp_comp]
  · refine (K.q_pair _ _ _).trans ?_
    rw [K.subTm_comp, g.cmp2_q, ← g.tm_sub, f.cmp2_q]

/-- **`extInv2` of a composite is the composite.** -/
theorem extInv2_comp (g : N.Hom K) {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    (f.comp g).extInv2 A = E.comp (g.extInv2 (f.ty A)) (g.F.map (f.extInv2 A)) := by
  apply inv_unique ((f.comp g).extInv2_cmp2 A)
  rw [cmp2_comp, E.assoc, ← E.assoc (g.cmp2 _), g.cmp2_extInv2, E.id_comp, ← g.F.map_comp,
    f.cmp2_extInv2, g.F.map_id]

end Hom

end CwF

end Cwf
