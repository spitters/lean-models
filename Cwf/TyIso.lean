/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Hom2

/-!
# Isomorphisms of types, and their transport along morphisms of natural models

* `CwF.TyIso X Y`: an isomorphism of the context extensions of two types over their context.
  `ofEq`, `refl`, `symm`, `trans`, and `map`: an isomorphism is carried along a morphism of
  natural models, conjugated by the comparison isomorphisms.
* A subsingleton without computational content is isomorphic to its classifying proposition
  (`OmegaF.isoClassify`), so every morphism to a natural model with `Ω` sends it to a subsingleton
  (`Hom.isSubsingleton_ty`).
-/

namespace Cwf

open Cat

universe u₁ v₁ u₂ v₂ w₁ w₂

namespace CwF

section Iso

variable {D : Cat.{u₂, v₂}} (N : CwF.{u₂, v₂, w₂} D)

/-! ## Isomorphisms of types -/

/-- **An isomorphism of types over `Δ`**: an isomorphism of their context extensions over
`Δ`. -/
structure TyIso {ℓ ℓ' : Nat} {Δ : D.Obj} (X : N.Ty ℓ Δ) (Y : N.Ty ℓ' Δ) where
  /-- The forward map. -/
  fwd : D.Hom (N.ext Δ X) (N.ext Δ Y)
  /-- The backward map. -/
  bwd : D.Hom (N.ext Δ Y) (N.ext Δ X)
  fwd_p : D.comp fwd (N.p Y) = N.p X
  bwd_p : D.comp bwd (N.p X) = N.p Y
  fwd_bwd : D.comp fwd bwd = D.id (N.ext Δ X)
  bwd_fwd : D.comp bwd fwd = D.id (N.ext Δ Y)

namespace TyIso

variable {N}

/-- The isomorphism between equal types. -/
def ofEq {ℓ : Nat} {Δ : D.Obj} {X Y : N.Ty ℓ Δ} (h : X = Y) : N.TyIso X Y where
  fwd := N.reext h
  bwd := N.reext h.symm
  fwd_p := N.reext_p h
  bwd_p := N.reext_p h.symm
  fwd_bwd := by subst h; rw [N.reext_rfl, D.id_comp]
  bwd_fwd := by subst h; rw [N.reext_rfl, D.id_comp]

/-- The identity isomorphism. -/
def refl {ℓ : Nat} {Δ : D.Obj} (X : N.Ty ℓ Δ) : N.TyIso X X := ofEq rfl

/-- The inverse isomorphism. -/
def symm {ℓ ℓ' : Nat} {Δ : D.Obj} {X : N.Ty ℓ Δ} {Y : N.Ty ℓ' Δ} (i : N.TyIso X Y) :
    N.TyIso Y X where
  fwd := i.bwd
  bwd := i.fwd
  fwd_p := i.bwd_p
  bwd_p := i.fwd_p
  fwd_bwd := i.bwd_fwd
  bwd_fwd := i.fwd_bwd

/-- The composite isomorphism. -/
def trans {ℓ ℓ' ℓ'' : Nat} {Δ : D.Obj} {X : N.Ty ℓ Δ} {Y : N.Ty ℓ' Δ} {Z : N.Ty ℓ'' Δ}
    (i : N.TyIso X Y) (j : N.TyIso Y Z) : N.TyIso X Z where
  fwd := D.comp i.fwd j.fwd
  bwd := D.comp j.bwd i.bwd
  fwd_p := by rw [D.assoc, j.fwd_p, i.fwd_p]
  bwd_p := by rw [D.assoc, i.bwd_p, j.bwd_p]
  fwd_bwd := by rw [D.assoc, ← D.assoc j.fwd, j.fwd_bwd, D.id_comp, i.fwd_bwd]
  bwd_fwd := by rw [D.assoc, ← D.assoc i.bwd, i.bwd_fwd, D.id_comp, j.bwd_fwd]

variable {C : Cat.{u₁, v₁}} {M : CwF.{u₁, v₁, w₁} C}

/-- **An isomorphism of types is carried along a morphism of natural models**, conjugated by
the comparison isomorphisms. -/
def map (f : M.Hom N) {ℓ ℓ' : Nat} {Γ : C.Obj} {X : M.Ty ℓ Γ} {Y : M.Ty ℓ' Γ}
    (i : M.TyIso X Y) : N.TyIso (f.ty X) (f.ty Y) where
  fwd := D.comp (f.extInv X) (D.comp (f.F.map i.fwd) (f.toPreHom.cmp Y))
  bwd := D.comp (f.extInv Y) (D.comp (f.F.map i.bwd) (f.toPreHom.cmp X))
  fwd_p := by
    rw [D.assoc, D.assoc, PreHom.cmp_p, ← f.F.map_comp, i.fwd_p, Hom.extInv_p]
  bwd_p := by
    rw [D.assoc, D.assoc, PreHom.cmp_p, ← f.F.map_comp, i.bwd_p, Hom.extInv_p]
  fwd_bwd := by
    rw [D.assoc, D.assoc, ← D.assoc (f.toPreHom.cmp Y), f.cmp_extInv, D.id_comp,
      ← D.assoc (f.F.map i.fwd), ← f.F.map_comp, i.fwd_bwd, f.F.map_id, D.id_comp,
      f.extInv_cmp]
  bwd_fwd := by
    rw [D.assoc, D.assoc, ← D.assoc (f.toPreHom.cmp X), f.cmp_extInv, D.id_comp,
      ← D.assoc (f.F.map i.bwd), ← f.F.map_comp, i.bwd_fwd, f.F.map_id, D.id_comp,
      f.extInv_cmp]

end TyIso

end Iso

/-! ## Subsingletons and the classifier -/

variable {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}} {M : CwF.{u₁, v₁, w₁} C}

theorem TyIso.tp_fwdTm {ℓ ℓ' : Nat} {Δ : C.Obj} {X : M.Ty ℓ Δ} {Y : M.Ty ℓ' Δ}
    (i : M.TyIso X Y) : M.tp (M.subTm i.fwd (M.q Y)) = M.subTy (M.p X) Y := by
  rw [M.tp_subTm_q, i.fwd_p]

/-- Subsingletons are invariant under isomorphism of types. -/
theorem TyIso.isSubsingleton {ℓ ℓ' : Nat} {Δ : C.Obj} {X : M.Ty ℓ Δ} {Y : M.Ty ℓ' Δ}
    (i : M.TyIso X Y) (hY : M.IsSubsingleton Y) : M.IsSubsingleton X := by
  intro Θ σ s t hs ht
  have key : C.comp (M.pair σ s hs) i.fwd = C.comp (M.pair σ t ht) i.fwd := by
    apply M.hom_ext
    · rw [C.assoc, i.fwd_p, M.p_pair, C.assoc, i.fwd_p, M.p_pair]
    · apply hY σ
      · rw [M.tp_subTm_q, C.assoc, i.fwd_p, M.p_pair]
      · rw [M.tp_subTm_q, C.assoc, i.fwd_p, M.p_pair]
  have e : M.pair σ s hs = M.pair σ t ht := by
    rw [← C.comp_id (M.pair σ s hs), ← i.fwd_bwd, ← C.assoc, key, C.assoc, i.fwd_bwd, C.comp_id]
  have := congrArg (fun τ => M.subTm τ (M.q X)) e
  simpa only [M.q_pair] using this

/-- **A subsingleton without computational content is isomorphic to its classifying
proposition.** -/
def OmegaF.isoClassify (O : M.OmegaF) {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ)
    (h : M.IsSubsingleton A) (hI : O.NoContent A) : M.TyIso A (O.classify A h hI) where
  fwd := M.pair (M.p A) (O.classifyIn A h hI) (O.tp_classifyIn A h hI)
  bwd := M.pair (M.p _) (O.classifyOut A h hI) (O.tp_classifyOut A h hI)
  fwd_p := M.p_pair _ _ _
  bwd_p := M.p_pair _ _ _
  fwd_bwd := by
    apply M.hom_ext
    · rw [C.assoc, M.p_pair, M.p_pair, C.id_comp]
    · rw [M.subTm_id]
      apply h (M.p A)
      · rw [M.tp_subTm_q, C.assoc, M.p_pair, M.p_pair]
      · exact M.tp_q A
  bwd_fwd := by
    apply M.hom_ext
    · rw [C.assoc, M.p_pair, M.p_pair, C.id_comp]
    · rw [M.subTm_id]
      apply O.prop_irrel
      rw [M.tp_subTm_q, C.assoc, M.p_pair, M.p_pair, M.tp_q]

variable {N : CwF.{u₂, v₂, w₂} D}

/-- **A morphism of natural models sends subsingletons without computational content to
subsingletons**, when both have `Ω`: the image of such a subsingleton is isomorphic to the image
of its classifying proposition. -/
theorem Hom.isSubsingleton_ty (f : M.Hom N) (OM : M.OmegaF) (ON : N.OmegaF) {ℓ : Nat}
    {Γ : C.Obj} (A : M.Ty ℓ Γ) (h : M.IsSubsingleton A) (hI : OM.NoContent A) :
    N.IsSubsingleton (f.ty A) :=
  (TyIso.map f (OM.isoClassify A h hI)).isSubsingleton (ON.isSubsingleton_prop _)

end CwF

end Cwf
