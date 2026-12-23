/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PropositionSheaf
import Sheaf.Universe

/-!
# The small sheaves as a natural model

The universe of small sheaves (`Sheaf.Universe`), the sheafification of the codes with descent data, together with its
decoding is a level of a natural model (`levelModel`): the types are the glued codes, the terms are the pairs of a glued code
and an element of its decoding. This is the stack of T. Coquand, B. Mannaa and F. Ruch, *Stack semantics of type theory*
(2017).
-/

set_option autoImplicit false

namespace SheafModel

universe u c

open Sheaf

/-! ## Types over the terminal context as setoid presheaves -/

section Adapter

variable {K : BasePreorder.{u}}

/-- A type over the terminal context, as a setoid presheaf. -/
def setoidPresheafOf (A : Ty (unit K)) : SetoidPresheaf.{u, u} K where
  V p := A.V p ⟨⟩
  R {_ _} h x y := A.R (h := h) (γ := ⟨⟩) (γ' := ⟨⟩) trivial x y
  R_refl p x := A.R_refl p ⟨⟩ x
  R_symm e := A.R_symm e
  R_trans e e' := A.R_trans e e'
  res {_ _} h x := A.res (h := h) (γ := ⟨⟩) (γ' := ⟨⟩) trivial x
  res_R {_ _} h x := A.res_R (h := h) (γ := ⟨⟩) (γ' := ⟨⟩) trivial x
  R_func e e' := A.R_func e e'

variable [Topology K]

/-- The sheaf condition of a type over the terminal context, for its setoid presheaf. -/
def Ty.IsSheaf.toSetoidPresheaf {A : Ty (unit K)} (hA : A.IsSheaf) : (setoidPresheafOf A).IsSheaf where
  separated p S hS a b H := hA.separated p ⟨⟩ S hS a b (fun q h hq _ _ _ _ ra rb =>
    A.R_trans (A.R_trans (A.R_func ra (A.res_R (h := h) (γ := ⟨⟩) (γ' := ⟨⟩) trivial a))
      (H q h hq)) (A.R_func (A.res_R (h := h) (γ := ⟨⟩) (γ' := ⟨⟩) trivial b) rb))
  glue p C x hx := hA.glue p ⟨⟩ C (fun q h m _ _ => x q h m)
    (fun q s h h' m m' _ _ _ _ => hx q s h h' m m')
  glue_amalg p C x hx q h m :=
    hA.glue_amalg p ⟨⟩ C (fun q h m _ _ => x q h m)
      (fun q s h h' m m' _ _ _ _ => hx q s h h' m m') q h m ⟨⟩ trivial

end Adapter

/-! ## The universe of glued sheaf codes as a natural model -/

section Level

variable {K : BasePreorder.{u + 1}} [Topology K]

/-- The generic decoding of a glued code, over the context of a glued code: the sheafification
of the generic decoding of codes with descent data (`ElSheaf T` is its instance at `T`). -/
noncomputable abbrev elGluedCode (K : BasePreorder.{u + 1}) [Topology K] : Ty (ext (unit K) (Ty.sheafUniverse (unit K))) :=
  Ty.sheafDep (ElGeneric (unit K))

/-- The glued codes. -/
noncomputable abbrev levelTy (K : BasePreorder.{u + 1}) [Topology K] : SetoidPresheaf.{u + 1, u + 1} K :=
  setoidPresheafOf (Ty.sheafUniverse (unit K))

/-- A glued code with an element of its decoding. -/
noncomputable abbrev levelTm (K : BasePreorder.{u + 1}) [Topology K] : SetoidPresheaf.{u + 1, u + 1} K :=
  setoidPresheafOf (Ty.sigma (Ty.sheafUniverse (unit K)) (elGluedCode K))

/-- The type of an element: its glued code. -/
noncomputable def levelTp (K : BasePreorder.{u + 1}) [Topology K] : SetoidPresheaf.Hom (levelTm K) (levelTy K) where
  map _ x := x.1
  rel e := e.fst

/-- **The universe of glued sheaf codes with its decoding is a natural model** (one level of the
sheaf model, in `Type (u + 1)`). -/
noncomputable def levelModel : NaturalModel.{u + 1, u + 1, c} K where
  Ty := levelTy K
  Tm := levelTm K
  tp := levelTp K
  ty_sheaf := Ty.IsSheaf.toSetoidPresheaf Ty.IsSheaf.sheafUniverse
  tm_sheaf := Ty.IsSheaf.toSetoidPresheaf (Ty.IsSheaf.sigma Ty.IsSheaf.sheafUniverse (Ty.IsSheaf.sheafDep _))
  ext A := ContextExtension.canonical (levelTp K) A

end Level

end SheafModel
