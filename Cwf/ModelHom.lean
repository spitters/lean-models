/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.HomFormers
import Cwf.Model
import Cwf.Hom2

/-!
# Strict morphisms of models

A strict morphism `Model.Hom M N` is a morphism of the natural models (`CwF.Hom`, which preserves
context extension and the terminal object up to the canonical comparison) that preserves on the nose
the universes and their codes, `Π` and `λ`, `Σ` and its projections, identity types, `False`, and
quotients with their quotient map and `lift`. A type over an extended context is carried across by
the inverse comparison `extInv`, a relation by the comparison `extInv2` of two-variable contexts.
-/

namespace Cwf

open Cat

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ w₂ w₃

namespace Model

variable {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}} {E : Cat.{u₃, v₃}}

/-! ## Strict morphisms -/

/-- **A strict morphism of `Model`s**: a morphism of the natural models preserving universes, `Π`, `Σ`, identity types,
the empty type and quotients on the nose. There is no condition on booleans or on the classifier of `Ω`. -/
structure Hom (M : Model.{u₁, v₁, w₁} C) (N : Model.{u₂, v₂, w₂} D) where
  /-- The morphism of natural models. -/
  toHom : M.toCwF.Hom N.toCwF
  ty_U : ∀ (ℓ : Nat) (Γ : C.Obj), toHom.ty (M.univ.U ℓ Γ) = N.univ.U ℓ (toHom.F.obj Γ)
  tm_code : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.toCwF.Ty ℓ Γ),
    toHom.tm (M.univ.code A) = N.univ.code (toHom.ty A)
  ty_Pi : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.toCwF.Ty ℓ Γ)
    (B : M.toCwF.Ty ℓ' (M.toCwF.ext Γ A)),
    toHom.ty (M.pi.Pi A B) = N.pi.Pi (toHom.ty A) (N.toCwF.subTy (toHom.extInv A) (toHom.ty B))
  tm_lam : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.toCwF.Ty ℓ Γ)
    (b : M.toCwF.Tm ℓ' (M.toCwF.ext Γ A)),
    toHom.tm (M.pi.lam A b) = N.pi.lam (toHom.ty A) (N.toCwF.subTm (toHom.extInv A) (toHom.tm b))
  ty_Sig : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.toCwF.Ty ℓ Γ)
    (B : M.toCwF.Ty ℓ' (M.toCwF.ext Γ A)),
    toHom.ty (M.sig.Sig A B) =
      N.sig.Sig (toHom.ty A) (N.toCwF.subTy (toHom.extInv A) (toHom.ty B))
  tm_fst : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.toCwF.Ty ℓ Γ)
    (B : M.toCwF.Ty ℓ' (M.toCwF.ext Γ A)) (s : M.toCwF.Tm (max 1 (max ℓ ℓ')) Γ)
    (hs : M.toCwF.tp s = M.sig.Sig A B)
    (hs' : N.toCwF.tp (toHom.tm s) =
      N.sig.Sig (toHom.ty A) (N.toCwF.subTy (toHom.extInv A) (toHom.ty B))),
    toHom.tm (M.sig.fst A B s hs) =
      N.sig.fst (toHom.ty A) (N.toCwF.subTy (toHom.extInv A) (toHom.ty B)) (toHom.tm s) hs'
  tm_snd : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.toCwF.Ty ℓ Γ)
    (B : M.toCwF.Ty ℓ' (M.toCwF.ext Γ A)) (s : M.toCwF.Tm (max 1 (max ℓ ℓ')) Γ)
    (hs : M.toCwF.tp s = M.sig.Sig A B)
    (hs' : N.toCwF.tp (toHom.tm s) =
      N.sig.Sig (toHom.ty A) (N.toCwF.subTy (toHom.extInv A) (toHom.ty B))),
    toHom.tm (M.sig.snd A B s hs) =
      N.sig.snd (toHom.ty A) (N.toCwF.subTy (toHom.extInv A) (toHom.ty B)) (toHom.tm s) hs'
  ty_Id : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.toCwF.Ty ℓ Γ) (a b : M.toCwF.Tm ℓ Γ),
    toHom.ty (M.id.Id A a b) = N.id.Id (toHom.ty A) (toHom.tm a) (toHom.tm b)
  ty_Empty : ∀ Γ : C.Obj, toHom.ty (M.empty.Empty Γ) = N.empty.Empty (toHom.F.obj Γ)
  ty_Quot : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.toCwF.Ty ℓ Γ) (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ A)),
    toHom.ty (M.quot.Quot A R) =
      N.quot.Quot (toHom.ty A) (N.toCwF.subTy (toHom.extInv2 A) (toHom.ty R))
  /-- The quotient map is preserved (through the comparisons). -/
  map_mkHom : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.toCwF.Ty ℓ Γ) (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ A)),
    D.comp (toHom.extInv A) (toHom.F.map (M.quot.mkHom A R)) =
      D.comp (N.quot.mkHom (toHom.ty A) (N.toCwF.subTy (toHom.extInv2 A) (toHom.ty R)))
        (D.comp (N.toCwF.reext (ty_Quot A R).symm) (toHom.extInv (M.quot.Quot A R)))
  /-- `Quot.lift` is preserved (through the comparisons). -/
  map_lift : ∀ {ℓ k : Nat} {Γ : C.Obj} (A : M.toCwF.Ty ℓ Γ) (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ A))
    (X : M.toCwF.Ty k Γ) (g : M.toCwF.Tm k (M.toCwF.ext Γ A))
    (hg : M.toCwF.tp g = M.toCwF.subTy (M.toCwF.p A) X)
    (hr : M.toCwF.subTm (C.comp (M.toCwF.p R) (M.toCwF.proj1 A)) g =
      M.toCwF.subTm (C.comp (M.toCwF.p R) (M.toCwF.proj2 A)) g)
    (hg' : N.toCwF.tp (N.toCwF.subTm (toHom.extInv A) (toHom.tm g)) =
      N.toCwF.subTy (N.toCwF.p (toHom.ty A)) (toHom.ty X)),
    N.toCwF.subTm (D.comp (N.toCwF.reext (ty_Quot A R).symm) (toHom.extInv (M.quot.Quot A R)))
        (toHom.tm (M.quot.lift A R X g hg hr)) =
      N.quot.lift (toHom.ty A) (N.toCwF.subTy (toHom.extInv2 A) (toHom.ty R)) (toHom.ty X)
        (N.toCwF.subTm (toHom.extInv A) (toHom.tm g)) hg' (toHom.resp_map A R g hr)

end Model

end Cwf
