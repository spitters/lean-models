/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.AccProp
import Accessibility.Currying

/-!
# The argument of `Acc.intro` in curried form

The children of a node of the accessibility family are indexed by the pairs of a predecessor `y` and a proof of `R y x`. The
argument of Lean's constructor is the curried function.
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C) (W : M.toCwF.InductiveF M.pi)

variable [M.omega.Total]

variable {ℓ : Nat} {Γ : C.Obj} (α : M.toCwF.Ty ℓ Γ) (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ α))

variable {Δ : C.Obj} (τ : C.Hom Δ (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)))

/-- The domain of the curried argument at `τ`: the index type `α` (the `y`). -/
abbrev argCarrier : M.toCwF.Ty ℓ Δ := M.toCwF.subTy τ (M.carrierOverShape α)

/-- The second domain of the curried argument at `τ`: `r y x`. -/
abbrev argRelation : M.toCwF.Ty 0 (M.toCwF.ext Δ (M.argCarrier α τ)) :=
  M.toCwF.subTy (M.toCwF.wk τ (M.carrierOverShape α)) (M.toCwF.subTy (M.swapVars α) R)

omit [M.omega.Total] in
theorem predecessorTy_sub : M.sig.Sig (M.argCarrier α τ) (M.argRelation α R τ) =
    M.toCwF.subTy τ (M.predecessorTy α R) :=
  (M.sig.subTy_Sig _ _ _).symm

/-- The type of the children at `τ`, over the positions `Σ y, r y x`. -/
abbrev argFamily : M.toCwF.Ty (max 1 (max 0 (max 1 (max ℓ 0))))
    (M.toCwF.ext Δ (M.sig.Sig (M.argCarrier α τ) (M.argRelation α R τ))) :=
  M.toCwF.subTy (M.toCwF.reext (M.predecessorTy_sub α R τ))
    (M.toCwF.subTy (M.toCwF.wk τ (M.predecessorTy α R))
      (M.toCwF.subTy (M.toCwF.childIndexHom α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R)
        (M.tp_predecessorIndex α R)) (M.accFamily W α R)))

/-- **The type of Lean's argument of `Acc.intro`** at `τ`: `Π (y : α), r y x → Acc y`. -/
abbrev curriedArgTy : M.toCwF.Ty (Level.imax ℓ (Level.imax 0 (max 1 (max 0 (max 1 (max ℓ 0)))))) Δ :=
  M.pi.Pi (M.argCarrier α τ) (M.pi.Pi (M.argRelation α R τ)
    (M.toCwF.curryCod M.sig (M.argCarrier α τ) (M.argRelation α R τ) (M.argFamily W α R τ)))

/-- The uncurried children of a curried argument. -/
abbrev uncurriedChildren (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 (max 1 (max 0 (max 1 (max ℓ 0)))))) Δ)
    (hh : M.toCwF.tp h = M.curriedArgTy W α R τ) :=
  M.toCwF.sigUncurry M.sig M.pi (M.argCarrier α τ) (M.argRelation α R τ) (M.argFamily W α R τ) h hh

omit [M.omega.Total] in
theorem tp_uncurriedChildren (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 (max 1 (max 0 (max 1 (max ℓ 0)))))) Δ)
    (hh : M.toCwF.tp h = M.curriedArgTy W α R τ) :
    M.toCwF.tp (M.uncurriedChildren W α R τ h hh) = M.toCwF.subTy τ
      (M.toCwF.childrenTy M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)
        (M.accFamily W α R)) :=
  (M.toCwF.tp_sigUncurry _ _ _ _ _ _ _).trans
    ((M.toCwF.pi_reext M.pi (M.predecessorTy_sub α R τ) _).trans (M.pi.subTy_Pi _ _ _).symm)

/-- **The node of the family of `Acc` at `τ` with Lean's curried argument `h`.** -/
def nodeOfCurried (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 (max 1 (max 0 (max 1 (max ℓ 0)))))) Δ)
    (hh : M.toCwF.tp h = M.curriedArgTy W α R τ) :
    C.Hom Δ (M.toCwF.argCtx M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R)
      (M.tp_predecessorIndex α R) (M.accFamily W α R)) :=
  M.toCwF.pair τ (M.uncurriedChildren W α R τ h hh) (M.tp_uncurriedChildren W α R τ h hh)

/-- **The proof of `Acc.intro x h`** with Lean's curried argument. -/
abbrev introOfCurried (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 (max 1 (max 0 (max 1 (max ℓ 0)))))) Δ)
    (hh : M.toCwF.tp h = M.curriedArgTy W α R τ) :
    C.Hom Δ (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R)) :=
  C.comp (M.nodeOfCurried W α R τ h hh) (M.introHom W α R)

variable {k : Nat} (Pm : M.toCwF.Ty k (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R)))
  (c : M.toCwF.Tm k (M.toCwF.ext (M.toCwF.argCtx M.pi α (M.shapeTy α) (M.predecessorTy α R)
    (M.predecessorIndex α R) (M.tp_predecessorIndex α R) (M.accFamily W α R))
    (M.toCwF.inductionHyps M.pi W α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)
      (M.toCwF.subTy (M.familyToProp W α R) Pm))))
  (hc : M.toCwF.tp c = M.toCwF.subTy (C.comp (M.toCwF.p _)
    (W.supHom α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)))
    (M.toCwF.subTy (M.familyToProp W α R) Pm))

end Model

end

end Cwf
