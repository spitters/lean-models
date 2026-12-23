/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.Family
import Accessibility.Subsingleton

/-!
# Accessibility as a proposition

The accessibility family has at most one element at every index (`isSubsingleton_accFamily`). If the classifier is total, a
proposition `accProp` classifies it. The two are isomorphic over `α`, so that the recursor of the family is a recursor of the
proposition into every level (`accPropRec`).
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C) (W : M.toCwF.InductiveF M.pi)

variable [M.omega.Total]

variable {ℓ : Nat} {Γ : C.Obj} (α : M.toCwF.Ty ℓ Γ) (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ α))

omit [M.omega.Total] in
/-- The family of `Acc` is a subsingleton. -/
theorem isSubsingleton_accFamily : M.toCwF.IsSubsingleton (M.accFamily W α R) :=
  M.isSubsingleton_inductive W α (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)
    (M.omega.isSubsingleton_prop _)

/-- **`Acc r x : Prop`**: the proposition classifying the family of `Acc`. -/
abbrev accProp : M.toCwF.Ty 0 (M.toCwF.ext Γ α) :=
  M.omega.classify (M.accFamily W α R) (M.isSubsingleton_accFamily W α R) (M.omega.noContent_of_total _)

/-- From the family to the proposition. -/
abbrev familyToProp : C.Hom (M.toCwF.ext (M.toCwF.ext Γ α) (M.accFamily W α R))
    (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R)) :=
  M.toCwF.pair (M.toCwF.p (M.accFamily W α R)) (M.omega.classifyIn _ _ (M.omega.noContent_of_total _)) (M.omega.tp_classifyIn _ _ (M.omega.noContent_of_total _))

/-- From the proposition to the family. -/
abbrev propToFamily : C.Hom (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R))
    (M.toCwF.ext (M.toCwF.ext Γ α) (M.accFamily W α R)) :=
  M.toCwF.pair (M.toCwF.p (M.accProp W α R)) (M.omega.classifyOut _ _ (M.omega.noContent_of_total _))
    (M.omega.tp_classifyOut _ _ (M.omega.noContent_of_total _))

theorem propToFamily_familyToProp :
    C.comp (M.propToFamily W α R) (M.familyToProp W α R) =
      C.id (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R)) := by
  apply M.toCwF.hom_ext
  · rw [C.assoc, M.toCwF.p_pair, M.toCwF.p_pair, C.id_comp]
  · rw [M.toCwF.subTm_comp, M.toCwF.q_pair, M.toCwF.subTm_id]
    refine M.omega.prop_irrel _ _ ?_
    rw [M.toCwF.tp_subTm, M.omega.tp_classifyIn, ← M.toCwF.subTy_comp, M.toCwF.p_pair,
      M.toCwF.tp_q]

/-- **The proof of `Acc.intro x h`**: the classified node, over the argument context. -/
abbrev introHom := C.comp (W.supHom α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R)
  (M.tp_predecessorIndex α R)) (M.familyToProp W α R)

variable {k : Nat} (Pm : M.toCwF.Ty k (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R)))
  (c : M.toCwF.Tm k (M.toCwF.ext (M.toCwF.argCtx M.pi α (M.shapeTy α) (M.predecessorTy α R)
    (M.predecessorIndex α R) (M.tp_predecessorIndex α R) (M.accFamily W α R))
    (M.toCwF.inductionHyps M.pi W α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)
      (M.toCwF.subTy (M.familyToProp W α R) Pm))))
  (hc : M.toCwF.tp c = M.toCwF.subTy (C.comp (M.toCwF.p _)
    (W.supHom α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)))
    (M.toCwF.subTy (M.familyToProp W α R) Pm))

/-- **`Acc.rec`**: the large elimination of the proposition `Acc`, into the motive `Pm` over
`(x : α) (h : Acc r x)`. -/
def accPropRec : M.toCwF.Tm k (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R)) :=
  M.toCwF.subTm (M.propToFamily W α R) (M.accFamilyRec W α R (M.toCwF.subTy (M.familyToProp W α R) Pm) c hc)

theorem tp_accPropRec : M.toCwF.tp (M.accPropRec W α R Pm c hc) = Pm := by
  rw [accPropRec, M.toCwF.tp_subTm, M.tp_accFamilyRec, ← M.toCwF.subTy_comp, M.propToFamily_familyToProp,
    M.toCwF.subTy_id]

end Model

end

end Cwf
