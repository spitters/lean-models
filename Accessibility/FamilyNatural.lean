/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.GenericContext
import Accessibility.ChildIndex
import Accessibility.Weakening
import Accessibility.Classifier

/-!
# The accessibility family is natural in the context

The shapes, the positions and the index of a child are stable under substitution, and so are the family (`accFamily_sub`) and
the proposition (`accProp_sub`).
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C)

/-- `Σ` over equal domains. -/
theorem sig_reext (S : M.SigF) {ℓ₀ ℓ₁ : Nat} {Δ : C.Obj} {D D' : M.Ty ℓ₀ Δ} (e : D' = D)
    (E : M.Ty ℓ₁ (M.ext Δ D)) : S.Sig D' (M.subTy (M.reext e) E) = S.Sig D E := by
  subst e
  rw [M.reext_rfl, M.subTy_id]

/-- **The indexed W-type former at equal data.** -/
theorem InductiveF.W_heq {P : M.PiF Level.imax} (W : M.InductiveF P) {ℓI ℓA ℓB : Nat} {Γ : C.Obj} {I : M.Ty ℓI Γ}
    {A A' : M.Ty ℓA (M.ext Γ I)} {B : M.Ty ℓB (M.ext (M.ext Γ I) A)}
    {B' : M.Ty ℓB (M.ext (M.ext Γ I) A')} {src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B)}
    {src' : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A') B')}
    (h : M.tp src = M.subTy (M.positionProj I A B) I) (h' : M.tp src' = M.subTy (M.positionProj I A' B') I)
    (eA : A = A') (eB : HEq B B') (es : HEq src src') : W.W I A B src h = W.W I A' B' src' h' := by
  subst eA
  cases eB
  cases es
  rfl

/-- A term carried along the weakening of `reext` is heterogeneously equal to itself. -/
theorem heq_subTm_wk_reext_self {ℓ k j : Nat} {Γ : C.Obj} {X Y : M.Ty ℓ Γ} (e : X = Y)
    (B : M.Ty k (M.ext Γ Y)) (t : M.Tm j (M.ext (M.ext Γ Y) B)) :
    HEq (M.subTm (M.wk (M.reext e) B) t) t := by
  subst e
  have : ∀ ρ : C.Hom (M.ext Γ X) (M.ext Γ X), ρ = C.id _ → HEq (M.subTm (M.wk ρ B) t) t := by
    intro ρ hρ
    subst hρ
    rw [M.wk_id_eq]
    exact M.heq_subTm_reext _ _
  exact this _ (M.reext_rfl X)

/-- The first projection at equal data. -/
theorem SigF.fst_heq (S : M.SigF) {ℓ ℓ' : Nat} {Γ : C.Obj} {A A' : M.Ty ℓ Γ}
    {B : M.Ty ℓ' (M.ext Γ A)} {B' : M.Ty ℓ' (M.ext Γ A')} {s s' : M.Tm (max 1 (max ℓ ℓ')) Γ}
    (hs : M.tp s = S.Sig A B) (hs' : M.tp s' = S.Sig A' B') (eA : A = A') (eB : HEq B B')
    (es : s = s') : S.fst A B s hs = S.fst A' B' s' hs' := by
  subst eA
  cases eB
  subst es
  rfl

end CwF

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C)

variable {ℓ : Nat} {Γ : C.Obj} (α : M.toCwF.Ty ℓ Γ) (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ α))

variable {Δ : C.Obj} (σ : C.Hom Δ Γ)

theorem shapeTy_sub : M.toCwF.subTy (M.toCwF.wk σ α) (M.shapeTy α) =
    M.shapeTy (M.toCwF.subTy σ α) :=
  M.trueTy_sub _

/-- `σ` extended by `α` and the shapes. -/
abbrev baseChange₁ : C.Hom (M.toCwF.ext (M.toCwF.ext Δ (M.toCwF.subTy σ α))
    (M.shapeTy (M.toCwF.subTy σ α))) (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)) :=
  C.comp (M.toCwF.reext (M.shapeTy_sub α σ).symm) (M.toCwF.wk (M.toCwF.wk σ α) (M.shapeTy α))

theorem baseChange₁_p : C.comp (M.baseChange₁ α σ) (C.comp (M.toCwF.p (M.shapeTy α)) (M.toCwF.p α)) =
    C.comp (M.toCwF.p (M.shapeTy (M.toCwF.subTy σ α)))
      (C.comp (M.toCwF.p (M.toCwF.subTy σ α)) σ) := by
  simp only [baseChange₁, C.assoc, CwF.wk_p_assoc, CwF.reext_p_assoc, M.toCwF.wk_p]

/-- **The index type over the shapes is natural.** -/
theorem carrierOverShape_sub : M.carrierOverShape (M.toCwF.subTy σ α) =
    M.toCwF.subTy (M.baseChange₁ α σ) (M.carrierOverShape α) := by
  rw [carrierOverShape, carrierOverShape, ← M.toCwF.subTy_comp, ← M.toCwF.subTy_comp, M.baseChange₁_p, C.assoc]

/-- `σ` extended by `α` and its square. -/
abbrev baseChange₂ : C.Hom (M.toCwF.ext2 Δ (M.toCwF.subTy σ α)) (M.toCwF.ext2 Γ α) :=
  C.comp (M.toCwF.reext (M.subTy_wk_wkSelf σ α).symm) (M.toCwF.wk (M.toCwF.wk σ α) (M.toCwF.wkSelf α))

/-- The relation along `σ`. -/
abbrev relationAlong : M.toCwF.Ty 0 (M.toCwF.ext2 Δ (M.toCwF.subTy σ α)) :=
  M.toCwF.subTy (M.baseChange₂ α σ) R

/-- `σ` extended by `α`, the shapes and the index type. -/
abbrev baseChange₃ : C.Hom (M.toCwF.ext (M.toCwF.ext (M.toCwF.ext Δ (M.toCwF.subTy σ α))
    (M.shapeTy (M.toCwF.subTy σ α))) (M.carrierOverShape (M.toCwF.subTy σ α)))
    (M.toCwF.ext (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)) (M.carrierOverShape α)) :=
  C.comp (M.toCwF.reext (M.carrierOverShape_sub α σ)) (M.toCwF.wk (M.baseChange₁ α σ) (M.carrierOverShape α))

theorem swapVars_c1 : C.comp (M.swapVars α) (C.comp (M.toCwF.p (M.toCwF.wkSelf α)) (M.toCwF.p α)) =
    C.comp (M.toCwF.p (M.carrierOverShape α)) (C.comp (M.toCwF.p (M.shapeTy α)) (M.toCwF.p α)) := by
  rw [swapVars, ← C.assoc, M.toCwF.p_pair, M.toCwF.p_pair]

theorem swapVars_c1h {Θ : C.Obj} (h : C.Hom Γ Θ) :
    C.comp (M.swapVars α) (C.comp (M.toCwF.p (M.toCwF.wkSelf α)) (C.comp (M.toCwF.p α) h)) =
      C.comp (M.toCwF.p (M.carrierOverShape α)) (C.comp (M.toCwF.p (M.shapeTy α)) (C.comp (M.toCwF.p α) h)) := by
  rw [← C.assoc (M.toCwF.p (M.toCwF.wkSelf α)), ← C.assoc, M.swapVars_c1]
  simp only [C.assoc]

theorem swapVars_c2 : M.toCwF.subTm (M.swapVars α) (M.toCwF.subTm (M.toCwF.p (M.toCwF.wkSelf α))
    (M.toCwF.q α)) = M.toCwF.q (M.carrierOverShape α) := by
  rw [← M.toCwF.subTm_comp, swapVars, M.toCwF.p_pair, M.toCwF.q_pair]

theorem swapVars_c3 : M.toCwF.subTm (M.swapVars α) (M.toCwF.q (M.toCwF.wkSelf α)) =
    M.toCwF.subTm (C.comp (M.toCwF.p (M.carrierOverShape α)) (M.toCwF.p (M.shapeTy α))) (M.toCwF.q α) := by
  rw [swapVars, M.toCwF.q_pair]

theorem baseChange₂_c1 : C.comp (M.baseChange₂ α σ) (C.comp (M.toCwF.p (M.toCwF.wkSelf α)) (M.toCwF.p α)) =
    C.comp (M.toCwF.p (M.toCwF.wkSelf (M.toCwF.subTy σ α)))
      (C.comp (M.toCwF.p (M.toCwF.subTy σ α)) σ) := by
  simp only [baseChange₂, C.assoc, CwF.wk_p_assoc, CwF.reext_p_assoc, M.toCwF.wk_p]

theorem baseChange₂_c2 : M.toCwF.subTm (M.baseChange₂ α σ) (M.toCwF.subTm (M.toCwF.p (M.toCwF.wkSelf α))
    (M.toCwF.q α)) = M.toCwF.subTm (M.toCwF.p (M.toCwF.wkSelf (M.toCwF.subTy σ α)))
      (M.toCwF.q (M.toCwF.subTy σ α)) := by
  rw [← M.toCwF.subTm_comp, baseChange₂, C.assoc, M.toCwF.wk_p, ← C.assoc, M.toCwF.reext_p,
    M.toCwF.subTm_comp, M.toCwF.wk_q]

theorem baseChange₂_c3 : M.toCwF.subTm (M.baseChange₂ α σ) (M.toCwF.q (M.toCwF.wkSelf α)) =
    M.toCwF.q (M.toCwF.wkSelf (M.toCwF.subTy σ α)) := by
  rw [baseChange₂, M.toCwF.subTm_comp, M.toCwF.wk_q, M.toCwF.reext_q]

omit σ in
/-- Morphisms into `Γ.α.α` agree when their three components agree. -/
theorem ext2_hom_ext {Θ : C.Obj} (f g : C.Hom Θ (M.toCwF.ext2 Γ α))
    (h1 : C.comp f (C.comp (M.toCwF.p (M.toCwF.wkSelf α)) (M.toCwF.p α)) =
      C.comp g (C.comp (M.toCwF.p (M.toCwF.wkSelf α)) (M.toCwF.p α)))
    (h2 : M.toCwF.subTm f (M.toCwF.subTm (M.toCwF.p (M.toCwF.wkSelf α)) (M.toCwF.q α)) =
      M.toCwF.subTm g (M.toCwF.subTm (M.toCwF.p (M.toCwF.wkSelf α)) (M.toCwF.q α)))
    (h3 : M.toCwF.subTm f (M.toCwF.q (M.toCwF.wkSelf α)) = M.toCwF.subTm g (M.toCwF.q (M.toCwF.wkSelf α))) :
    f = g := by
  apply M.toCwF.hom_ext
  · apply M.toCwF.hom_ext
    · rw [C.assoc, C.assoc, h1]
    · rw [M.toCwF.subTm_comp, M.toCwF.subTm_comp, h2]
  · exact h3

/-- **The swap is natural**: `σ.α.shp.α₂ ; swap = swap' ; σ.α.α`. -/
theorem swapVars_sub : C.comp (M.baseChange₃ α σ) (M.swapVars α) =
    C.comp (M.swapVars (M.toCwF.subTy σ α)) (M.baseChange₂ α σ) := by
  apply M.ext2_hom_ext α
  · rw [C.assoc, M.swapVars_c1, C.assoc (M.swapVars _) (M.baseChange₂ α σ), M.baseChange₂_c1, M.swapVars_c1h]
    simp only [baseChange₃, baseChange₁, C.assoc, CwF.reext_p_assoc, CwF.wk_p_assoc, M.toCwF.wk_p]
  · rw [M.toCwF.subTm_comp (M.baseChange₃ α σ) (M.swapVars α), M.swapVars_c2,
      M.toCwF.subTm_comp (M.swapVars _) (M.baseChange₂ α σ), M.baseChange₂_c2, M.swapVars_c2, baseChange₃,
      M.toCwF.subTm_comp, M.toCwF.wk_q, M.toCwF.reext_q]
  · rw [M.toCwF.subTm_comp (M.baseChange₃ α σ) (M.swapVars α), M.swapVars_c3, ← M.toCwF.subTm_comp,
      M.toCwF.subTm_comp (M.swapVars _) (M.baseChange₂ α σ), M.baseChange₂_c3, M.swapVars_c3]
    have e : C.comp (M.baseChange₃ α σ) (C.comp (M.toCwF.p (M.carrierOverShape α)) (M.toCwF.p (M.shapeTy α))) =
        C.comp (C.comp (M.toCwF.p (M.carrierOverShape (M.toCwF.subTy σ α)))
          (M.toCwF.p (M.shapeTy (M.toCwF.subTy σ α)))) (M.toCwF.wk σ α) := by
      simp only [baseChange₃, baseChange₁, C.assoc, CwF.reext_p_assoc, CwF.wk_p_assoc, M.toCwF.wk_p]
    rw [e, M.toCwF.subTm_comp, M.toCwF.wk_q]

/-- **The positions are natural**: `(Σ y, r y x)[σ.α.shp] = Σ y, r' y x`. -/
theorem predecessorTy_sub' : M.toCwF.subTy (M.baseChange₁ α σ) (M.predecessorTy α R) =
    M.predecessorTy (M.toCwF.subTy σ α) (M.relationAlong α R σ) := by
  rw [predecessorTy, predecessorTy, M.sig.subTy_Sig]
  refine (CwF.sig_reext M.toCwF M.sig (M.carrierOverShape_sub α σ) _).symm.trans ?_
  refine congrArg (M.sig.Sig _) ?_
  rw [relationAlong, ← M.toCwF.subTy_comp (M.swapVars _) (M.baseChange₂ α σ), ← M.swapVars_sub,
    ← M.toCwF.subTy_comp, ← M.toCwF.subTy_comp, baseChange₃, C.assoc]

/-- `σ` extended by `α`, the shapes and the positions. -/
abbrev baseChange₄ : C.Hom (M.toCwF.ext (M.toCwF.ext (M.toCwF.ext Δ (M.toCwF.subTy σ α))
    (M.shapeTy (M.toCwF.subTy σ α))) (M.predecessorTy (M.toCwF.subTy σ α) (M.relationAlong α R σ)))
    (M.toCwF.ext (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)) (M.predecessorTy α R)) :=
  C.comp (M.toCwF.reext (M.predecessorTy_sub' α R σ).symm) (M.toCwF.wk (M.baseChange₁ α σ) (M.predecessorTy α R))

theorem baseChange₄_p : C.comp (M.baseChange₄ α R σ) (M.toCwF.p (M.predecessorTy α R)) =
    C.comp (M.toCwF.p (M.predecessorTy (M.toCwF.subTy σ α) (M.relationAlong α R σ))) (M.baseChange₁ α σ) := by
  rw [baseChange₄, C.assoc, M.toCwF.wk_p, ← C.assoc, M.toCwF.reext_p]

/-- **The source map is natural**: `(fst q)[σ.α.shp.pos] = fst q`. -/
theorem predecessorIndex_sub : M.toCwF.subTm (M.baseChange₄ α R σ) (M.predecessorIndex α R) =
    M.predecessorIndex (M.toCwF.subTy σ α) (M.relationAlong α R σ) := by
  have eA : M.toCwF.subTy (M.baseChange₄ α R σ)
      (M.toCwF.subTy (M.toCwF.p (M.predecessorTy α R)) (M.carrierOverShape α)) =
      M.toCwF.subTy (M.toCwF.p (M.predecessorTy (M.toCwF.subTy σ α) (M.relationAlong α R σ)))
        (M.carrierOverShape (M.toCwF.subTy σ α)) := by
    rw [← M.toCwF.subTy_comp, M.baseChange₄_p, M.toCwF.subTy_comp, ← M.carrierOverShape_sub]
  rw [predecessorIndex, predecessorIndex, M.sig.subTm_fst (M.baseChange₄ α R σ) _ _ _ _ (by
    rw [M.toCwF.tp_subTm, M.toCwF.tp_q, M.sig.subTy_Sig, M.sig.subTy_Sig])]
  refine CwF.SigF.fst_heq M.toCwF M.sig _ _ eA ?_ ?_
  · refine (M.toCwF.heq_subTy_reext eA.symm _).symm.trans (heq_of_eq ?_)
    have hm : C.comp (M.toCwF.reext eA.symm) (C.comp (M.toCwF.wk (M.baseChange₄ α R σ)
        (M.toCwF.subTy (M.toCwF.p (M.predecessorTy α R)) (M.carrierOverShape α)))
        (M.toCwF.wk (M.toCwF.p (M.predecessorTy α R)) (M.carrierOverShape α))) =
        C.comp (M.toCwF.wk (M.toCwF.p (M.predecessorTy (M.toCwF.subTy σ α) (M.relationAlong α R σ)))
          (M.carrierOverShape (M.toCwF.subTy σ α))) (M.baseChange₃ α σ) := by
      apply M.toCwF.hom_ext
      · simp only [baseChange₄, baseChange₃, C.assoc, CwF.wk_p_assoc, CwF.reext_p_assoc, M.toCwF.wk_p]
      · simp only [M.toCwF.subTm_comp, M.toCwF.wk_q, M.toCwF.reext_q, baseChange₃]
    calc _ = M.toCwF.subTy (C.comp (C.comp (M.toCwF.reext eA.symm) (C.comp
          (M.toCwF.wk (M.baseChange₄ α R σ) (M.toCwF.subTy (M.toCwF.p (M.predecessorTy α R)) (M.carrierOverShape α)))
          (M.toCwF.wk (M.toCwF.p (M.predecessorTy α R)) (M.carrierOverShape α)))) (M.swapVars α)) R := by
          simp only [M.toCwF.subTy_comp]
      _ = _ := by
          rw [hm, C.assoc, M.swapVars_sub, ← C.assoc]
          simp only [M.toCwF.subTy_comp, relationAlong]
  · rw [baseChange₄, M.toCwF.subTm_comp, M.toCwF.wk_q, M.toCwF.reext_q]

/-- **The accessibility family is natural**: `(accFamily α R)[σ.α] = accFamily α[σ] R'`. -/
theorem accFamily_sub (W : M.toCwF.InductiveF M.pi) :
    M.toCwF.subTy (M.toCwF.wk σ α) (M.accFamily W α R) =
      M.accFamily W (M.toCwF.subTy σ α) (M.relationAlong α R σ) := by
  have e' := (M.shapeTy_sub α σ).symm
  have eP : M.toCwF.subTy (M.toCwF.reext e')
      (M.toCwF.subTy (M.toCwF.wk (M.toCwF.wk σ α) (M.shapeTy α)) (M.predecessorTy α R)) =
      M.predecessorTy (M.toCwF.subTy σ α) (M.relationAlong α R σ) :=
    (M.toCwF.subTy_comp _ _ _).symm.trans (M.predecessorTy_sub' α R σ)
  rw [accFamily, accFamily, W.subTy_W σ α _ _ _ _ (CwF.tp_subTm_src M.toCwF σ _ _ _ _ (M.tp_predecessorIndex α R))]
  refine CwF.InductiveF.W_heq M.toCwF W _ _ (M.shapeTy_sub α σ)
    ((M.toCwF.heq_subTy_reext e' _).symm.trans (heq_of_eq eP)) ?_
  refine ((M.toCwF.heq_subTm_wk_reext_self e' _ _).symm.trans
    (M.toCwF.heq_subTm_reext eP.symm _).symm).trans (heq_of_eq ?_)
  rw [← M.predecessorIndex_sub, ← M.toCwF.subTm_comp, ← M.toCwF.subTm_comp]
  refine congrArg (fun ρ => M.toCwF.subTm ρ (M.predecessorIndex α R)) ?_
  simp only [baseChange₄, baseChange₁]
  rw [CwF.wk_comp, ← C.assoc, CwF.reext_comp, C.assoc]

/-- **`Acc r x : Prop` is natural in the context**: `(accProp α R)[σ.α] = accProp α[σ] R'`. -/
theorem accProp_sub [M.omega.Total] (W : M.toCwF.InductiveF M.pi) :
    M.toCwF.subTy (M.toCwF.wk σ α) (M.accProp W α R) =
      M.accProp W (M.toCwF.subTy σ α) (M.relationAlong α R σ) := by
  have key : ∀ {k : Nat} {Θ : C.Obj} (A A' : M.toCwF.Ty k Θ), A = A' →
      ∀ (h : M.toCwF.IsSubsingleton A) (h' : M.toCwF.IsSubsingleton A') (hI : M.omega.NoContent A)
        (hI' : M.omega.NoContent A'), M.omega.classify A h hI = M.omega.classify A' h' hI' := by
    intro k Θ A A' e h h' _ _
    subst e
    rfl
  rw [accProp, accProp, M.subTy_classify]
  exact key _ _ (M.accFamily_sub α R σ W) _ _ _ _

end Model

end

end Cwf
