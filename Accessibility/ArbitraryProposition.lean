/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.Proposition
import Accessibility.NodeNatural

/-!
# The types of `Acc.intro` and `Acc.rec` for an arbitrary proposition

Let `P` be a proposition over `Γ.α`, in the place of `Acc R x`. The type of the argument of the constructor (`argTyOf`), of the
recursive calls and of the minor premise (`minorPremiseTyOf`) are defined for `P`, and they are natural in the context.
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C)

variable {ℓ : Nat} {Γ : C.Obj} (α : M.toCwF.Ty ℓ Γ) (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ α))
  (P : M.toCwF.Ty 0 (M.toCwF.ext Γ α))

section Node

variable {Δ : C.Obj} (τ : C.Hom Δ (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)))

/-- The type of the argument of `intro` at `τ`: `Π (y : α), r y x → P y`. -/
abbrev proofArgTyOf : M.toCwF.Ty (Level.imax ℓ (Level.imax 0 0)) Δ :=
  M.pi.Pi (M.argCarrier α τ) (M.pi.Pi (M.argRelation α R τ) (M.toCwF.subTy (M.predecessorHom α R τ) P))

/-- The proof of `P y` given by the argument at `(y, hy)`. -/
abbrev proofArgAtOf (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ) (hh : M.toCwF.tp h = M.proofArgTyOf α R P τ) :
    M.toCwF.Tm 0 (M.toCwF.ext (M.toCwF.ext Δ (M.argCarrier α τ)) (M.argRelation α R τ)) :=
  M.pi.unlam _ _ (M.pi.unlam _ _ h hh) (M.pi.tp_unlam _ _ _ _)

/-- The point `(y, h y hy)`. -/
abbrev proofArgHomOf (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ) (hh : M.toCwF.tp h = M.proofArgTyOf α R P τ) :
    C.Hom (M.toCwF.ext (M.toCwF.ext Δ (M.argCarrier α τ)) (M.argRelation α R τ))
      (M.toCwF.ext (M.toCwF.ext Γ α) P) :=
  M.toCwF.pair (M.predecessorHom α R τ) (M.proofArgAtOf α R P τ h hh) (M.pi.tp_unlam _ _ _ _)

variable {k : Nat} (Q : M.toCwF.Ty k (M.toCwF.ext (M.toCwF.ext Γ α) P))

/-- **The type of the recursive calls**: `Π (y : α) (hy : r y x), Q y (h y hy)`. -/
abbrev recCallsTyOf (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ) (hh : M.toCwF.tp h = M.proofArgTyOf α R P τ) :
    M.toCwF.Ty (Level.imax ℓ (Level.imax 0 k)) Δ :=
  M.pi.Pi (M.argCarrier α τ) (M.pi.Pi (M.argRelation α R τ)
    (M.toCwF.subTy (M.proofArgHomOf α R P τ h hh) Q))

theorem recCallsTyOf_congr {τ₁ τ₂ : C.Hom Δ (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α))} (eτ : τ₁ = τ₂)
    {h₁ h₂ : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ} (eh : h₁ = h₂)
    (hh₁ : M.toCwF.tp h₁ = M.proofArgTyOf α R P τ₁) (hh₂ : M.toCwF.tp h₂ = M.proofArgTyOf α R P τ₂) :
    M.recCallsTyOf α R P τ₁ Q h₁ hh₁ = M.recCallsTyOf α R P τ₂ Q h₂ hh₂ := by
  subst eτ eh
  rfl

variable {Δ' : C.Obj} (σ : C.Hom Δ' Δ)

/-- **The type of the argument is natural in the node.** -/
theorem proofArgTyOf_sub : M.toCwF.subTy σ (M.proofArgTyOf α R P τ) = M.proofArgTyOf α R P (C.comp σ τ) := by
  rw [proofArgTyOf, proofArgTyOf, M.pi.subTy_Pi, ← M.toCwF.pi_reext M.pi (M.argCarrier_comp α τ σ),
    ← M.toCwF.subTy_comp (M.toCwF.reext _), M.pi.subTy_Pi,
    ← M.toCwF.pi_reext M.pi (M.argRelation_comp α R τ σ)]
  refine congrArg (M.pi.Pi _) (congrArg (M.pi.Pi _) ?_)
  rw [← M.toCwF.subTy_comp, ← M.toCwF.subTy_comp, M.predecessorHom_comp]

theorem proofArgHomOf_comp (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTyOf α R P τ)
    (hh' : M.toCwF.tp (M.toCwF.subTm σ h) = M.proofArgTyOf α R P (C.comp σ τ)) :
    C.comp (C.comp (M.toCwF.reext (M.argRelation_comp α R τ σ))
      (M.toCwF.wk (M.argBaseChange α τ σ) (M.argRelation α R τ))) (M.proofArgHomOf α R P τ h hh) =
      M.proofArgHomOf α R P (C.comp σ τ) (M.toCwF.subTm σ h) hh' := by
  apply hom_prop_ext
  rw [C.assoc, proofArgHomOf, M.toCwF.p_pair, M.predecessorHom_comp, proofArgHomOf, M.toCwF.p_pair]

/-- **The type of the recursive calls is natural in the node.** -/
theorem recCallsTyOf_sub (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ) (hh : M.toCwF.tp h = M.proofArgTyOf α R P τ)
    (hh' : M.toCwF.tp (M.toCwF.subTm σ h) = M.proofArgTyOf α R P (C.comp σ τ)) :
    M.toCwF.subTy σ (M.recCallsTyOf α R P τ Q h hh) =
      M.recCallsTyOf α R P (C.comp σ τ) Q (M.toCwF.subTm σ h) hh' := by
  rw [recCallsTyOf, recCallsTyOf, M.pi.subTy_Pi, ← M.toCwF.pi_reext M.pi (M.argCarrier_comp α τ σ),
    ← M.toCwF.subTy_comp (M.toCwF.reext _), M.pi.subTy_Pi,
    ← M.toCwF.pi_reext M.pi (M.argRelation_comp α R τ σ)]
  refine congrArg (M.pi.Pi _) (congrArg (M.pi.Pi _) ?_)
  rw [← M.toCwF.subTy_comp, ← M.toCwF.subTy_comp, ← M.proofArgHomOf_comp α R P τ σ h hh hh']

end Node

/-! ## The minor premise -/

section Minor

/-- The type of `h` over `(x : α)`. -/
abbrev argTyOf : M.toCwF.Ty (Level.imax ℓ (Level.imax 0 0)) (M.toCwF.ext Γ α) := M.proofArgTyOf α R P (M.nodeAt α)

/-- The node over `(x, h)`. -/
abbrev nodeAtArgOf : C.Hom (M.toCwF.ext (M.toCwF.ext Γ α) (M.argTyOf α R P))
    (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)) := C.comp (M.toCwF.p (M.argTyOf α R P)) (M.nodeAt α)

theorem tp_q_argTyOf : M.toCwF.tp (M.toCwF.q (M.argTyOf α R P)) = M.proofArgTyOf α R P (M.nodeAtArgOf α R P) :=
  (M.toCwF.tp_q _).trans (M.proofArgTyOf_sub α R P _ _)

variable {k : Nat} (Q : M.toCwF.Ty k (M.toCwF.ext (M.toCwF.ext Γ α) P))

/-- The type of the recursive calls over `(x, h)`. -/
abbrev recCallsAtArgOf : M.toCwF.Ty (Level.imax ℓ (Level.imax 0 k)) (M.toCwF.ext (M.toCwF.ext Γ α) (M.argTyOf α R P)) :=
  M.recCallsTyOf α R P (M.nodeAtArgOf α R P) Q (M.toCwF.q _) (M.tp_q_argTyOf α R P)

variable (i : M.toCwF.Tm 0 (M.toCwF.ext (M.toCwF.ext Γ α) (M.argTyOf α R P)))
  (hi : M.toCwF.tp i = M.toCwF.subTy (M.toCwF.p (M.argTyOf α R P)) P)

/-- The point `(x, intro x h)`. -/
abbrev introPoint : C.Hom (M.toCwF.ext (M.toCwF.ext Γ α) (M.argTyOf α R P))
    (M.toCwF.ext (M.toCwF.ext Γ α) P) := M.toCwF.pair (M.toCwF.p (M.argTyOf α R P)) i hi

/-- **The type of the minor premise**: `Π (x : α) (h : Π y, r y x → P y)
(ih : Π y hy, Q y (h y hy)), Q x (intro x h)`. -/
abbrev minorPremiseTyOf : M.toCwF.Ty (Level.imax ℓ (Level.imax (Level.imax ℓ (Level.imax 0 0))
    (Level.imax (Level.imax ℓ (Level.imax 0 k)) k))) Γ :=
  M.pi.Pi α (M.pi.Pi (M.argTyOf α R P) (M.pi.Pi (M.recCallsAtArgOf α R P Q)
    (M.toCwF.subTy (C.comp (M.toCwF.p (M.recCallsAtArgOf α R P Q)) (M.introPoint α R P i hi)) Q)))

end Minor

/-! ## Base change -/

section Base

variable {Δ₀ : C.Obj} (σ : C.Hom Δ₀ Γ)

/-- The proposition along `σ`. -/
abbrev propAlong : M.toCwF.Ty 0 (M.toCwF.ext Δ₀ (M.toCwF.subTy σ α)) := M.toCwF.subTy (M.toCwF.wk σ α) P

/-- `σ` extended by `α` and `P`. -/
abbrev proofBaseChange : C.Hom (M.toCwF.ext (M.toCwF.ext Δ₀ (M.toCwF.subTy σ α)) (M.propAlong α P σ))
    (M.toCwF.ext (M.toCwF.ext Γ α) P) := M.toCwF.wk (M.toCwF.wk σ α) P

section Node

variable {Δ : C.Obj} (τ' : C.Hom Δ (M.toCwF.ext (M.toCwF.ext Δ₀ (M.toCwF.subTy σ α))
    (M.shapeTy (M.toCwF.subTy σ α))))

/-- **The type of the argument is natural in the base context.** -/
theorem proofArgTyOf_base : M.proofArgTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ) τ' =
    M.proofArgTyOf α R P (C.comp τ' (M.baseChange₁ α σ)) := by
  rw [proofArgTyOf, proofArgTyOf, ← M.toCwF.pi_reext M.pi (M.argCarrier_base α σ τ').symm, M.pi.subTy_Pi,
    ← M.toCwF.pi_reext M.pi (M.argRelation_base α R σ τ')]
  refine congrArg (M.pi.Pi _) (congrArg (M.pi.Pi _) ?_)
  rw [← M.toCwF.subTy_comp, M.predecessorHom_base]
  simp only [M.toCwF.subTy_comp]

theorem proofArgHomOf_base (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ) τ')
    (hh₂ : M.toCwF.tp h = M.proofArgTyOf α R P (C.comp τ' (M.baseChange₁ α σ))) :
    C.comp (M.proofArgHomOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ) τ' h hh) (M.proofBaseChange α P σ) =
      C.comp (C.comp (M.toCwF.reext (M.argRelation_base α R σ τ'))
        (M.toCwF.wk (M.toCwF.reext (M.argCarrier_base α σ τ').symm)
          (M.argRelation α R (C.comp τ' (M.baseChange₁ α σ)))))
        (M.proofArgHomOf α R P (C.comp τ' (M.baseChange₁ α σ)) h hh₂) := by
  apply hom_prop_ext
  rw [C.assoc, M.toCwF.wk_p, ← C.assoc, proofArgHomOf, M.toCwF.p_pair, M.predecessorHom_base, proofArgHomOf,
    C.assoc (C.comp _ _) (M.toCwF.pair _ _ _), M.toCwF.p_pair]

/-- **The type of the recursive calls is natural in the base context.** -/
theorem recCallsTyOf_base {k : Nat} (Q : M.toCwF.Ty k (M.toCwF.ext (M.toCwF.ext Γ α) P))
    (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ) τ')
    (hh₂ : M.toCwF.tp h = M.proofArgTyOf α R P (C.comp τ' (M.baseChange₁ α σ))) :
    M.recCallsTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ) τ' (M.toCwF.subTy (M.proofBaseChange α P σ) Q) h hh =
      M.recCallsTyOf α R P (C.comp τ' (M.baseChange₁ α σ)) Q h hh₂ := by
  rw [recCallsTyOf, recCallsTyOf, ← M.toCwF.pi_reext M.pi (M.argCarrier_base α σ τ').symm, M.pi.subTy_Pi,
    ← M.toCwF.pi_reext M.pi (M.argRelation_base α R σ τ')]
  refine congrArg (M.pi.Pi _) (congrArg (M.pi.Pi _) ?_)
  rw [← M.toCwF.subTy_comp, M.proofArgHomOf_base α R P σ τ' h hh hh₂]
  simp only [M.toCwF.subTy_comp]

end Node

theorem argTyOf_base : M.argTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ) =
    M.toCwF.subTy (M.toCwF.wk σ α) (M.argTyOf α R P) := by
  rw [argTyOf, argTyOf, M.proofArgTyOf_base, M.nodeAt_base, M.proofArgTyOf_sub]

/-- `σ` extended by `α` and `h`. -/
abbrev argBaseChangeOf : C.Hom (M.toCwF.ext (M.toCwF.ext Δ₀ (M.toCwF.subTy σ α))
      (M.argTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ)))
    (M.toCwF.ext (M.toCwF.ext Γ α) (M.argTyOf α R P)) :=
  C.comp (M.toCwF.reext (M.argTyOf_base α R P σ)) (M.toCwF.wk (M.toCwF.wk σ α) (M.argTyOf α R P))

theorem argBaseChangeOf_p : C.comp (M.argBaseChangeOf α R P σ) (M.toCwF.p (M.argTyOf α R P)) =
    C.comp (M.toCwF.p (M.argTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ)))
      (M.toCwF.wk σ α) := by
  rw [argBaseChangeOf, C.assoc, M.toCwF.wk_p, ← C.assoc, M.toCwF.reext_p]

theorem argBaseChangeOf_nodeAtArgOf : C.comp (M.argBaseChangeOf α R P σ) (M.nodeAtArgOf α R P) =
    C.comp (M.nodeAtArgOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ)) (M.baseChange₁ α σ) := by
  rw [nodeAtArgOf, nodeAtArgOf, ← C.assoc, M.argBaseChangeOf_p, C.assoc, C.assoc, M.nodeAt_base]

/-- The proof `intro x h` along `σ`. -/
abbrev introAlong (i : M.toCwF.Tm 0 (M.toCwF.ext (M.toCwF.ext Γ α) (M.argTyOf α R P))) :
    M.toCwF.Tm 0 (M.toCwF.ext (M.toCwF.ext Δ₀ (M.toCwF.subTy σ α))
      (M.argTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ))) := M.toCwF.subTm (M.argBaseChangeOf α R P σ) i

theorem tp_introAlong {i : M.toCwF.Tm 0 (M.toCwF.ext (M.toCwF.ext Γ α) (M.argTyOf α R P))}
    (hi : M.toCwF.tp i = M.toCwF.subTy (M.toCwF.p (M.argTyOf α R P)) P) :
    M.toCwF.tp (M.introAlong α R P σ i) =
      M.toCwF.subTy (M.toCwF.p (M.argTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ)))
        (M.propAlong α P σ) := by
  rw [M.toCwF.tp_subTm, hi, ← M.toCwF.subTy_comp, M.argBaseChangeOf_p, M.toCwF.subTy_comp]

variable {k : Nat} (Q : M.toCwF.Ty k (M.toCwF.ext (M.toCwF.ext Γ α) P))

theorem recCallsAtArgOf_base : M.recCallsAtArgOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ)
      (M.toCwF.subTy (M.proofBaseChange α P σ) Q) = M.toCwF.subTy (M.argBaseChangeOf α R P σ) (M.recCallsAtArgOf α R P Q) := by
  have hq : M.toCwF.subTm (M.argBaseChangeOf α R P σ) (M.toCwF.q (M.argTyOf α R P)) =
      M.toCwF.q (M.argTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ)) := by
    rw [argBaseChangeOf, M.toCwF.subTm_comp, M.toCwF.wk_q, M.toCwF.reext_q]
  have hh₂ : M.toCwF.tp (M.toCwF.q (M.argTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ))) =
      M.proofArgTyOf α R P (C.comp (M.nodeAtArgOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ))
        (M.baseChange₁ α σ)) := by
    rw [M.tp_q_argTyOf, M.proofArgTyOf_base]
  have hh₃ : M.toCwF.tp (M.toCwF.subTm (M.argBaseChangeOf α R P σ) (M.toCwF.q (M.argTyOf α R P))) =
      M.proofArgTyOf α R P (C.comp (M.argBaseChangeOf α R P σ) (M.nodeAtArgOf α R P)) := by
    rw [hq, M.argBaseChangeOf_nodeAtArgOf]; exact hh₂
  rw [recCallsAtArgOf, recCallsAtArgOf, M.recCallsTyOf_base α R P σ _ Q _ _ hh₂, M.recCallsTyOf_sub α R P _ Q _ _ _ hh₃]
  exact M.recCallsTyOf_congr α R P Q (M.argBaseChangeOf_nodeAtArgOf α R P σ).symm hq.symm _ _

/-- `σ` extended by `α`, `h` and `ih`. -/
abbrev recCallsBaseChange := C.comp (M.toCwF.reext (M.recCallsAtArgOf_base α R P σ Q))
  (M.toCwF.wk (M.argBaseChangeOf α R P σ) (M.recCallsAtArgOf α R P Q))

/-- **The type of the minor premise is natural in the base context**, for all proofs `i`, `i'`. -/
theorem minorPremiseTyOf_base (i : M.toCwF.Tm 0 (M.toCwF.ext (M.toCwF.ext Γ α) (M.argTyOf α R P)))
    (hi : M.toCwF.tp i = M.toCwF.subTy (M.toCwF.p (M.argTyOf α R P)) P)
    (i' : M.toCwF.Tm 0 (M.toCwF.ext (M.toCwF.ext Δ₀ (M.toCwF.subTy σ α))
      (M.argTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ))))
    (hi' : M.toCwF.tp i' = M.toCwF.subTy (M.toCwF.p _) (M.propAlong α P σ)) :
    M.minorPremiseTyOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ) (M.toCwF.subTy (M.proofBaseChange α P σ) Q) i' hi' =
      M.toCwF.subTy σ (M.minorPremiseTyOf α R P Q i hi) := by
  have hm : C.comp (C.comp (M.toCwF.p (M.recCallsAtArgOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ)
        (M.toCwF.subTy (M.proofBaseChange α P σ) Q)))
      (M.introPoint (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ) i' hi')) (M.proofBaseChange α P σ) =
      C.comp (M.recCallsBaseChange α R P σ Q) (C.comp (M.toCwF.p (M.recCallsAtArgOf α R P Q)) (M.introPoint α R P i hi)) := by
    apply hom_prop_ext
    have e₁ : C.comp (M.recCallsBaseChange α R P σ Q) (M.toCwF.p (M.recCallsAtArgOf α R P Q)) =
        C.comp (M.toCwF.p (M.recCallsAtArgOf (M.toCwF.subTy σ α) (M.relationAlong α R σ) (M.propAlong α P σ)
          (M.toCwF.subTy (M.proofBaseChange α P σ) Q))) (M.argBaseChangeOf α R P σ) := by
      rw [recCallsBaseChange, C.assoc, M.toCwF.wk_p, ← C.assoc, M.toCwF.reext_p]
    rw [C.assoc, M.toCwF.wk_p, C.assoc, ← C.assoc (M.introPoint _ _ _ i' hi'), introPoint, M.toCwF.p_pair,
      C.assoc (M.recCallsBaseChange α R P σ Q), C.assoc (M.toCwF.p (M.recCallsAtArgOf α R P Q)), introPoint, M.toCwF.p_pair,
      ← C.assoc (M.recCallsBaseChange α R P σ Q), e₁, C.assoc, M.argBaseChangeOf_p]
  rw [minorPremiseTyOf, minorPremiseTyOf, M.pi.subTy_Pi]
  refine congrArg (M.pi.Pi _) ?_
  rw [M.pi.subTy_Pi, ← M.toCwF.pi_reext M.pi (M.argTyOf_base α R P σ)]
  refine congrArg (M.pi.Pi _) ?_
  rw [← M.toCwF.subTy_comp (M.toCwF.reext _) (M.toCwF.wk _ _), M.pi.subTy_Pi,
    ← M.toCwF.pi_reext M.pi (M.recCallsAtArgOf_base α R P σ Q)]
  refine congrArg (M.pi.Pi _) ?_
  rw [← M.toCwF.subTy_comp (M.toCwF.reext _) (M.toCwF.wk _ _), ← M.toCwF.subTy_comp, hm,
    M.toCwF.subTy_comp]

end Base

end Model

end

end Cwf
