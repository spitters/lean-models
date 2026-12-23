/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.ArbitraryProposition
import Accessibility.Proposition
import Accessibility.NodeNatural
import Cwf.Formers

/-!
# Lean's predicate `Acc` in a model

`Accessibility M` is the structure of a predicate `Acc` in the model `M`: a proposition `acc ℓ` over the context `(α, r, x)`,
the constructor over `(α, r, x, h)`, and the recursor into the levels that satisfy the predicate `elim`, among them the level
`0`. If `elim` holds only of `0`, the predicate eliminates into propositions only; if `elim` always holds, it eliminates into
every `Sort u`.

`ofTotalClassifier`: a model with inductive families in which every type with at most one element is classified by a
proposition has the predicate `Acc` with elimination into every level.
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C)

/-! ## The telescope of the recursor over a proposition -/

section Tel

variable (ℓ k : Nat) (P : M.toCwF.Ty 0 (M.pointCtx ℓ))
  (i : M.toCwF.Tm 0 (M.toCwF.ext (M.pointCtx ℓ) (M.argTyOf (M.carrier ℓ) (M.relation ℓ) P)))
  (hi : M.toCwF.tp i = M.toCwF.subTy (M.toCwF.p (M.argTyOf (M.carrier ℓ) (M.relation ℓ) P)) P)

/-- The type of the motive over `(α, r)`. -/
abbrev motiveTy := M.pi.Pi (M.carrier ℓ) (M.pi.Pi P (M.univ.U k _))

/-- The context `(α, r, motive)`. -/
abbrev motiveCtx : C.Obj := M.toCwF.ext (M.relationCtx ℓ) (M.motiveTy ℓ k P)

abbrev motiveCarrier : M.toCwF.Ty ℓ (M.motiveCtx ℓ k P) := M.toCwF.subTy (M.toCwF.p (M.motiveTy ℓ k P)) (M.carrier ℓ)

abbrev motiveRelation := M.relationAlong (M.carrier ℓ) (M.relation ℓ) (M.toCwF.p (M.motiveTy ℓ k P))

abbrev motiveProp := M.propAlong (M.carrier ℓ) P (M.toCwF.p (M.motiveTy ℓ k P))

theorem tp_q_motiveTy : M.toCwF.tp (M.toCwF.q (M.motiveTy ℓ k P)) =
    M.pi.Pi (M.motiveCarrier ℓ k P) (M.pi.Pi (M.motiveProp ℓ k P) (M.univ.U k _)) := by
  rw [M.toCwF.tp_q, M.pi.subTy_Pi, M.pi.subTy_Pi, M.univ.subTy_U]

/-- The motive applied, a code over `(α, r, motive, x, t)`. -/
def motiveApplied : M.toCwF.Tm (k + 1) (M.toCwF.ext (M.toCwF.ext (M.motiveCtx ℓ k P) (M.motiveCarrier ℓ k P))
    (M.motiveProp ℓ k P)) :=
  M.pi.unlam _ _ (M.pi.unlam _ _ _ (M.tp_q_motiveTy ℓ k P)) (M.pi.tp_unlam _ _ _ _)

theorem tp_motiveApplied : M.toCwF.tp (M.motiveApplied ℓ k P) = M.univ.U k _ := by
  rw [motiveApplied, M.pi.tp_unlam]

/-- The decoded motive. -/
abbrev motiveDecoded := M.univ.el _ (M.tp_motiveApplied ℓ k P)

/-- `Acc.intro x h` over `(α, r, motive, x, h)`. -/
abbrev motiveIntro := M.introAlong (M.carrier ℓ) (M.relation ℓ) P (M.toCwF.p (M.motiveTy ℓ k P)) i

include hi in
theorem tp_motiveIntro : M.toCwF.tp (M.motiveIntro ℓ k P i) = M.toCwF.subTy (M.toCwF.p _) (M.motiveProp ℓ k P) :=
  M.tp_introAlong _ _ _ _ hi

/-- The type of the minor premise over `(α, r, motive)`. -/
abbrev minorTy := M.minorPremiseTyOf (M.motiveCarrier ℓ k P) (M.motiveRelation ℓ k P) (M.motiveProp ℓ k P) (M.motiveDecoded ℓ k P)
  (M.motiveIntro ℓ k P i) (M.tp_motiveIntro ℓ k P i hi)

/-- The context `(α, r, motive, F)`. -/
abbrev minorCtx : C.Obj := M.toCwF.ext (M.motiveCtx ℓ k P) (M.minorTy ℓ k P i hi)

abbrev minorCarrier : M.toCwF.Ty ℓ (M.minorCtx ℓ k P i hi) :=
  M.toCwF.subTy (M.toCwF.p (M.minorTy ℓ k P i hi)) (M.motiveCarrier ℓ k P)

abbrev minorProp := M.propAlong (M.motiveCarrier ℓ k P) (M.motiveProp ℓ k P) (M.toCwF.p (M.minorTy ℓ k P i hi))

/-- The motive over `(α, r, motive, F, x, t)`. -/
abbrev resultTy := M.toCwF.subTy (M.proofBaseChange (M.motiveCarrier ℓ k P) (M.motiveProp ℓ k P) (M.toCwF.p (M.minorTy ℓ k P i hi)))
  (M.motiveDecoded ℓ k P)

end Tel

/-- **The proposition `Acc r x`**, with `Acc.intro` and with Lean's `Acc.rec` into the levels of
`elim`. -/
structure Accessibility where
  /-- `Acc r x` over `(α, r, x)`. -/
  acc : ∀ ℓ, M.toCwF.Ty 0 (M.pointCtx ℓ)
  /-- `Acc.intro x h` over `(α, r, x, h)`. -/
  intro : ∀ ℓ, M.toCwF.Tm 0 (M.toCwF.ext (M.pointCtx ℓ) (M.argTyOf (M.carrier ℓ) (M.relation ℓ) (acc ℓ)))
  tp_intro : ∀ ℓ, M.toCwF.tp (intro ℓ) =
    M.toCwF.subTy (M.toCwF.p (M.argTyOf (M.carrier ℓ) (M.relation ℓ) (acc ℓ))) (acc ℓ)
  /-- The levels into which `Acc` eliminates. -/
  elim : Nat → Prop
  elim_zero : elim 0
  /-- `Acc.rec F t` over `(α, r, motive, F, x, t)`. -/
  recursor : ∀ ℓ k, elim k → M.toCwF.Tm k (M.toCwF.ext
    (M.toCwF.ext (M.minorCtx ℓ k (acc ℓ) (intro ℓ) (tp_intro ℓ)) (M.minorCarrier ℓ k (acc ℓ) (intro ℓ)
      (tp_intro ℓ))) (M.minorProp ℓ k (acc ℓ) (intro ℓ) (tp_intro ℓ)))
  tp_recursor : ∀ ℓ k h, M.toCwF.tp (recursor ℓ k h) = M.resultTy ℓ k (acc ℓ) (intro ℓ) (tp_intro ℓ)

namespace Accessibility

variable {M} (X : Accessibility M)

/-! ## The instance of a total classifier -/

section Total

variable [M.omega.Total] (W : M.toCwF.InductiveF M.pi)

/-- The proof of `Acc.intro x h` at `accProp`. -/
def introOfTotal (ℓ : Nat) : M.toCwF.Tm 0 (M.toCwF.ext (M.pointCtx ℓ)
    (M.argTyOf (M.carrier ℓ) (M.relation ℓ) (M.accProp W (M.carrier ℓ) (M.relation ℓ)))) := M.genericIntro W ℓ

theorem tp_introOfTotal (ℓ : Nat) : M.toCwF.tp (introOfTotal W ℓ) = M.toCwF.subTy (M.toCwF.p _)
    (M.accProp W (M.carrier ℓ) (M.relation ℓ)) := M.tp_genericIntro W ℓ

/-- The type of the minor premise for the proposition `accProp` is `minorPremiseTy`. -/
theorem minorPremiseTyOf_accProp {ℓ k : Nat} {Γ : C.Obj} (α : M.toCwF.Ty ℓ Γ)
    (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ α))
    (Q : M.toCwF.Ty k (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R)))
    (i : M.toCwF.Tm 0 (M.toCwF.ext (M.toCwF.ext Γ α) (M.argTyOf α R (M.accProp W α R))))
    (hi : M.toCwF.tp i = M.toCwF.subTy (M.toCwF.p _) (M.accProp W α R)) :
    M.minorPremiseTyOf α R (M.accProp W α R) Q i hi = M.minorPremiseTy W α R Q := by
  have e : M.introPoint α R (M.accProp W α R) i hi =
      M.introOfProofs W α R (M.nodeAtArg W α R) (M.toCwF.q _) (M.tp_q_argTy W α R) := by
    apply hom_prop_ext
    rw [M.introOfProofs_p, introPoint, M.toCwF.p_pair, nodeAtArg, C.assoc, M.toCwF.sec_p, C.comp_id]
  exact congrArg (fun σ => M.pi.Pi α (M.pi.Pi (M.argTy W α R) (M.pi.Pi (M.recCallsAtArg W α R Q)
    (M.toCwF.subTy (C.comp (M.toCwF.p (M.recCallsAtArg W α R Q)) σ) Q)))) e

/-- `Acc.rec F t` at a proposition equal to `accProp`. -/
theorem exists_recAtProp {ℓ k : Nat} {Γ : C.Obj} (α : M.toCwF.Ty ℓ Γ)
    (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ α)) (P : M.toCwF.Ty 0 (M.toCwF.ext Γ α))
    (eP : P = M.accProp W α R) (Q : M.toCwF.Ty k (M.toCwF.ext (M.toCwF.ext Γ α) P))
    (i : M.toCwF.Tm 0 (M.toCwF.ext (M.toCwF.ext Γ α) (M.argTyOf α R P)))
    (hi : M.toCwF.tp i = M.toCwF.subTy (M.toCwF.p _) P)
    (F : M.toCwF.Tm (Level.imax ℓ (Level.imax (Level.imax ℓ (Level.imax 0 0))
      (Level.imax (Level.imax ℓ (Level.imax 0 k)) k))) Γ) (hF : M.toCwF.tp F = M.minorPremiseTyOf α R P Q i hi) :
    ∃ t : M.toCwF.Tm k (M.toCwF.ext (M.toCwF.ext Γ α) P), M.toCwF.tp t = Q := by
  subst eP
  exact ⟨_, M.tp_recOfMinor W α R Q F (hF.trans (minorPremiseTyOf_accProp W α R Q i hi))⟩

theorem exists_recOfTotal (ℓ k : Nat) :
    ∃ t : M.toCwF.Tm k (M.toCwF.ext (M.toCwF.ext
        (M.minorCtx ℓ k (M.accProp W (M.carrier ℓ) (M.relation ℓ)) (introOfTotal W ℓ) (tp_introOfTotal W ℓ))
        (M.minorCarrier ℓ k _ _ (tp_introOfTotal W ℓ))) (M.minorProp ℓ k _ _ (tp_introOfTotal W ℓ))),
      M.toCwF.tp t = M.resultTy ℓ k _ _ (tp_introOfTotal W ℓ) := by
  refine exists_recAtProp W _ (M.relationAlong (M.motiveCarrier ℓ k _) (M.motiveRelation ℓ k _) (M.toCwF.p _)) _ ?_ _
    (M.introAlong _ _ _ _ (M.motiveIntro ℓ k _ (introOfTotal W ℓ)))
    (M.tp_introAlong _ _ _ _ (M.tp_motiveIntro ℓ k _ _ (tp_introOfTotal W ℓ))) (M.toCwF.q _) ?_
  · rw [minorProp, propAlong, motiveProp, propAlong, M.accProp_sub, M.accProp_sub]
  · exact (M.toCwF.tp_q _).trans (M.minorPremiseTyOf_base _ _ _ _ _ _ _ _ _).symm

/-- **The total case**: a classifier of all subsingletons and indexed W-types give `Acc` with
elimination into every level. -/
def ofTotalClassifier : Accessibility M where
  acc ℓ := M.accProp W (M.carrier ℓ) (M.relation ℓ)
  intro ℓ := introOfTotal W ℓ
  tp_intro ℓ := tp_introOfTotal W ℓ
  elim _ := True
  elim_zero := trivial
  recursor ℓ k _ := (exists_recOfTotal W ℓ k).choose
  tp_recursor ℓ k _ := (exists_recOfTotal W ℓ k).choose_spec

end Total

end Accessibility

end Model

end

end Cwf
