/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.InductiveFamilyRecursor
import Realizability.Proposition

/-!
# The realizability model has inductive families

`inductiveF P`: the natural model of families of assemblies over a partial combinatory algebra `P` has indexed W-types, with the
computation rule of the recursor (`foldPositive_sup`) and with naturality of the constructor and of the recursor.
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} {P : A.PCA}

theorem dapp_heq {α : Sort _} {β : α → Sort _} (f : (a : α) → β a) {a b : α} (h : a = b) :
    HEq (f a) (f b) := by
  subst h
  rfl

section Sup

variable {ℓI ℓA ℓB : Nat} {Γ : Assembly.{u, w} P} (I : Ty ℓI Γ) (Ah : Ty ℓA (extAssembly Γ I))
  (Bt : Ty ℓB (extAssembly (extAssembly Γ I) Ah)) (src : Tm ℓI (extAssembly (extAssembly (extAssembly Γ I) Ah) Bt))
  (h : (assemblyCwF P).tp src = (assemblyCwF P).subTy ((assemblyCwF P).positionProj I Ah Bt) I)

/-- **`ι` at a positive level.** -/
theorem foldPositive_sup {n : Nat} (X : Ty (n + 1) (extAssembly Γ I))
    (alg : (assemblyCwF P).Tm (n + 1) ((assemblyCwF P).argCtx (pi P) I Ah Bt src h X))
    (ha : (assemblyCwF P).tp alg =
      (assemblyCwF P).subTy ((assemblyCat P).comp ((assemblyCwF P).p ((assemblyCwF P).childrenTy (pi P) I Ah Bt src h X))
        ((assemblyCwF P).p Ah)) X)
    (hl : (assemblyCwF P).tp ((pi P).lam ((assemblyCwF P).positionTy (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h))
        ((assemblyCwF P).subTm ((assemblyCwF P).childHom (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h))
          (foldPositive I Ah Bt src h X alg ha))) =
      (assemblyCwF P).subTy ((assemblyCwF P).p ((assemblyCwF P).childrenTy (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h)))
        ((assemblyCwF P).childrenTy (pi P) I Ah Bt src h X)) :
    (assemblyCwF P).subTm (supHom I Ah Bt src h) (foldPositive I Ah Bt src h X alg ha) =
      (assemblyCwF P).subTm ((assemblyCwF P).pair
        ((assemblyCwF P).p ((assemblyCwF P).childrenTy (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h)))
        ((pi P).lam ((assemblyCwF P).positionTy (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h))
          ((assemblyCwF P).subTm ((assemblyCwF P).childHom (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h))
            (foldPositive I Ah Bt src h X alg ha))) hl) alg := by
  obtain ⟨Ta, sa, ta⟩ := alg
  change Ta = _ at ha
  subst ha
  refine Tm.ext' rfl fun z => ?_
  obtain ⟨⟨⟨γ, i⟩, a⟩, g⟩ := z
  simp only [foldPositive, supHom, supFun, foldRec]
  refine (castCarrier_heq _ _ _).trans (dapp_heq sa ?_)
  refine Sigma.ext rfl ?_
  dsimp only
  refine HEq.trans ?_ (castCarrier_heq _ _ _).symm
  refine heq_of_eq (Subtype.ext (funext fun b => ?_))
  have e := childHom_f I Ah Bt src h (k := max 1 (max ℓA ℓB)) (Nat.ne_of_gt (Nat.le_max_left 1 _))
    (inductiveTy I Ah Bt src h) ⟨⟨⟨γ, i⟩, a⟩, g⟩ b
  have key : ∀ (y y' : ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h)).X), y = y' →
      HEq (foldRec I Ah Bt src h X ⟨_, sa, ta⟩ rfl y.1.1 y.1.2 y.2.1 y.2.2).1
        (foldRec I Ah Bt src h X ⟨_, sa, ta⟩ rfl y'.1.1 y'.1.2 y'.2.1 y'.2.2).1 := by
    rintro y _ rfl
    rfl
  exact eq_of_heq (key _ _ e.symm)

end Sup

/-- The recursor, by the level of the target. -/
def foldTm : (k : Nat) → {ℓI ℓA ℓB : Nat} → {Γ : Assembly.{u, w} P} → (I : Ty ℓI Γ) →
    (Ah : Ty ℓA (extAssembly Γ I)) → (Bt : Ty ℓB (extAssembly (extAssembly Γ I) Ah)) →
    (src : Tm ℓI (extAssembly (extAssembly (extAssembly Γ I) Ah) Bt)) →
    (h : (assemblyCwF P).tp src = (assemblyCwF P).subTy ((assemblyCwF P).positionProj I Ah Bt) I) → (X : Ty k (extAssembly Γ I)) →
    (alg : (assemblyCwF P).Tm k ((assemblyCwF P).argCtx (pi P) I Ah Bt src h X)) →
    (assemblyCwF P).tp alg =
      (assemblyCwF P).subTy ((assemblyCat P).comp ((assemblyCwF P).p ((assemblyCwF P).childrenTy (pi P) I Ah Bt src h X))
        ((assemblyCwF P).p Ah)) X →
    (assemblyCwF P).Tm k ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h))
  | 0, _, _, _, _, I, Ah, Bt, src, h, X, alg, ha => foldProposition I Ah Bt src h X alg ha
  | _ + 1, _, _, _, _, I, Ah, Bt, src, h, X, alg, ha => foldPositive I Ah Bt src h X alg ha

section Wk

variable {ℓI ℓA ℓB : Nat} {Δ Γ : Assembly.{u, w} P} (σ : TrackedMap Δ Γ) (I : Ty ℓI Γ)
  (Ah : Ty ℓA (extAssembly Γ I)) (Bt : Ty ℓB (extAssembly (extAssembly Γ I) Ah))
  (src : Tm ℓI (extAssembly (extAssembly (extAssembly Γ I) Ah) Bt))
  (h : (assemblyCwF P).tp src = (assemblyCwF P).subTy ((assemblyCwF P).positionProj I Ah Bt) I)
  (h' : (assemblyCwF P).tp ((assemblyCwF P).subTm ((assemblyCwF P).wk ((assemblyCwF P).wk ((assemblyCwF P).wk σ I) Ah) Bt) src) =
    (assemblyCwF P).subTy ((assemblyCwF P).positionProj ((assemblyCwF P).subTy σ I) ((assemblyCwF P).subTy ((assemblyCwF P).wk σ I) Ah)
      ((assemblyCwF P).subTy ((assemblyCwF P).wk ((assemblyCwF P).wk σ I) Ah) Bt)) ((assemblyCwF P).subTy σ I))
  {n : Nat} (X : Ty (n + 1) (extAssembly Γ I))
  (alg : (assemblyCwF P).Tm (n + 1) ((assemblyCwF P).argCtx (pi P) I Ah Bt src h X))
  (ha : (assemblyCwF P).tp alg =
    (assemblyCwF P).subTy ((assemblyCat P).comp ((assemblyCwF P).p ((assemblyCwF P).childrenTy (pi P) I Ah Bt src h X))
      ((assemblyCwF P).p Ah)) X)
  (ha' : (assemblyCwF P).tp ((assemblyCwF P).subTm ((assemblyCwF P).wkArg (pi P) σ I Ah Bt src h h' X) alg) =
    (assemblyCwF P).subTy ((assemblyCat P).comp ((assemblyCwF P).p ((assemblyCwF P).childrenTy (pi P) ((assemblyCwF P).subTy σ I)
      ((assemblyCwF P).subTy ((assemblyCwF P).wk σ I) Ah) ((assemblyCwF P).subTy ((assemblyCwF P).wk ((assemblyCwF P).wk σ I) Ah) Bt)
      ((assemblyCwF P).subTm ((assemblyCwF P).wk ((assemblyCwF P).wk ((assemblyCwF P).wk σ I) Ah) Bt) src) h'
      ((assemblyCwF P).subTy ((assemblyCwF P).wk σ I) X))) ((assemblyCwF P).p ((assemblyCwF P).subTy ((assemblyCwF P).wk σ I) Ah)))
      ((assemblyCwF P).subTy ((assemblyCwF P).wk σ I) X))

/-- **The recursion on trees is natural**: along `σ`, the recursion of the substituted data at
`δ` is the recursion at `σ δ`, tree by tree. -/
theorem foldRec_wk (δ : Δ.X) : ∀ (i : (I.1 (σ.f δ)).X)
    (t : Tree (fun i => Ah.1 ⟨σ.f δ, i⟩) (fun i a => Bt.1 ⟨⟨σ.f δ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h (σ.f δ)) i)
    (ht : ∃ v, TreeRealizes (fun i => Ah.1 ⟨σ.f δ, i⟩) (fun i a => Bt.1 ⟨⟨σ.f δ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h (σ.f δ)) i t v),
    HEq (foldRec I Ah Bt src h X alg ha (σ.f δ) i t ht).1
      (foldRec ((assemblyCwF P).subTy σ I) ((assemblyCwF P).subTy ((assemblyCwF P).wk σ I) Ah)
        ((assemblyCwF P).subTy ((assemblyCwF P).wk ((assemblyCwF P).wk σ I) Ah) Bt)
        ((assemblyCwF P).subTm ((assemblyCwF P).wk ((assemblyCwF P).wk ((assemblyCwF P).wk σ I) Ah) Bt) src) h'
        ((assemblyCwF P).subTy ((assemblyCwF P).wk σ I) X)
        ((assemblyCwF P).subTm ((assemblyCwF P).wkArg (pi P) σ I Ah Bt src h h' X) alg) ha' δ i t ht).1 := by
  intro i t
  induction t with
  | sup a f ih =>
    intro ht
    simp only [foldRec]
    refine (castCarrier_heq _ _ _).trans (HEq.trans ?_ (castCarrier_heq _ _ _).symm)
    exact dapp_heq alg.sec (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun b => eq_of_heq (ih b _)))))

end Wk

variable (P)

/-- **Indexed W-types in the natural model of assemblies over `P`.** -/
def inductiveF : (assemblyCwF.{u, w} P).InductiveF (pi P) where
  W I Ah Bt src h := inductiveTy I Ah Bt src h
  supHom I Ah Bt src h := supHom I Ah Bt src h
  supHom_p _ _ _ _ _ := rfl
  fold {_ _ _ k _} I Ah Bt src h X alg ha := foldTm k I Ah Bt src h X alg ha
  tp_fold {_ _ _ k _} _ _ _ _ _ _ _ _ := by cases k <;> rfl
  fold_sup {_ _ _ k _} I Ah Bt src h X alg ha hl := by
    cases k with
    | zero =>
      refine omega_prop_irrel P _ _ ?_
      obtain ⟨Ta, sa, ta⟩ := alg
      change Ta = _ at ha
      subst ha
      rfl
    | succ n => exact foldPositive_sup I Ah Bt src h X alg ha hl
  ind I Ah Bt src h Q m hm := inductionTm I Ah Bt src h Q m hm
  tp_ind _ _ _ _ _ _ _ _ := rfl
  subTy_W _ _ _ _ _ _ _ := rfl
  supHom_wk := by intros; rfl
  subTm_fold {_ _ _ k _ _} σ I Ah Bt src h h' X alg ha ha' := by
    cases k with
    | zero => exact omega_prop_irrel P _ _ rfl
    | succ n =>
      refine Tm.ext' rfl ?_
      rintro ⟨⟨δ, i⟩, ⟨t, ht⟩⟩
      exact foldRec_wk σ I Ah Bt src h h' X alg ha ha' δ i t ht

end Realizability
