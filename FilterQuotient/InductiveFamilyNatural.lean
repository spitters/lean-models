/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.InductiveFamily
import Cwf.InductiveFamilyNatural

/-!
# The filter quotient has inductive families

`filterInductive Wf`: if every model of a family has indexed W-types, so has the filter quotient. The two sides of a naturality
law are given on partial values; they agree on total values by the law of the factor (`supWk_pure`, `foldWk_pure`), hence at
every index where the data are defined (`supWk_at`, `foldWk_at`), and hence on germs (`germSup_wk`, `germFold_wk`). As for the
other formers, no representative of a germ is chosen.
-/

namespace Cwf

universe uI u v w

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C} (P : N.PiF Level.imax) (Wf : N.InductiveF P)

/-- The weakening of the argument context of an indexed family, on partial values
(`CwF.wkArg`). -/
def wkArgPart {ℓI ℓA ℓB k : Nat} (f : PartialValue C.Arrow) (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA))
    (b : PartialValue (N.TypeInContext ℓB)) (s : PartialValue (N.TermInContext ℓI)) (x : PartialValue (N.TypeInContext k)) : PartialValue C.Arrow :=
  compPart (reextPart (childrenTyPart P (N.subTyPart ℓI f i) (N.subTyPart ℓA (wkMPart f i) a)
        (N.subTyPart ℓB (wkMPart (wkMPart f i) a) b) (N.subTmPart ℓI (wkMPart (wkMPart (wkMPart f i) a) b) s)
        (N.subTyPart k (wkMPart f i) x))
      (N.subTyPart (Level.imax ℓB k) (wkMPart (wkMPart f i) a) (childrenTyPart P i a b s x)))
    (wkMPart (wkMPart (wkMPart f i) a) (childrenTyPart P i a b s x))

/-- The left side of the naturality of the constructor, on partial values. -/
def supWkLeftPart {ℓI ℓA ℓB : Nat} (f : PartialValue C.Arrow) (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA))
    (b : PartialValue (N.TypeInContext ℓB)) (s : PartialValue (N.TermInContext ℓI)) : PartialValue C.Arrow :=
  compPart (supPart P Wf (N.subTyPart ℓI f i) (N.subTyPart ℓA (wkMPart f i) a)
      (N.subTyPart ℓB (wkMPart (wkMPart f i) a) b) (N.subTmPart ℓI (wkMPart (wkMPart (wkMPart f i) a) b) s))
    (compPart (reextPart (inductiveTyPart Wf (N.subTyPart ℓI f i) (N.subTyPart ℓA (wkMPart f i) a)
        (N.subTyPart ℓB (wkMPart (wkMPart f i) a) b) (N.subTmPart ℓI (wkMPart (wkMPart (wkMPart f i) a) b) s))
      (N.subTyPart (max 1 (max ℓA ℓB)) (wkMPart f i) (inductiveTyPart Wf i a b s)))
      (wkMPart (wkMPart f i) (inductiveTyPart Wf i a b s)))

/-- The right side of the naturality of the constructor, on partial values. -/
def supWkRightPart {ℓI ℓA ℓB : Nat} (f : PartialValue C.Arrow) (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA))
    (b : PartialValue (N.TypeInContext ℓB)) (s : PartialValue (N.TermInContext ℓI)) : PartialValue C.Arrow :=
  compPart (reextPart (childrenTyPart P (N.subTyPart ℓI f i) (N.subTyPart ℓA (wkMPart f i) a)
        (N.subTyPart ℓB (wkMPart (wkMPart f i) a) b) (N.subTmPart ℓI (wkMPart (wkMPart (wkMPart f i) a) b) s)
        (inductiveTyPart Wf (N.subTyPart ℓI f i) (N.subTyPart ℓA (wkMPart f i) a)
          (N.subTyPart ℓB (wkMPart (wkMPart f i) a) b) (N.subTmPart ℓI (wkMPart (wkMPart (wkMPart f i) a) b) s)))
      (childrenTyPart P (N.subTyPart ℓI f i) (N.subTyPart ℓA (wkMPart f i) a)
        (N.subTyPart ℓB (wkMPart (wkMPart f i) a) b) (N.subTmPart ℓI (wkMPart (wkMPart (wkMPart f i) a) b) s)
        (N.subTyPart (max 1 (max ℓA ℓB)) (wkMPart f i) (inductiveTyPart Wf i a b s))))
    (compPart (wkArgPart P f i a b s (inductiveTyPart Wf i a b s)) (supPart P Wf i a b s))

variable {P Wf}

theorem supWk_pure (hS : Wf.SupNatural) {ℓI ℓA ℓB : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ)
    (I : N.Ty ℓI Γ) (A : N.Ty ℓA (N.ext Γ I)) (B : N.Ty ℓB (N.ext (N.ext Γ I) A))
    (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B)) (h : N.tp s = N.subTy (N.positionProj I A B) I) :
    supWkLeftPart P Wf (PartialValue.pure ⟨Δ, Γ, σ⟩) (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩)
        (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩) (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩) =
      supWkRightPart P Wf (PartialValue.pure ⟨Δ, Γ, σ⟩) (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩)
        (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩) (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩) := by
  have h' := tp_subTm_wk3 σ I A B s h
  unfold supWkLeftPart supWkRightPart wkArgPart
  simp only [subTyPart_pure_rfl, wkMPart_pure, subTmPart_pure_rfl]
  rw [inductiveTyPart_pure I A B s h, inductiveTyPart_pure _ _ _ _ h', supPart_pure I A B s h, supPart_pure _ _ _ _ h']
  simp only [subTyPart_pure_rfl, wkMPart_pure]
  rw [childrenTyPart_pure _ _ _ _ h', childrenTyPart_pure _ _ _ _ h', childrenTyPart_pure I A B s h]
  simp only [subTyPart_pure_rfl, wkMPart_pure]
  rw [reextPart_pure (Wf.subTy_W σ I A B s h h').symm,
    reextPart_pure (congrArg (N.childrenTy P (N.subTy σ I) (N.subTy (N.wk σ I) A)
      (N.subTy (N.wk (N.wk σ I) A) B) (N.subTm (N.wk (N.wk (N.wk σ I) A) B) s) h')
      (Wf.subTy_W σ I A B s h h')).symm,
    reextPart_pure (N.subTy_childrenTy P σ I A B s h h' (Wf.W I A B s h)).symm]
  simp only [compPart_pure_rfl]
  exact congrArg PartialValue.pure (congrArg (fun g => (⟨_, _, g⟩ : C.Arrow)) (hS σ I A B s h h'))

theorem supWk_at (hS : Wf.SupNatural) {ℓI ℓA ℓB : Nat} :
    ∀ (f : C.Arrow) (I : N.TypeInContext ℓI) (A : N.TypeInContext ℓA) (B : N.TypeInContext ℓB) (S : N.TermInContext ℓI)
      (_ : f.2.1 = I.1) (_ : A.1 = N.extTotal I) (_ : B.1 = N.extTotal A)
      (_ : PartialValue.map N.tpTotal (PartialValue.pure S) =
        N.subTyPart ℓI (positionProjPart (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B)) (PartialValue.pure I)),
      supWkLeftPart P Wf (PartialValue.pure f) (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) =
        supWkRightPart P Wf (PartialValue.pure f) (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)
  | ⟨_, _, σ⟩, ⟨_, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨Δs, s⟩, rfl, rfl, rfl, h => by
    rw [childIndexTyPart_pure] at h
    have h' := PartialValue.val_eq h trivial trivial
    obtain rfl : Δs = N.ext (N.ext (N.ext _ I) A) B := congrArg Sigma.fst h'
    exact supWk_pure hS σ I A B s (sigma_eq_snd h')

variable (P Wf)

/-- The left side of the naturality of the recursor, on partial values. -/
def foldWkLeftPart {ℓI ℓA ℓB k : Nat} (f : PartialValue C.Arrow) (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA))
    (b : PartialValue (N.TypeInContext ℓB)) (s : PartialValue (N.TermInContext ℓI)) (x : PartialValue (N.TypeInContext k)) (t : PartialValue (N.TermInContext k)) :
    PartialValue (N.TermInContext k) :=
  N.subTmPart k (compPart (reextPart (inductiveTyPart Wf (N.subTyPart ℓI f i) (N.subTyPart ℓA (wkMPart f i) a)
        (N.subTyPart ℓB (wkMPart (wkMPart f i) a) b) (N.subTmPart ℓI (wkMPart (wkMPart (wkMPart f i) a) b) s))
      (N.subTyPart (max 1 (max ℓA ℓB)) (wkMPart f i) (inductiveTyPart Wf i a b s)))
      (wkMPart (wkMPart f i) (inductiveTyPart Wf i a b s)))
    (foldPart P Wf i a b s x t)

/-- The right side of the naturality of the recursor, on partial values. -/
def foldWkRightPart {ℓI ℓA ℓB k : Nat} (f : PartialValue C.Arrow) (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA))
    (b : PartialValue (N.TypeInContext ℓB)) (s : PartialValue (N.TermInContext ℓI)) (x : PartialValue (N.TypeInContext k)) (t : PartialValue (N.TermInContext k)) :
    PartialValue (N.TermInContext k) :=
  foldPart P Wf (N.subTyPart ℓI f i) (N.subTyPart ℓA (wkMPart f i) a)
    (N.subTyPart ℓB (wkMPart (wkMPart f i) a) b) (N.subTmPart ℓI (wkMPart (wkMPart (wkMPart f i) a) b) s)
    (N.subTyPart k (wkMPart f i) x) (N.subTmPart k (wkArgPart P f i a b s x) t)

variable {P Wf}

/-- The typing of the weakened algebra of an indexed family, in one model. -/
theorem tp_subTm_wkArg {ℓI ℓA ℓB k : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (I : N.Ty ℓI Γ)
    (A : N.Ty ℓA (N.ext Γ I)) (B : N.Ty ℓB (N.ext (N.ext Γ I) A))
    (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B)) (h : N.tp s = N.subTy (N.positionProj I A B) I)
    (h' : N.tp (N.subTm (N.wk (N.wk (N.wk σ I) A) B) s) =
      N.subTy (N.positionProj (N.subTy σ I) (N.subTy (N.wk σ I) A) (N.subTy (N.wk (N.wk σ I) A) B))
        (N.subTy σ I))
    (X : N.Ty k (N.ext Γ I)) (t : N.Tm k (N.argCtx P I A B s h X))
    (ht : N.tp t = N.subTy (C.comp (N.p (N.childrenTy P I A B s h X)) (N.p A)) X) :
    N.tp (N.subTm (N.wkArg P σ I A B s h h' X) t) =
      N.subTy (C.comp (N.p (N.childrenTy P (N.subTy σ I) (N.subTy (N.wk σ I) A)
        (N.subTy (N.wk (N.wk σ I) A) B) (N.subTm (N.wk (N.wk (N.wk σ I) A) B) s) h'
        (N.subTy (N.wk σ I) X))) (N.p (N.subTy (N.wk σ I) A))) (N.subTy (N.wk σ I) X) := by
  have e1 : C.comp (N.wkArg P σ I A B s h h' X) (N.p (N.childrenTy P I A B s h X)) =
      C.comp (N.p (N.childrenTy P (N.subTy σ I) (N.subTy (N.wk σ I) A)
        (N.subTy (N.wk (N.wk σ I) A) B) (N.subTm (N.wk (N.wk (N.wk σ I) A) B) s) h'
        (N.subTy (N.wk σ I) X))) (N.wk (N.wk σ I) A) := by
    rw [wkArg, C.assoc, N.wk_p, ← C.assoc, N.reext_p]
  have e : C.comp (N.wkArg P σ I A B s h h' X)
      (C.comp (N.p (N.childrenTy P I A B s h X)) (N.p A)) =
      C.comp (C.comp (N.p (N.childrenTy P (N.subTy σ I) (N.subTy (N.wk σ I) A)
        (N.subTy (N.wk (N.wk σ I) A) B) (N.subTm (N.wk (N.wk (N.wk σ I) A) B) s) h'
        (N.subTy (N.wk σ I) X))) (N.p (N.subTy (N.wk σ I) A))) (N.wk σ I) := by
    rw [← C.assoc, e1, C.assoc, N.wk_p, C.assoc]
  rw [N.tp_subTm, ht, ← N.subTy_comp, e, N.subTy_comp]

theorem foldWk_pure (hF : Wf.FoldNatural) {ℓI ℓA ℓB k : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ)
    (I : N.Ty ℓI Γ) (A : N.Ty ℓA (N.ext Γ I)) (B : N.Ty ℓB (N.ext (N.ext Γ I) A))
    (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B)) (h : N.tp s = N.subTy (N.positionProj I A B) I)
    (X : N.Ty k (N.ext Γ I)) (t : N.Tm k (N.argCtx P I A B s h X))
    (ht : N.tp t = N.subTy (C.comp (N.p (N.childrenTy P I A B s h X)) (N.p A)) X) :
    foldWkLeftPart P Wf (PartialValue.pure ⟨Δ, Γ, σ⟩) (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩)
        (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩) (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩)
        (PartialValue.pure ⟨N.ext Γ I, X⟩) (PartialValue.pure ⟨N.argCtx P I A B s h X, t⟩) =
      foldWkRightPart P Wf (PartialValue.pure ⟨Δ, Γ, σ⟩) (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩)
        (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩) (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩)
        (PartialValue.pure ⟨N.ext Γ I, X⟩) (PartialValue.pure ⟨N.argCtx P I A B s h X, t⟩) := by
  have h' := tp_subTm_wk3 σ I A B s h
  unfold foldWkLeftPart foldWkRightPart wkArgPart
  simp only [subTyPart_pure_rfl, wkMPart_pure, subTmPart_pure_rfl]
  rw [inductiveTyPart_pure I A B s h, inductiveTyPart_pure _ _ _ _ h', foldPart_pure I A B s h X t ht]
  simp only [subTyPart_pure_rfl, wkMPart_pure]
  rw [childrenTyPart_pure _ _ _ _ h', childrenTyPart_pure I A B s h]
  simp only [subTyPart_pure_rfl, wkMPart_pure]
  rw [reextPart_pure (Wf.subTy_W σ I A B s h h').symm,
    reextPart_pure (N.subTy_childrenTy P σ I A B s h h' X).symm]
  simp only [compPart_pure_rfl, subTmPart_pure_rfl]
  refine Eq.trans ?_ (foldPart_pure _ _ _ _ h' _ (N.subTm (N.wkArg P σ I A B s h h' X) t)
    (tp_subTm_wkArg σ I A B s h h' X t ht)).symm
  exact congrArg PartialValue.pure (congrArg (Sigma.mk _) (hF σ I A B s h h' X t ht _))

theorem foldWk_at (hF : Wf.FoldNatural) {ℓI ℓA ℓB k : Nat} :
    ∀ (f : C.Arrow) (I : N.TypeInContext ℓI) (A : N.TypeInContext ℓA) (B : N.TypeInContext ℓB) (S : N.TermInContext ℓI) (X : N.TypeInContext k)
      (T : N.TermInContext k) (_ : f.2.1 = I.1) (_ : A.1 = N.extTotal I) (_ : B.1 = N.extTotal A)
      (_ : PartialValue.map N.tpTotal (PartialValue.pure S) =
        N.subTyPart ℓI (positionProjPart (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B)) (PartialValue.pure I))
      (_ : X.1 = N.extTotal I)
      (_ : PartialValue.map N.tpTotal (PartialValue.pure T) =
        algebraTyPart P (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) (PartialValue.pure X)),
      foldWkLeftPart P Wf (PartialValue.pure f) (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) (PartialValue.pure X)
          (PartialValue.pure T) =
        foldWkRightPart P Wf (PartialValue.pure f) (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) (PartialValue.pure X)
          (PartialValue.pure T)
  | ⟨_, _, σ⟩, ⟨_, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨Δs, s⟩, ⟨Δx, X⟩, ⟨Δt, t⟩, rfl, rfl, rfl, hS, ex, hT => by
    rw [childIndexTyPart_pure] at hS
    have hS' := PartialValue.val_eq hS trivial trivial
    obtain rfl : Δs = N.ext (N.ext (N.ext _ I) A) B := congrArg Sigma.fst hS'
    obtain rfl : Δx = N.ext _ I := ex
    rw [algebraTyPart_pure I A B s (sigma_eq_snd hS') X] at hT
    have hT' := PartialValue.val_eq hT trivial trivial
    obtain rfl : Δt = N.argCtx P I A B s (sigma_eq_snd hS') X := congrArg Sigma.fst hT'
    exact foldWk_pure hF σ I A B s _ X t (sigma_eq_snd hT')

end CwF

/-! ## Germs -/

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}
  (P : ∀ i, (N i).PiF Level.imax) (Wf : ∀ i, (N i).InductiveF (P i))

/-- The germ of the weakenings of the argument contexts of indexed families (`CwF.wkArg`). -/
def germWkArg {ℓI ℓA ℓB k : Nat} (f : GermHom C F) (Ix : GermTy N F ℓI) (A : GermTy N F ℓA)
    (B : GermTy N F ℓB) (S : GermTm N F ℓI) (X : GermTy N F k) : GermHom C F :=
  germComp (germReext (germChildrenTy P (germSubTy N f Ix) (germSubTy N (germWkM f Ix) A)
        (germSubTy N (germWkM (germWkM f Ix) A) B) (germSubTm N (germWkM (germWkM (germWkM f Ix) A) B) S)
        (germSubTy N (germWkM f Ix) X))
      (germSubTy N (germWkM (germWkM f Ix) A) (germChildrenTy P Ix A B S X)))
    (germWkM (germWkM (germWkM f Ix) A) (germChildrenTy P Ix A B S X))

variable {P Wf}

theorem germSup_wk (hS : ∀ i, (Wf i).SupNatural) {ℓI ℓA ℓB : Nat} {f : GermHom C F}
    {Ix : GermTy N F ℓI} {A : GermTy N F ℓA} {B : GermTy N F ℓB} {S : GermTm N F ℓI} (hf : F.Defined f)
    (Hu : germTgt f = germContext _ Ix) (Ha : germContext _ A = germExt N Ix) (Hb : germContext _ B = germExt N A)
    (Hh : germTp N S = germSubTy N (germComp (germP N B) (germComp (germP N A) (germP N Ix))) Ix) :
    germComp (germSup P Wf (germSubTy N f Ix) (germSubTy N (germWkM f Ix) A)
        (germSubTy N (germWkM (germWkM f Ix) A) B) (germSubTm N (germWkM (germWkM (germWkM f Ix) A) B) S))
      (germComp (germReext (germInductiveTy Wf (germSubTy N f Ix) (germSubTy N (germWkM f Ix) A)
          (germSubTy N (germWkM (germWkM f Ix) A) B) (germSubTm N (germWkM (germWkM (germWkM f Ix) A) B) S))
          (germSubTy N (germWkM f Ix) (germInductiveTy Wf Ix A B S)))
        (germWkM (germWkM f Ix) (germInductiveTy Wf Ix A B S))) =
    germComp (germReext (germChildrenTy P (germSubTy N f Ix) (germSubTy N (germWkM f Ix) A)
          (germSubTy N (germWkM (germWkM f Ix) A) B) (germSubTm N (germWkM (germWkM (germWkM f Ix) A) B) S)
          (germInductiveTy Wf (germSubTy N f Ix) (germSubTy N (germWkM f Ix) A)
            (germSubTy N (germWkM (germWkM f Ix) A) B) (germSubTm N (germWkM (germWkM (germWkM f Ix) A) B) S)))
        (germChildrenTy P (germSubTy N f Ix) (germSubTy N (germWkM f Ix) A)
          (germSubTy N (germWkM (germWkM f Ix) A) B) (germSubTm N (germWkM (germWkM (germWkM f Ix) A) B) S)
          (germSubTy N (germWkM f Ix) (germInductiveTy Wf Ix A B S))))
      (germComp (germWkArg P f Ix A B S (germInductiveTy Wf Ix A B S)) (germSup P Wf Ix A B S)) := by
  revert hf
  induction f using Quotient.inductionOn with
  | h f =>
  induction Ix using Quotient.inductionOn with
  | h x =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h b =>
  induction S using Quotient.inductionOn with
  | h s =>
  intro hf
  refine F.germ_sound (F.mono (F.inter_mem hf (F.inter_mem (F.germ_exact Hu)
    (F.inter_mem (F.germ_exact Ha) (F.inter_mem (F.germ_exact Hb) (F.germ_exact Hh)))))
    fun i ⟨hfi, eu, ea, eb, eh⟩ => ?_)
  have hx : (x i).dom := (PartialValue.dom_iff eu).1 hfi
  have ha : (a i).dom := (PartialValue.dom_iff ea).2 hx
  have hb : (b i).dom := (PartialValue.dom_iff eb).2 ha
  have evu : ((f i).val hfi).2.1 = ((x i).val hx).1 := PartialValue.val_eq eu hfi hx
  have eva : ((a i).val ha).1 = (N i).extTotal ((x i).val hx) := PartialValue.val_eq ea ha hx
  have evb : ((b i).val hb).1 = (N i).extTotal ((a i).val ha) := PartialValue.val_eq eb hb ha
  change PartialValue.map (N i).tpTotal (s i) = (N i).subTyPart ℓI (positionProjPart (x i) (a i) (b i)) (x i) at eh
  have hs : (s i).dom := by
    refine (PartialValue.dom_iff eh).2 ?_
    rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb]
    revert eva evb
    generalize (x i).val hx = X'
    generalize (a i).val ha = A'
    generalize (b i).val hb = B'
    intro eva evb
    obtain ⟨Γ, X'⟩ := X'
    obtain ⟨_, A'⟩ := A'
    obtain ⟨_, B'⟩ := B'
    cases eva
    cases evb
    rw [childIndexTyPart_pure]
    trivial
  show supWkLeftPart (P i) (Wf i) (f i) (x i) (a i) (b i) (s i) =
    supWkRightPart (P i) (Wf i) (f i) (x i) (a i) (b i) (s i)
  rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs] at eh
  rw [pure_of_dom hfi, pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs]
  exact supWk_at (hS i) _ _ _ _ _ evu eva evb eh

theorem germFold_wk (hF : ∀ i, (Wf i).FoldNatural) {ℓI ℓA ℓB k : Nat} {f : GermHom C F}
    {Ix : GermTy N F ℓI} {A : GermTy N F ℓA} {B : GermTy N F ℓB} {S : GermTm N F ℓI} {X : GermTy N F k}
    {T : GermTm N F k} (hf : F.Defined f) (Hu : germTgt f = germContext _ Ix) (Ha : germContext _ A = germExt N Ix)
    (Hb : germContext _ B = germExt N A)
    (Hh : germTp N S = germSubTy N (germComp (germP N B) (germComp (germP N A) (germP N Ix))) Ix)
    (Hx : germContext _ X = germExt N Ix)
    (Ht : germTp N T = germSubTy N (germComp (germP N (germChildrenTy P Ix A B S X)) (germP N A)) X) :
    germSubTm N (germComp (germReext (germInductiveTy Wf (germSubTy N f Ix) (germSubTy N (germWkM f Ix) A)
          (germSubTy N (germWkM (germWkM f Ix) A) B) (germSubTm N (germWkM (germWkM (germWkM f Ix) A) B) S))
          (germSubTy N (germWkM f Ix) (germInductiveTy Wf Ix A B S)))
        (germWkM (germWkM f Ix) (germInductiveTy Wf Ix A B S))) (germFold P Wf Ix A B S X T) =
      germFold P Wf (germSubTy N f Ix) (germSubTy N (germWkM f Ix) A) (germSubTy N (germWkM (germWkM f Ix) A) B)
        (germSubTm N (germWkM (germWkM (germWkM f Ix) A) B) S) (germSubTy N (germWkM f Ix) X)
        (germSubTm N (germWkArg P f Ix A B S X) T) := by
  revert hf
  induction f using Quotient.inductionOn with
  | h f =>
  induction Ix using Quotient.inductionOn with
  | h x =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h b =>
  induction S using Quotient.inductionOn with
  | h s =>
  induction X using Quotient.inductionOn with
  | h y =>
  induction T using Quotient.inductionOn with
  | h t =>
  intro hf
  refine F.germ_sound (F.mono (F.inter_mem hf (F.inter_mem (F.germ_exact Hu)
    (F.inter_mem (F.germ_exact Ha) (F.inter_mem (F.germ_exact Hb) (F.inter_mem (F.germ_exact Hh)
      (F.inter_mem (F.germ_exact Hx) (F.germ_exact Ht)))))))
    fun i ⟨hfi, eu, ea, eb, eh, ey, et⟩ => ?_)
  have hx : (x i).dom := (PartialValue.dom_iff eu).1 hfi
  have ha : (a i).dom := (PartialValue.dom_iff ea).2 hx
  have hb : (b i).dom := (PartialValue.dom_iff eb).2 ha
  have hy : (y i).dom := (PartialValue.dom_iff ey).2 hx
  have evu : ((f i).val hfi).2.1 = ((x i).val hx).1 := PartialValue.val_eq eu hfi hx
  have eva : ((a i).val ha).1 = (N i).extTotal ((x i).val hx) := PartialValue.val_eq ea ha hx
  have evb : ((b i).val hb).1 = (N i).extTotal ((a i).val ha) := PartialValue.val_eq eb hb ha
  have evy : ((y i).val hy).1 = (N i).extTotal ((x i).val hx) := PartialValue.val_eq ey hy hx
  change PartialValue.map (N i).tpTotal (s i) = (N i).subTyPart ℓI (positionProjPart (x i) (a i) (b i)) (x i) at eh
  change PartialValue.map (N i).tpTotal (t i) = algebraTyPart (P i) (x i) (a i) (b i) (s i) (y i) at et
  have hs : (s i).dom := by
    refine (PartialValue.dom_iff eh).2 ?_
    rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb]
    revert eva evb
    generalize (x i).val hx = X'
    generalize (a i).val ha = A'
    generalize (b i).val hb = B'
    intro eva evb
    obtain ⟨Γ, X'⟩ := X'
    obtain ⟨_, A'⟩ := A'
    obtain ⟨_, B'⟩ := B'
    cases eva
    cases evb
    rw [childIndexTyPart_pure]
    trivial
  rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs] at eh
  have ht : (t i).dom := by
    refine (PartialValue.dom_iff et).2 ?_
    rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs, pure_of_dom hy]
    revert eva evb evy eh
    generalize (x i).val hx = X'
    generalize (a i).val ha = A'
    generalize (b i).val hb = B'
    generalize (s i).val hs = S'
    generalize (y i).val hy = Y'
    intro eva evb evy eh
    obtain ⟨Γ, X'⟩ := X'
    obtain ⟨_, A'⟩ := A'
    obtain ⟨_, B'⟩ := B'
    obtain ⟨Δs, S'⟩ := S'
    obtain ⟨Δy, Y'⟩ := Y'
    cases eva
    cases evb
    rw [childIndexTyPart_pure] at eh
    have eh' := PartialValue.val_eq eh trivial trivial
    obtain rfl : Δs = (N i).ext ((N i).ext ((N i).ext Γ X') A') B' := congrArg Sigma.fst eh'
    obtain rfl : Δy = (N i).ext Γ X' := evy
    rw [algebraTyPart_pure X' A' B' S' (sigma_eq_snd eh')]
    trivial
  rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs, pure_of_dom hy,
    pure_of_dom ht] at et
  show foldWkLeftPart (P i) (Wf i) (f i) (x i) (a i) (b i) (s i) (y i) (t i) =
    foldWkRightPart (P i) (Wf i) (f i) (x i) (a i) (b i) (s i) (y i) (t i)
  rw [pure_of_dom hfi, pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs,
    pure_of_dom hy, pure_of_dom ht]
  exact foldWk_at (hF i) _ _ _ _ _ _ _ evu eva evb eh evy et

end SetFilter

namespace CwF

open SetFilter

variable {I : Type uI} {C : I → Cat.{u, v}} {N : ∀ i, CwF.{u, v, w} (C i)} {F : SetFilter I}
  {P : ∀ i, (N i).PiF Level.imax}

/-- **Indexed W-types of the filter quotient**: the germs of the componentwise
indexed W-types, with the constructor, the recursor, `ι` and induction componentwise on partial
values, and the type former natural in the context. -/
def filterInductive (Wf : ∀ i, (N i).InductiveF (P i)) : (filterCwF N F).InductiveF (filterPi P) where
  W Ix A B src h := filterInductiveTy Wf Ix A B src h
  supHom Ix A B src h := filterSup Wf Ix A B src h
  supHom_p Ix A B src h := filterSup_p Wf Ix A B src h
  fold Ix A B src h X alg ha := filterFold Wf Ix A B src h X alg ha
  tp_fold Ix A B src h X alg ha := filterFold_tp Wf Ix A B src h X alg ha
  fold_sup {_ _ _ _ Γ} Ix A B _ h X _ ha _ := Subtype.ext
    (germFold_sup (F.defined_of_map_eq Ix.2 Γ.2) A.2 B.2 (congrArg Subtype.val h) X.2
      (congrArg Subtype.val ha))
  ind {_ _ _ Γ} Ix A B src h Q m hm := ⟨germInduction P Wf Ix.1 A.1 B.1 src.1 Q.1 m.1,
    (germInduction_fst_tp (F.defined_of_map_eq Ix.2 Γ.2) A.2 B.2 (congrArg Subtype.val h) Q.2
      (congrArg Subtype.val hm)).1⟩
  tp_ind {_ _ _ Γ} Ix A B _ h Q _ hm := Subtype.ext
    (germInduction_fst_tp (F.defined_of_map_eq Ix.2 Γ.2) A.2 B.2 (congrArg Subtype.val h) Q.2
      (congrArg Subtype.val hm)).2
  subTy_W σ Ix A B src h h' := filterInductive_subTy Wf σ Ix A B src h h'
  supHom_wk {_ _ _ Δ _} σ Ix A B _ h _ := Subtype.ext (germSup_wk (fun i => (Wf i).supNatural)
    (F.defined_of_map_eq σ.2.1 Δ.2) (σ.2.2.trans Ix.2.symm) A.2 B.2 (congrArg Subtype.val h))
  subTm_fold {_ _ _ _ Δ _} σ Ix A B _ h _ X _ ha _ := Subtype.ext
    (germFold_wk (fun i => (Wf i).foldNatural) (F.defined_of_map_eq σ.2.1 Δ.2)
      (σ.2.2.trans Ix.2.symm) A.2 B.2 (congrArg Subtype.val h) X.2 (congrArg Subtype.val ha))

end CwF

end Cwf
