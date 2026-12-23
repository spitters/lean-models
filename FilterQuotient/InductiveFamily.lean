/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.Comparison
import Cwf.InductiveFamily

/-!
# Inductive families in the filter quotient

Let every model of a family have indexed W-types `Wf i`. The operations of the indexed W-types of the filter quotient are
those of the factors at each index, on germs of partial values. They are defined where the contexts match and the index of the
children and the algebra have their types:

* the type former `filterInductiveTy`, natural in the context (`filterInductive_subTy`);
* the constructor `filterSup`, a morphism over the context of the indices (`filterSup_p`);
* the recursor `filterFold`, with its type (`filterFold_tp`) and its computation rule (`germFold_sup`);
* induction into propositions (`germInduction_fst_tp`).

The derived constructions have versions on partial values (`childIndexHomPart`, `childrenTyPart`, `childHomPart`, …) that agree
with the constructions of a factor on total values (`…_pure`).
-/

namespace Cwf

universe uI u v w z

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C} {P : N.PiF Level.imax} (Wf : N.InductiveF P)

/-- The type of the child index, at one index. -/
def childIndexTyVal {ℓI ℓA ℓB : Nat} : (I : N.TypeInContext ℓI) → (A : N.TypeInContext ℓA) → (B : N.TypeInContext ℓB) →
    A.1 = N.extTotal I → B.1 = N.extTotal A → N.TypeInContext ℓI
  | ⟨_, I⟩, ⟨_, A⟩, ⟨_, B⟩, rfl, rfl => ⟨_, N.subTy (N.positionProj I A B) I⟩

/-- The indexed W-type along the equations of the contexts and the typing of the child index. -/
def inductiveTyVal {ℓI ℓA ℓB : Nat} : (I : N.TypeInContext ℓI) → (A : N.TypeInContext ℓA) → (B : N.TypeInContext ℓB) →
    (S : N.TermInContext ℓI) → (e1 : A.1 = N.extTotal I) → (e2 : B.1 = N.extTotal A) →
    S.1 = (childIndexTyVal I A B e1 e2).1 → N.tpTotal S = childIndexTyVal I A B e1 e2 → N.TypeInContext (max 1 (max ℓA ℓB))
  | ⟨Γ, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨_, s⟩, rfl, rfl, rfl, h => ⟨N.ext Γ I, Wf.W I A B s (sigma_eq_snd h)⟩

/-- The indexed W-type, defined where the equations hold. -/
def inductiveTyTotal {ℓI ℓA ℓB : Nat} (I : N.TypeInContext ℓI) (A : N.TypeInContext ℓA) (B : N.TypeInContext ℓB) (S : N.TermInContext ℓI) :
    PartialValue (N.TypeInContext (max 1 (max ℓA ℓB))) :=
  ⟨∃ (e1 : A.1 = N.extTotal I) (e2 : B.1 = N.extTotal A) (_ : S.1 = (childIndexTyVal I A B e1 e2).1),
      N.tpTotal S = childIndexTyVal I A B e1 e2,
    fun h => inductiveTyVal Wf I A B S h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd⟩

/-- The indexed W-type of partial values. -/
def inductiveTyPart {ℓI ℓA ℓB : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) : PartialValue (N.TypeInContext (max 1 (max ℓA ℓB))) :=
  PartialValue.bind₄ i a b s (inductiveTyTotal Wf)

/-- The projection from the positions to the context, on partial values. -/
def positionProjPart {ℓI ℓA ℓB : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB)) :
    PartialValue C.Arrow :=
  compPart (PartialValue.map N.pTotal b) (compPart (PartialValue.map N.pTotal a) (PartialValue.map N.pTotal i))

variable {Wf}

theorem childIndexTyPart_pure {ℓI ℓA ℓB : Nat} {Γ : C.Obj} (I : N.Ty ℓI Γ) (A : N.Ty ℓA (N.ext Γ I))
    (B : N.Ty ℓB (N.ext (N.ext Γ I) A)) :
    N.subTyPart ℓI (positionProjPart (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩)
      (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩)) (PartialValue.pure ⟨Γ, I⟩) =
      PartialValue.pure (⟨N.ext (N.ext (N.ext Γ I) A) B, N.subTy (N.positionProj I A B) I⟩ : N.TypeInContext ℓI) := by
  unfold positionProjPart
  simp only [PartialValue.map_pure, pTotal, compPart_pure_rfl, subTyPart_pure_rfl]

theorem inductiveTyPart_pure {ℓI ℓA ℓB : Nat} {Γ : C.Obj} (I : N.Ty ℓI Γ) (A : N.Ty ℓA (N.ext Γ I))
    (B : N.Ty ℓB (N.ext (N.ext Γ I) A)) (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B))
    (h : N.tp s = N.subTy (N.positionProj I A B) I) :
    inductiveTyPart Wf (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩) (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩)
        (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩) =
      PartialValue.pure (⟨N.ext Γ I, Wf.W I A B s h⟩ : N.TypeInContext (max 1 (max ℓA ℓB))) :=
  PartialValue.ext ⟨fun _ => trivial,
    fun _ => ⟨trivial, trivial, trivial, trivial, rfl, rfl, rfl, congrArg (Sigma.mk _) h⟩⟩
    fun _ _ => rfl

theorem inductiveTyPart_at {ℓI ℓA ℓB : Nat} :
    ∀ (I : N.TypeInContext ℓI) (A : N.TypeInContext ℓA) (B : N.TypeInContext ℓB) (S : N.TermInContext ℓI) (_ : A.1 = N.extTotal I)
      (_ : B.1 = N.extTotal A)
      (_ : PartialValue.map N.tpTotal (PartialValue.pure S) =
        N.subTyPart ℓI (positionProjPart (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B)) (PartialValue.pure I)),
      PartialValue.map Sigma.fst (inductiveTyPart Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)) =
        PartialValue.map N.extTotal (PartialValue.pure I)
  | ⟨Γ, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨Δ, s⟩, rfl, rfl, h => by
    rw [childIndexTyPart_pure] at h
    have h' := PartialValue.val_eq h trivial trivial
    obtain rfl : Δ = N.ext (N.ext (N.ext Γ I) A) B := congrArg Sigma.fst h'
    rw [inductiveTyPart_pure I A B s (sigma_eq_snd h')]
    rfl

/-- The typing of the child index carried along the triple weakening, in one model. -/
theorem tp_subTm_wk3 {ℓI ℓA ℓB : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (I : N.Ty ℓI Γ)
    (A : N.Ty ℓA (N.ext Γ I)) (B : N.Ty ℓB (N.ext (N.ext Γ I) A))
    (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B)) (h : N.tp s = N.subTy (N.positionProj I A B) I) :
    N.tp (N.subTm (N.wk (N.wk (N.wk σ I) A) B) s) =
      N.subTy (N.positionProj (N.subTy σ I) (N.subTy (N.wk σ I) A) (N.subTy (N.wk (N.wk σ I) A) B))
        (N.subTy σ I) := by
  have e : C.comp (N.wk (N.wk (N.wk σ I) A) B) (N.positionProj I A B) =
      C.comp (N.positionProj (N.subTy σ I) (N.subTy (N.wk σ I) A) (N.subTy (N.wk (N.wk σ I) A) B)) σ := by
    simp only [positionProj, C.assoc, wk_p_assoc, N.wk_p]
  rw [N.tp_subTm, h, ← N.subTy_comp, e, N.subTy_comp]

theorem inductiveTy_sub_pure {ℓI ℓA ℓB : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (I : N.Ty ℓI Γ)
    (A : N.Ty ℓA (N.ext Γ I)) (B : N.Ty ℓB (N.ext (N.ext Γ I) A))
    (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B)) (h : N.tp s = N.subTy (N.positionProj I A B) I) :
    N.subTyPart (max 1 (max ℓA ℓB)) (wkMPart (PartialValue.pure ⟨Δ, Γ, σ⟩) (PartialValue.pure ⟨Γ, I⟩))
        (inductiveTyPart Wf (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩) (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩)
          (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩)) =
      inductiveTyPart Wf (N.subTyPart ℓI (PartialValue.pure ⟨Δ, Γ, σ⟩) (PartialValue.pure ⟨Γ, I⟩))
        (N.subTyPart ℓA (wkMPart (PartialValue.pure ⟨Δ, Γ, σ⟩) (PartialValue.pure ⟨Γ, I⟩)) (PartialValue.pure ⟨N.ext Γ I, A⟩))
        (N.subTyPart ℓB (wkMPart (wkMPart (PartialValue.pure ⟨Δ, Γ, σ⟩) (PartialValue.pure ⟨Γ, I⟩)) (PartialValue.pure ⟨N.ext Γ I, A⟩))
          (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩))
        (N.subTmPart ℓI (wkMPart (wkMPart (wkMPart (PartialValue.pure ⟨Δ, Γ, σ⟩) (PartialValue.pure ⟨Γ, I⟩))
          (PartialValue.pure ⟨N.ext Γ I, A⟩)) (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩))
          (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩)) := by
  rw [inductiveTyPart_pure I A B s h, wkMPart_pure, subTyPart_pure_rfl, subTyPart_pure_rfl, subTyPart_pure_rfl, wkMPart_pure,
    subTyPart_pure_rfl, wkMPart_pure, subTmPart_pure_rfl, inductiveTyPart_pure _ _ _ _ (tp_subTm_wk3 σ I A B s h)]
  exact congrArg PartialValue.pure (congrArg (Sigma.mk _) (Wf.subTy_W σ I A B s h _))

theorem inductiveTy_sub_at {ℓI ℓA ℓB : Nat} :
    ∀ (f : C.Arrow) (I : N.TypeInContext ℓI) (A : N.TypeInContext ℓA) (B : N.TypeInContext ℓB) (S : N.TermInContext ℓI)
      (_ : f.2.1 = I.1) (_ : A.1 = N.extTotal I) (_ : B.1 = N.extTotal A)
      (_ : PartialValue.map N.tpTotal (PartialValue.pure S) =
        N.subTyPart ℓI (positionProjPart (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B)) (PartialValue.pure I)),
      N.subTyPart (max 1 (max ℓA ℓB)) (wkMPart (PartialValue.pure f) (PartialValue.pure I))
          (inductiveTyPart Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)) =
        inductiveTyPart Wf (N.subTyPart ℓI (PartialValue.pure f) (PartialValue.pure I))
          (N.subTyPart ℓA (wkMPart (PartialValue.pure f) (PartialValue.pure I)) (PartialValue.pure A))
          (N.subTyPart ℓB (wkMPart (wkMPart (PartialValue.pure f) (PartialValue.pure I)) (PartialValue.pure A)) (PartialValue.pure B))
          (N.subTmPart ℓI (wkMPart (wkMPart (wkMPart (PartialValue.pure f) (PartialValue.pure I)) (PartialValue.pure A)) (PartialValue.pure B))
            (PartialValue.pure S))
  | ⟨_, _, σ⟩, ⟨_, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨Δs, s⟩, rfl, rfl, rfl, h => by
    rw [childIndexTyPart_pure] at h
    have h' := PartialValue.val_eq h trivial trivial
    obtain rfl : Δs = N.ext (N.ext (N.ext _ I) A) B := congrArg Sigma.fst h'
    exact inductiveTy_sub_pure σ I A B s (sigma_eq_snd h')

end CwF

/-! ## Germs -/

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}
  {P : ∀ i, (N i).PiF Level.imax} (Wf : ∀ i, (N i).InductiveF (P i))

/-- The germ of indexed W-types. -/
def germInductiveTy {ℓI ℓA ℓB : Nat} (Ix : GermTy N F ℓI) (A : GermTy N F ℓA) (B : GermTy N F ℓB) (S : GermTm N F ℓI) :
    GermTy N F (max 1 (max ℓA ℓB)) :=
  Germ.map₄ F (fun i => inductiveTyPart (Wf i)) Ix A B S

variable {Wf}

theorem germContext_germInductiveTy {ℓI ℓA ℓB : Nat} {Ix : GermTy N F ℓI} {A : GermTy N F ℓA} {B : GermTy N F ℓB}
    {S : GermTm N F ℓI} (hI : F.Defined Ix) (Ha : germContext _ A = germExt N Ix) (Hb : germContext _ B = germExt N A)
    (Hh : germTp N S = germSubTy N (germComp (germP N B) (germComp (germP N A) (germP N Ix))) Ix) :
    germContext _ (germInductiveTy Wf Ix A B S) = germExt N Ix := by
  revert hI
  induction Ix using Quotient.inductionOn with
  | h x =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h b =>
  induction S using Quotient.inductionOn with
  | h s =>
  intro hI
  refine F.germ_sound (F.mono (F.inter_mem hI (F.inter_mem (F.germ_exact Ha)
    (F.inter_mem (F.germ_exact Hb) (F.germ_exact Hh)))) fun i ⟨hx, ea, eb, eh⟩ => ?_)
  have ha : (a i).dom := (PartialValue.dom_iff ea).2 hx
  have hb : (b i).dom := (PartialValue.dom_iff eb).2 ha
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
  show PartialValue.map Sigma.fst (inductiveTyPart (Wf i) (x i) (a i) (b i) (s i)) = PartialValue.map (N i).extTotal (x i)
  rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs] at eh
  rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs]
  exact inductiveTyPart_at _ _ _ _ eva evb eh

theorem germInductiveTy_sub {ℓI ℓA ℓB : Nat} {f : GermHom C F} {Ix : GermTy N F ℓI} {A : GermTy N F ℓA}
    {B : GermTy N F ℓB} {S : GermTm N F ℓI} (hf : F.Defined f) (Hu : germTgt f = germContext _ Ix)
    (Ha : germContext _ A = germExt N Ix) (Hb : germContext _ B = germExt N A)
    (Hh : germTp N S = germSubTy N (germComp (germP N B) (germComp (germP N A) (germP N Ix))) Ix) :
    germSubTy N (germWkM f Ix) (germInductiveTy Wf Ix A B S) =
      germInductiveTy Wf (germSubTy N f Ix) (germSubTy N (germWkM f Ix) A) (germSubTy N (germWkM (germWkM f Ix) A) B)
        (germSubTm N (germWkM (germWkM (germWkM f Ix) A) B) S) := by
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
  show (N i).subTyPart (max 1 (max ℓA ℓB)) (wkMPart (f i) (x i)) (inductiveTyPart (Wf i) (x i) (a i) (b i) (s i)) =
    inductiveTyPart (Wf i) ((N i).subTyPart ℓI (f i) (x i)) ((N i).subTyPart ℓA (wkMPart (f i) (x i)) (a i))
      ((N i).subTyPart ℓB (wkMPart (wkMPart (f i) (x i)) (a i)) (b i))
      ((N i).subTmPart ℓI (wkMPart (wkMPart (wkMPart (f i) (x i)) (a i)) (b i)) (s i))
  rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs] at eh
  rw [pure_of_dom hfi, pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs]
  exact inductiveTy_sub_at _ _ _ _ _ evu eva evb eh

end SetFilter

namespace CwF

open SetFilter

variable {I : Type uI} {C : I → Cat.{u, v}} {N : ∀ i, CwF.{u, v, w} (C i)} {F : SetFilter I}
  {P : ∀ i, (N i).PiF Level.imax}

/-- **The type former of the indexed W-types of the filter quotient**: the germ of
the componentwise indexed W-types (the field `W` of `CwF.InductiveF`). -/
def filterInductiveTy (Wf : ∀ i, (N i).InductiveF (P i)) {ℓI ℓA ℓB : Nat} {Γ : (Cat.filterCat C F).Obj}
    (Ix : (filterCwF N F).Ty ℓI Γ) (A : (filterCwF N F).Ty ℓA ((filterCwF N F).ext Γ Ix))
    (B : (filterCwF N F).Ty ℓB ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) A))
    (src : (filterCwF N F).Tm ℓI
      ((filterCwF N F).ext ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) A) B))
    (h : (filterCwF N F).tp src = (filterCwF N F).subTy ((filterCwF N F).positionProj Ix A B) Ix) :
    (filterCwF N F).Ty (max 1 (max ℓA ℓB)) ((filterCwF N F).ext Γ Ix) :=
  ⟨germInductiveTy Wf Ix.1 A.1 B.1 src.1,
    germContext_germInductiveTy (F.defined_of_map_eq Ix.2 Γ.2) A.2 B.2 (congrArg Subtype.val h)⟩

/-- **The type former of the indexed W-types is natural** (the field `subTy_W` of `CwF.InductiveF`). -/
theorem filterInductive_subTy (Wf : ∀ i, (N i).InductiveF (P i)) {ℓI ℓA ℓB : Nat}
    {Δ Γ : (Cat.filterCat C F).Obj} (σ : (Cat.filterCat C F).Hom Δ Γ)
    (Ix : (filterCwF N F).Ty ℓI Γ) (A : (filterCwF N F).Ty ℓA ((filterCwF N F).ext Γ Ix))
    (B : (filterCwF N F).Ty ℓB ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) A))
    (src : (filterCwF N F).Tm ℓI
      ((filterCwF N F).ext ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) A) B))
    (h : (filterCwF N F).tp src = (filterCwF N F).subTy ((filterCwF N F).positionProj Ix A B) Ix)
    (h' : (filterCwF N F).tp ((filterCwF N F).subTm ((filterCwF N F).wk
        ((filterCwF N F).wk ((filterCwF N F).wk σ Ix) A) B) src) =
      (filterCwF N F).subTy ((filterCwF N F).positionProj ((filterCwF N F).subTy σ Ix)
        ((filterCwF N F).subTy ((filterCwF N F).wk σ Ix) A)
        ((filterCwF N F).subTy ((filterCwF N F).wk ((filterCwF N F).wk σ Ix) A) B))
        ((filterCwF N F).subTy σ Ix)) :
    (filterCwF N F).subTy ((filterCwF N F).wk σ Ix) (filterInductiveTy Wf Ix A B src h) =
      filterInductiveTy Wf ((filterCwF N F).subTy σ Ix)
        ((filterCwF N F).subTy ((filterCwF N F).wk σ Ix) A)
        ((filterCwF N F).subTy ((filterCwF N F).wk ((filterCwF N F).wk σ Ix) A) B)
        ((filterCwF N F).subTm ((filterCwF N F).wk ((filterCwF N F).wk
          ((filterCwF N F).wk σ Ix) A) B) src) h' :=
  Subtype.ext (germInductiveTy_sub (F.defined_of_map_eq σ.2.1 Δ.2) (σ.2.2.trans Ix.2.symm) A.2 B.2
    (congrArg Subtype.val h))

end CwF

/-! ## Six-argument binding and germ maps -/

namespace PartialValue

variable {β₁ : Type z} {β₂ : Type z} {β₃ : Type z} {β₄ : Type z} {β₅ : Type z} {β₆ : Type z}
  {γ : Type z}

/-- Binding six partial values along a partial function. -/
def bind₆ (x₁ : PartialValue β₁) (x₂ : PartialValue β₂) (x₃ : PartialValue β₃) (x₄ : PartialValue β₄) (x₅ : PartialValue β₅) (x₆ : PartialValue β₆)
    (f : β₁ → β₂ → β₃ → β₄ → β₅ → β₆ → PartialValue γ) : PartialValue γ :=
  ⟨∃ (h₁ : x₁.dom) (h₂ : x₂.dom) (h₃ : x₃.dom) (h₄ : x₄.dom) (h₅ : x₅.dom) (h₆ : x₆.dom),
      (f (x₁.val h₁) (x₂.val h₂) (x₃.val h₃) (x₄.val h₄) (x₅.val h₅) (x₆.val h₆)).dom,
    fun h => (f (x₁.val h.fst) (x₂.val h.snd.fst) (x₃.val h.snd.snd.fst)
      (x₄.val h.snd.snd.snd.fst) (x₅.val h.snd.snd.snd.snd.fst)
      (x₆.val h.snd.snd.snd.snd.snd.fst)).val h.snd.snd.snd.snd.snd.snd⟩

end PartialValue

namespace SetFilter

variable {I : Type uI} (F : SetFilter I)

/-- The componentwise map of germs along a family of six-argument functions. -/
def Germ.map₆ {β₁ β₂ β₃ β₄ β₅ β₆ γ : I → Type z}
    (φ : ∀ i, β₁ i → β₂ i → β₃ i → β₄ i → β₅ i → β₆ i → γ i) (x₁ : F.Germ β₁) (x₂ : F.Germ β₂)
    (x₃ : F.Germ β₃) (x₄ : F.Germ β₄) (x₅ : F.Germ β₅) (x₆ : F.Germ β₆) : F.Germ γ :=
  Germ.map₂ F (fun _ f d => f d) (Germ.map₂ F (fun _ f d => f d)
    (Germ.map₄ F (fun i b c d e => φ i b c d e) x₁ x₂ x₃ x₄) x₅) x₆

end SetFilter

/-! ## The constructor at one index -/

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C} (P : N.PiF Level.imax) (Wf : N.InductiveF P)

/-- The index of the child at a position, on partial values (`CwF.childIndexHom`). -/
def childIndexHomPart {ℓI ℓA ℓB : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) : PartialValue C.Arrow :=
  N.pairPart (positionProjPart i a b) s i

/-- The type of the children at a shape, on partial values (`CwF.childrenTy`). -/
def childrenTyPart {ℓI ℓA ℓB k : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) (x : PartialValue (N.TypeInContext k)) : PartialValue (N.TypeInContext (Level.imax ℓB k)) :=
  PiPart P b (N.subTyPart k (childIndexHomPart i a b s) x)

/-- The constructor of the indexed W-type, at one index. -/
def supVal {ℓI ℓA ℓB : Nat} : (I : N.TypeInContext ℓI) → (A : N.TypeInContext ℓA) → (B : N.TypeInContext ℓB) →
    (S : N.TermInContext ℓI) → (e1 : A.1 = N.extTotal I) → (e2 : B.1 = N.extTotal A) →
    S.1 = (childIndexTyVal I A B e1 e2).1 → N.tpTotal S = childIndexTyVal I A B e1 e2 → C.Arrow
  | ⟨Γ, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨_, s⟩, rfl, rfl, rfl, h =>
    ⟨N.argCtx P I A B s (sigma_eq_snd h) (Wf.W I A B s (sigma_eq_snd h)),
      N.ext (N.ext Γ I) (Wf.W I A B s (sigma_eq_snd h)), Wf.supHom I A B s (sigma_eq_snd h)⟩

/-- The constructor of partial values. -/
def supPart {ℓI ℓA ℓB : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) : PartialValue C.Arrow :=
  PartialValue.bind₄ i a b s fun I A B S =>
    ⟨∃ (e1 : A.1 = N.extTotal I) (e2 : B.1 = N.extTotal A) (_ : S.1 = (childIndexTyVal I A B e1 e2).1),
        N.tpTotal S = childIndexTyVal I A B e1 e2,
      fun h => supVal P Wf I A B S h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd⟩

variable {P Wf}

theorem childIndexHomPart_pure {ℓI ℓA ℓB : Nat} {Γ : C.Obj} (I : N.Ty ℓI Γ) (A : N.Ty ℓA (N.ext Γ I))
    (B : N.Ty ℓB (N.ext (N.ext Γ I) A)) (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B))
    (h : N.tp s = N.subTy (N.positionProj I A B) I) :
    childIndexHomPart (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩) (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩)
        (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩) =
      PartialValue.pure (⟨N.ext (N.ext (N.ext Γ I) A) B, N.ext Γ I, N.childIndexHom I A B s h⟩ : C.Arrow) := by
  unfold childIndexHomPart positionProjPart
  simp only [PartialValue.map_pure, pTotal, compPart_pure_rfl]
  exact pairPart_pure_rfl _ _ _ h

theorem childrenTyPart_pure {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : N.Ty ℓI Γ) (A : N.Ty ℓA (N.ext Γ I))
    (B : N.Ty ℓB (N.ext (N.ext Γ I) A)) (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B))
    (h : N.tp s = N.subTy (N.positionProj I A B) I) (X : N.Ty k (N.ext Γ I)) :
    childrenTyPart P (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩) (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩)
        (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩) (PartialValue.pure ⟨N.ext Γ I, X⟩) =
      PartialValue.pure (⟨N.ext (N.ext Γ I) A, N.childrenTy P I A B s h X⟩ : N.TypeInContext (Level.imax ℓB k)) := by
  unfold childrenTyPart
  rw [childIndexHomPart_pure I A B s h, subTyPart_pure_rfl]
  exact PiPart_pure_rfl _ _

theorem supPart_pure {ℓI ℓA ℓB : Nat} {Γ : C.Obj} (I : N.Ty ℓI Γ) (A : N.Ty ℓA (N.ext Γ I))
    (B : N.Ty ℓB (N.ext (N.ext Γ I) A)) (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B))
    (h : N.tp s = N.subTy (N.positionProj I A B) I) :
    supPart P Wf (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩) (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩)
        (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩) =
      PartialValue.pure (⟨N.argCtx P I A B s h (Wf.W I A B s h), N.ext (N.ext Γ I) (Wf.W I A B s h),
        Wf.supHom I A B s h⟩ : C.Arrow) :=
  PartialValue.ext ⟨fun _ => trivial,
    fun _ => ⟨trivial, trivial, trivial, trivial, rfl, rfl, rfl, congrArg (Sigma.mk _) h⟩⟩
    fun _ _ => rfl

/-- The source, target and display of the constructor, at an index where the inputs are
defined. -/
theorem supPart_at {ℓI ℓA ℓB : Nat} :
    ∀ (I : N.TypeInContext ℓI) (A : N.TypeInContext ℓA) (B : N.TypeInContext ℓB) (S : N.TermInContext ℓI) (_ : A.1 = N.extTotal I)
      (_ : B.1 = N.extTotal A)
      (_ : PartialValue.map N.tpTotal (PartialValue.pure S) =
        N.subTyPart ℓI (positionProjPart (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B)) (PartialValue.pure I)),
      PartialValue.map Arrow.src (supPart P Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)) =
          PartialValue.map N.extTotal (childrenTyPart P (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)
            (inductiveTyPart Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S))) ∧
        PartialValue.map Arrow.tgt (supPart P Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)) =
          PartialValue.map N.extTotal (inductiveTyPart Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)) ∧
        compPart (supPart P Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S))
            (PartialValue.map N.pTotal (inductiveTyPart Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S))) =
          compPart (PartialValue.map N.pTotal (childrenTyPart P (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)
            (inductiveTyPart Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)))) (PartialValue.map N.pTotal (PartialValue.pure A))
  | ⟨Γ, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨Δ, s⟩, rfl, rfl, h => by
    rw [childIndexTyPart_pure] at h
    have h' := PartialValue.val_eq h trivial trivial
    obtain rfl : Δ = N.ext (N.ext (N.ext Γ I) A) B := congrArg Sigma.fst h'
    rw [supPart_pure I A B s (sigma_eq_snd h'), inductiveTyPart_pure I A B s (sigma_eq_snd h'),
      childrenTyPart_pure I A B s (sigma_eq_snd h')]
    refine ⟨rfl, rfl, ?_⟩
    simp only [PartialValue.map_pure, pTotal, compPart_pure_rfl]
    exact congrArg PartialValue.pure (congrArg (fun g => (⟨_, _, g⟩ : C.Arrow))
      (Wf.supHom_p I A B s (sigma_eq_snd h')))

end CwF

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}
  (P : ∀ i, (N i).PiF Level.imax) (Wf : ∀ i, (N i).InductiveF (P i))

/-- The germ of the index of the child at a position (`CwF.childIndexHom`). -/
def germChildIndexHom {ℓI ℓA ℓB : Nat} (Ix : GermTy N F ℓI) (A : GermTy N F ℓA) (B : GermTy N F ℓB)
    (S : GermTm N F ℓI) : GermHom C F :=
  germPair N (germComp (germP N B) (germComp (germP N A) (germP N Ix))) S Ix

/-- The germ of the types of the children (`CwF.childrenTy`). -/
def germChildrenTy {ℓI ℓA ℓB k : Nat} (Ix : GermTy N F ℓI) (A : GermTy N F ℓA) (B : GermTy N F ℓB)
    (S : GermTm N F ℓI) (X : GermTy N F k) : GermTy N F (Level.imax ℓB k) :=
  germPi P B (germSubTy N (germChildIndexHom Ix A B S) X)

/-- The germ of constructors. -/
def germSup {ℓI ℓA ℓB : Nat} (Ix : GermTy N F ℓI) (A : GermTy N F ℓA) (B : GermTy N F ℓB)
    (S : GermTm N F ℓI) : GermHom C F :=
  Germ.map₄ F (fun i => supPart (P i) (Wf i)) Ix A B S

variable {P Wf}

theorem germSup_laws {ℓI ℓA ℓB : Nat} {Ix : GermTy N F ℓI} {A : GermTy N F ℓA} {B : GermTy N F ℓB}
    {S : GermTm N F ℓI} (hI : F.Defined Ix) (Ha : germContext _ A = germExt N Ix) (Hb : germContext _ B = germExt N A)
    (Hh : germTp N S = germSubTy N (germComp (germP N B) (germComp (germP N A) (germP N Ix))) Ix) :
    germSrc (germSup P Wf Ix A B S) = germExt N (germChildrenTy P Ix A B S (germInductiveTy Wf Ix A B S)) ∧
      germTgt (germSup P Wf Ix A B S) = germExt N (germInductiveTy Wf Ix A B S) ∧
      germComp (germSup P Wf Ix A B S) (germP N (germInductiveTy Wf Ix A B S)) =
        germComp (germP N (germChildrenTy P Ix A B S (germInductiveTy Wf Ix A B S))) (germP N A) := by
  revert hI
  induction Ix using Quotient.inductionOn with
  | h x =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h b =>
  induction S using Quotient.inductionOn with
  | h s =>
  intro hI
  have key : F.mem fun i =>
      PartialValue.map Arrow.src (supPart (P i) (Wf i) (x i) (a i) (b i) (s i)) =
          PartialValue.map (N i).extTotal (childrenTyPart (P i) (x i) (a i) (b i) (s i)
            (inductiveTyPart (Wf i) (x i) (a i) (b i) (s i))) ∧
        PartialValue.map Arrow.tgt (supPart (P i) (Wf i) (x i) (a i) (b i) (s i)) =
          PartialValue.map (N i).extTotal (inductiveTyPart (Wf i) (x i) (a i) (b i) (s i)) ∧
        compPart (supPart (P i) (Wf i) (x i) (a i) (b i) (s i))
            (PartialValue.map (N i).pTotal (inductiveTyPart (Wf i) (x i) (a i) (b i) (s i))) =
          compPart (PartialValue.map (N i).pTotal (childrenTyPart (P i) (x i) (a i) (b i) (s i)
            (inductiveTyPart (Wf i) (x i) (a i) (b i) (s i)))) (PartialValue.map (N i).pTotal (a i)) := by
    refine F.mono (F.inter_mem hI (F.inter_mem (F.germ_exact Ha)
      (F.inter_mem (F.germ_exact Hb) (F.germ_exact Hh)))) fun i ⟨hx, ea, eb, eh⟩ => ?_
    have ha : (a i).dom := (PartialValue.dom_iff ea).2 hx
    have hb : (b i).dom := (PartialValue.dom_iff eb).2 ha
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
    rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs] at eh
    rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs]
    exact supPart_at _ _ _ _ eva evb eh
  exact ⟨F.germ_sound (F.mono key fun _ h => h.1), F.germ_sound (F.mono key fun _ h => h.2.1),
    F.germ_sound (F.mono key fun _ h => h.2.2)⟩

end SetFilter

namespace CwF

open SetFilter

variable {I : Type uI} {C : I → Cat.{u, v}} {N : ∀ i, CwF.{u, v, w} (C i)} {F : SetFilter I}
  {P : ∀ i, (N i).PiF Level.imax}

/-- **The constructor of the indexed W-types of the filter quotient** (the field
`supHom` of `CwF.InductiveF`), over `ext Γ I` (`filterSup_p`, the field `supHom_p`). -/
def filterSup (Wf : ∀ i, (N i).InductiveF (P i)) {ℓI ℓA ℓB : Nat} {Γ : (Cat.filterCat C F).Obj}
    (Ix : (filterCwF N F).Ty ℓI Γ) (A : (filterCwF N F).Ty ℓA ((filterCwF N F).ext Γ Ix))
    (B : (filterCwF N F).Ty ℓB ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) A))
    (src : (filterCwF N F).Tm ℓI
      ((filterCwF N F).ext ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) A) B))
    (h : (filterCwF N F).tp src = (filterCwF N F).subTy ((filterCwF N F).positionProj Ix A B) Ix) :
    (Cat.filterCat C F).Hom
      ((filterCwF N F).argCtx (filterPi P) Ix A B src h (filterInductiveTy Wf Ix A B src h))
      ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) (filterInductiveTy Wf Ix A B src h)) :=
  ⟨germSup P Wf Ix.1 A.1 B.1 src.1,
    (germSup_laws (F.defined_of_map_eq Ix.2 Γ.2) A.2 B.2 (congrArg Subtype.val h)).1,
    (germSup_laws (F.defined_of_map_eq Ix.2 Γ.2) A.2 B.2 (congrArg Subtype.val h)).2.1⟩

theorem filterSup_p (Wf : ∀ i, (N i).InductiveF (P i)) {ℓI ℓA ℓB : Nat}
    {Γ : (Cat.filterCat C F).Obj}
    (Ix : (filterCwF N F).Ty ℓI Γ) (A : (filterCwF N F).Ty ℓA ((filterCwF N F).ext Γ Ix))
    (B : (filterCwF N F).Ty ℓB ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) A))
    (src : (filterCwF N F).Tm ℓI
      ((filterCwF N F).ext ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) A) B))
    (h : (filterCwF N F).tp src = (filterCwF N F).subTy ((filterCwF N F).positionProj Ix A B) Ix) :
    (Cat.filterCat C F).comp (filterSup Wf Ix A B src h)
        ((filterCwF N F).p (filterInductiveTy Wf Ix A B src h)) =
      (Cat.filterCat C F).comp ((filterCwF N F).p ((filterCwF N F).childrenTy (filterPi P) Ix A B
        src h (filterInductiveTy Wf Ix A B src h))) ((filterCwF N F).p A) :=
  Subtype.ext (germSup_laws (F.defined_of_map_eq Ix.2 Γ.2) A.2 B.2 (congrArg Subtype.val h)).2.2

end CwF

/-! ## The recursor at one index -/

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C} (P : N.PiF Level.imax) (Wf : N.InductiveF P)

/-- The type of the algebras, at one index. -/
def algebraTyVal {ℓI ℓA ℓB k : Nat} : (I : N.TypeInContext ℓI) → (A : N.TypeInContext ℓA) → (B : N.TypeInContext ℓB) →
    (S : N.TermInContext ℓI) → (X : N.TypeInContext k) → (e1 : A.1 = N.extTotal I) → (e2 : B.1 = N.extTotal A) →
    S.1 = (childIndexTyVal I A B e1 e2).1 → N.tpTotal S = childIndexTyVal I A B e1 e2 → X.1 = N.extTotal I → N.TypeInContext k
  | ⟨_, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨_, s⟩, ⟨_, X⟩, rfl, rfl, rfl, h, rfl =>
    ⟨N.argCtx P I A B s (sigma_eq_snd h) X,
      N.subTy (C.comp (N.p (N.childrenTy P I A B s (sigma_eq_snd h) X)) (N.p A)) X⟩

/-- The recursor along the equations of the contexts and the typings. -/
def foldVal {ℓI ℓA ℓB k : Nat} : (I : N.TypeInContext ℓI) → (A : N.TypeInContext ℓA) → (B : N.TypeInContext ℓB) →
    (S : N.TermInContext ℓI) → (X : N.TypeInContext k) → (e1 : A.1 = N.extTotal I) →
    (e2 : B.1 = N.extTotal A) → (e3 : S.1 = (childIndexTyVal I A B e1 e2).1) →
    (h : N.tpTotal S = childIndexTyVal I A B e1 e2) → (ex : X.1 = N.extTotal I) → (T : N.TermInContext k) →
    T.1 = (algebraTyVal P I A B S X e1 e2 e3 h ex).1 →
    N.tpTotal T = algebraTyVal P I A B S X e1 e2 e3 h ex → N.TermInContext k
  | ⟨Γ, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨_, s⟩, ⟨_, X⟩, rfl, rfl, rfl, h, rfl, ⟨_, t⟩, rfl, ht =>
    ⟨N.ext (N.ext Γ I) (Wf.W I A B s (sigma_eq_snd h)),
      Wf.fold I A B s (sigma_eq_snd h) X t (sigma_eq_snd ht)⟩

/-- The recursor of partial values. -/
def foldPart {ℓI ℓA ℓB k : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) (x : PartialValue (N.TypeInContext k)) (t : PartialValue (N.TermInContext k)) : PartialValue (N.TermInContext k) :=
  PartialValue.bind₆ i a b s x t fun I A B S X T =>
    ⟨∃ (e1 : A.1 = N.extTotal I) (e2 : B.1 = N.extTotal A) (e3 : S.1 = (childIndexTyVal I A B e1 e2).1)
        (h : N.tpTotal S = childIndexTyVal I A B e1 e2) (ex : X.1 = N.extTotal I)
        (_ : T.1 = (algebraTyVal P I A B S X e1 e2 e3 h ex).1),
        N.tpTotal T = algebraTyVal P I A B S X e1 e2 e3 h ex,
      fun H => foldVal P Wf I A B S X H.fst H.snd.fst H.snd.snd.fst H.snd.snd.snd.fst
        H.snd.snd.snd.snd.fst T H.snd.snd.snd.snd.snd.fst H.snd.snd.snd.snd.snd.snd⟩

/-- The type of the algebras, on partial values. -/
def algebraTyPart {ℓI ℓA ℓB k : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) (x : PartialValue (N.TypeInContext k)) : PartialValue (N.TypeInContext k) :=
  N.subTyPart k (compPart (PartialValue.map N.pTotal (childrenTyPart P i a b s x)) (PartialValue.map N.pTotal a)) x

variable {P Wf}

theorem algebraTyPart_pure {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : N.Ty ℓI Γ) (A : N.Ty ℓA (N.ext Γ I))
    (B : N.Ty ℓB (N.ext (N.ext Γ I) A)) (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B))
    (h : N.tp s = N.subTy (N.positionProj I A B) I) (X : N.Ty k (N.ext Γ I)) :
    algebraTyPart P (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩) (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩)
        (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩) (PartialValue.pure ⟨N.ext Γ I, X⟩) =
      PartialValue.pure (⟨N.argCtx P I A B s h X,
        N.subTy (C.comp (N.p (N.childrenTy P I A B s h X)) (N.p A)) X⟩ : N.TypeInContext k) := by
  unfold algebraTyPart
  rw [childrenTyPart_pure I A B s h]
  simp only [PartialValue.map_pure, pTotal, compPart_pure_rfl, subTyPart_pure_rfl]

theorem foldPart_pure {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : N.Ty ℓI Γ) (A : N.Ty ℓA (N.ext Γ I))
    (B : N.Ty ℓB (N.ext (N.ext Γ I) A)) (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B))
    (h : N.tp s = N.subTy (N.positionProj I A B) I) (X : N.Ty k (N.ext Γ I))
    (t : N.Tm k (N.argCtx P I A B s h X))
    (ht : N.tp t = N.subTy (C.comp (N.p (N.childrenTy P I A B s h X)) (N.p A)) X) :
    foldPart P Wf (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩) (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩)
        (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩) (PartialValue.pure ⟨N.ext Γ I, X⟩)
        (PartialValue.pure ⟨N.argCtx P I A B s h X, t⟩) =
      PartialValue.pure (⟨N.ext (N.ext Γ I) (Wf.W I A B s h), Wf.fold I A B s h X t ht⟩ : N.TermInContext k) :=
  PartialValue.ext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      rfl, rfl, rfl, congrArg (Sigma.mk _) h, rfl, rfl, congrArg (Sigma.mk _) ht⟩⟩
    fun _ _ => rfl

theorem foldPart_fst_tp_pure {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : N.Ty ℓI Γ)
    (A : N.Ty ℓA (N.ext Γ I)) (B : N.Ty ℓB (N.ext (N.ext Γ I) A))
    (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B)) (h : N.tp s = N.subTy (N.positionProj I A B) I)
    (X : N.Ty k (N.ext Γ I)) :
    ∀ (T : N.TermInContext k) (_ : PartialValue.map N.tpTotal (PartialValue.pure T) = algebraTyPart P (PartialValue.pure ⟨Γ, I⟩)
        (PartialValue.pure ⟨N.ext Γ I, A⟩) (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩)
        (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩) (PartialValue.pure ⟨N.ext Γ I, X⟩)),
      PartialValue.map Sigma.fst (foldPart P Wf (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩)
          (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩) (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩)
          (PartialValue.pure ⟨N.ext Γ I, X⟩) (PartialValue.pure T)) =
          PartialValue.pure (N.ext (N.ext Γ I) (Wf.W I A B s h)) ∧
        PartialValue.map N.tpTotal (foldPart P Wf (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩)
          (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩) (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩)
          (PartialValue.pure ⟨N.ext Γ I, X⟩) (PartialValue.pure T)) =
          PartialValue.pure (⟨N.ext (N.ext Γ I) (Wf.W I A B s h), N.subTy (N.p (Wf.W I A B s h)) X⟩ :
            N.TypeInContext k)
  | ⟨Δ, t⟩, ht => by
    rw [algebraTyPart_pure I A B s h] at ht
    have ht' := PartialValue.val_eq ht trivial trivial
    obtain rfl : Δ = N.argCtx P I A B s h X := congrArg Sigma.fst ht'
    rw [foldPart_pure I A B s h X t (sigma_eq_snd ht')]
    exact ⟨rfl, congrArg PartialValue.pure (congrArg (Sigma.mk _) (Wf.tp_fold I A B s h X t _))⟩

theorem foldPart_fst_tp_at {ℓI ℓA ℓB k : Nat} :
    ∀ (I : N.TypeInContext ℓI) (A : N.TypeInContext ℓA) (B : N.TypeInContext ℓB) (S : N.TermInContext ℓI) (X : N.TypeInContext k) (T : N.TermInContext k)
      (_ : A.1 = N.extTotal I) (_ : B.1 = N.extTotal A)
      (_ : PartialValue.map N.tpTotal (PartialValue.pure S) =
        N.subTyPart ℓI (positionProjPart (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B)) (PartialValue.pure I))
      (_ : X.1 = N.extTotal I)
      (_ : PartialValue.map N.tpTotal (PartialValue.pure T) =
        algebraTyPart P (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) (PartialValue.pure X)),
      PartialValue.map Sigma.fst (foldPart P Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) (PartialValue.pure X)
          (PartialValue.pure T)) = PartialValue.map N.extTotal (inductiveTyPart Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)) ∧
        PartialValue.map N.tpTotal (foldPart P Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) (PartialValue.pure X)
          (PartialValue.pure T)) =
          N.subTyPart k (PartialValue.map N.pTotal (inductiveTyPart Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)))
            (PartialValue.pure X)
  | ⟨Γ, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨Δs, s⟩, ⟨Δx, X⟩, T, rfl, rfl, hS, ex, hT => by
    rw [childIndexTyPart_pure] at hS
    have hS' := PartialValue.val_eq hS trivial trivial
    obtain rfl : Δs = N.ext (N.ext (N.ext Γ I) A) B := congrArg Sigma.fst hS'
    obtain rfl : Δx = N.ext Γ I := ex
    rw [inductiveTyPart_pure I A B s (sigma_eq_snd hS')]
    obtain ⟨e1, e2⟩ := foldPart_fst_tp_pure I A B s (sigma_eq_snd hS') X T hT
    exact ⟨e1, e2.trans (subTyPart_pure_rfl (N.p (Wf.W I A B s (sigma_eq_snd hS'))) X).symm⟩

end CwF

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}
  (P : ∀ i, (N i).PiF Level.imax) (Wf : ∀ i, (N i).InductiveF (P i))

/-- The germ of recursors. -/
def germFold {ℓI ℓA ℓB k : Nat} (Ix : GermTy N F ℓI) (A : GermTy N F ℓA) (B : GermTy N F ℓB)
    (S : GermTm N F ℓI) (X : GermTy N F k) (T : GermTm N F k) : GermTm N F k :=
  Germ.map₆ F (fun i => foldPart (P i) (Wf i)) Ix A B S X T

variable {P Wf}

theorem germFold_fst_tp {ℓI ℓA ℓB k : Nat} {Ix : GermTy N F ℓI} {A : GermTy N F ℓA} {B : GermTy N F ℓB}
    {S : GermTm N F ℓI} {X : GermTy N F k} {T : GermTm N F k} (hI : F.Defined Ix)
    (Ha : germContext _ A = germExt N Ix) (Hb : germContext _ B = germExt N A)
    (Hh : germTp N S = germSubTy N (germComp (germP N B) (germComp (germP N A) (germP N Ix))) Ix)
    (Hx : germContext _ X = germExt N Ix)
    (Ht : germTp N T = germSubTy N (germComp (germP N (germChildrenTy P Ix A B S X)) (germP N A)) X) :
    germContext _ (germFold P Wf Ix A B S X T) = germExt N (germInductiveTy Wf Ix A B S) ∧
      germTp N (germFold P Wf Ix A B S X T) = germSubTy N (germP N (germInductiveTy Wf Ix A B S)) X := by
  revert hI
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
  intro hI
  have key : F.mem fun i =>
      PartialValue.map Sigma.fst (foldPart (P i) (Wf i) (x i) (a i) (b i) (s i) (y i) (t i)) =
          PartialValue.map (N i).extTotal (inductiveTyPart (Wf i) (x i) (a i) (b i) (s i)) ∧
        PartialValue.map (N i).tpTotal (foldPart (P i) (Wf i) (x i) (a i) (b i) (s i) (y i) (t i)) =
          (N i).subTyPart k (PartialValue.map (N i).pTotal (inductiveTyPart (Wf i) (x i) (a i) (b i) (s i))) (y i) := by
    refine F.mono (F.inter_mem hI (F.inter_mem (F.germ_exact Ha)
      (F.inter_mem (F.germ_exact Hb) (F.inter_mem (F.germ_exact Hh)
        (F.inter_mem (F.germ_exact Hx) (F.germ_exact Ht)))))) fun i ⟨hx, ea, eb, eh, ey, et⟩ => ?_
    have ha : (a i).dom := (PartialValue.dom_iff ea).2 hx
    have hb : (b i).dom := (PartialValue.dom_iff eb).2 ha
    have hy : (y i).dom := (PartialValue.dom_iff ey).2 hx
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
    rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs, pure_of_dom hy,
      pure_of_dom ht]
    exact foldPart_fst_tp_at _ _ _ _ _ _ eva evb eh evy et
  exact ⟨F.germ_sound (F.mono key fun _ h => h.1), F.germ_sound (F.mono key fun _ h => h.2)⟩

end SetFilter

namespace CwF

open SetFilter

variable {I : Type uI} {C : I → Cat.{u, v}} {N : ∀ i, CwF.{u, v, w} (C i)} {F : SetFilter I}
  {P : ∀ i, (N i).PiF Level.imax}

/-- **The recursor of the indexed W-types of the filter quotient** (the field `fold`
of `CwF.InductiveF`), with its type (`filterFold_tp`). -/
def filterFold (Wf : ∀ i, (N i).InductiveF (P i)) {ℓI ℓA ℓB k : Nat} {Γ : (Cat.filterCat C F).Obj}
    (Ix : (filterCwF N F).Ty ℓI Γ) (A : (filterCwF N F).Ty ℓA ((filterCwF N F).ext Γ Ix))
    (B : (filterCwF N F).Ty ℓB ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) A))
    (src : (filterCwF N F).Tm ℓI
      ((filterCwF N F).ext ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) A) B))
    (h : (filterCwF N F).tp src = (filterCwF N F).subTy ((filterCwF N F).positionProj Ix A B) Ix)
    (X : (filterCwF N F).Ty k ((filterCwF N F).ext Γ Ix))
    (alg : (filterCwF N F).Tm k ((filterCwF N F).argCtx (filterPi P) Ix A B src h X))
    (ha : (filterCwF N F).tp alg = (filterCwF N F).subTy ((Cat.filterCat C F).comp
      ((filterCwF N F).p ((filterCwF N F).childrenTy (filterPi P) Ix A B src h X))
      ((filterCwF N F).p A)) X) :
    (filterCwF N F).Tm k ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix)
      (filterInductiveTy Wf Ix A B src h)) :=
  ⟨germFold P Wf Ix.1 A.1 B.1 src.1 X.1 alg.1,
    (germFold_fst_tp (F.defined_of_map_eq Ix.2 Γ.2) A.2 B.2 (congrArg Subtype.val h) X.2
      (congrArg Subtype.val ha)).1⟩

theorem filterFold_tp (Wf : ∀ i, (N i).InductiveF (P i)) {ℓI ℓA ℓB k : Nat}
    {Γ : (Cat.filterCat C F).Obj}
    (Ix : (filterCwF N F).Ty ℓI Γ) (A : (filterCwF N F).Ty ℓA ((filterCwF N F).ext Γ Ix))
    (B : (filterCwF N F).Ty ℓB ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) A))
    (src : (filterCwF N F).Tm ℓI
      ((filterCwF N F).ext ((filterCwF N F).ext ((filterCwF N F).ext Γ Ix) A) B))
    (h : (filterCwF N F).tp src = (filterCwF N F).subTy ((filterCwF N F).positionProj Ix A B) Ix)
    (X : (filterCwF N F).Ty k ((filterCwF N F).ext Γ Ix))
    (alg : (filterCwF N F).Tm k ((filterCwF N F).argCtx (filterPi P) Ix A B src h X))
    (ha : (filterCwF N F).tp alg = (filterCwF N F).subTy ((Cat.filterCat C F).comp
      ((filterCwF N F).p ((filterCwF N F).childrenTy (filterPi P) Ix A B src h X))
      ((filterCwF N F).p A)) X) :
    (filterCwF N F).tp (filterFold Wf Ix A B src h X alg ha) =
      (filterCwF N F).subTy ((filterCwF N F).p (filterInductiveTy Wf Ix A B src h)) X :=
  Subtype.ext (germFold_fst_tp (F.defined_of_map_eq Ix.2 Γ.2) A.2 B.2 (congrArg Subtype.val h) X.2
    (congrArg Subtype.val ha)).2

end CwF

/-! ## `ι` at one index -/

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C} (P : N.PiF Level.imax) (Wf : N.InductiveF P)

/-- The positions in the argument context, on partial values (`CwF.positionTy`). -/
def positionTyPart {ℓI ℓA ℓB k : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) (x : PartialValue (N.TypeInContext k)) : PartialValue (N.TypeInContext ℓB) :=
  N.subTyPart ℓB (PartialValue.map N.pTotal (childrenTyPart P i a b s x)) b

/-- The children of the generic node, on partial values (`CwF.child`). -/
def childPart {ℓI ℓA ℓB k : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) (x : PartialValue (N.TypeInContext k)) : PartialValue (N.TermInContext k) :=
  unlamPart P (positionTyPart P i a b s x)
    (N.subTyPart k (wkMPart (PartialValue.map N.pTotal (childrenTyPart P i a b s x)) b) (N.subTyPart k (childIndexHomPart i a b s) x))
    (PartialValue.map N.qTotal (childrenTyPart P i a b s x))

/-- The `b`-th child with its index, on partial values (`CwF.childHom`). -/
def childHomPart {ℓI ℓA ℓB k : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) (x : PartialValue (N.TypeInContext k)) : PartialValue C.Arrow :=
  N.pairPart (compPart (wkMPart (PartialValue.map N.pTotal (childrenTyPart P i a b s x)) b) (childIndexHomPart i a b s))
    (childPart P i a b s x) x

/-- The left side of `ι`, on partial values. -/
def foldSupLeftPart {ℓI ℓA ℓB k : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) (x : PartialValue (N.TypeInContext k)) (t : PartialValue (N.TermInContext k)) : PartialValue (N.TermInContext k) :=
  N.subTmPart k (supPart P Wf i a b s) (foldPart P Wf i a b s x t)

/-- The right side of `ι`, on partial values. -/
def foldSupRightPart {ℓI ℓA ℓB k : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) (x : PartialValue (N.TypeInContext k)) (t : PartialValue (N.TermInContext k)) : PartialValue (N.TermInContext k) :=
  N.subTmPart k (N.pairPart (PartialValue.map N.pTotal (childrenTyPart P i a b s (inductiveTyPart Wf i a b s)))
    (lamPart P (positionTyPart P i a b s (inductiveTyPart Wf i a b s))
      (N.subTmPart k (childHomPart P i a b s (inductiveTyPart Wf i a b s)) (foldPart P Wf i a b s x t)))
    (childrenTyPart P i a b s x)) t

variable {P Wf}

theorem childHomPart_pure {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : N.Ty ℓI Γ) (A : N.Ty ℓA (N.ext Γ I))
    (B : N.Ty ℓB (N.ext (N.ext Γ I) A)) (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B))
    (h : N.tp s = N.subTy (N.positionProj I A B) I) (X : N.Ty k (N.ext Γ I)) :
    childHomPart P (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩) (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩)
        (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩) (PartialValue.pure ⟨N.ext Γ I, X⟩) =
      PartialValue.pure (⟨N.ext (N.argCtx P I A B s h X) (N.positionTy P I A B s h X),
        N.ext (N.ext Γ I) X, N.childHom P I A B s h X⟩ : C.Arrow) := by
  unfold childHomPart childPart positionTyPart
  rw [childrenTyPart_pure I A B s h, childIndexHomPart_pure I A B s h]
  simp only [PartialValue.map_pure, pTotal, qTotal, subTyPart_pure_rfl, wkMPart_pure, compPart_pure_rfl]
  rw [unlamPart_pure_rfl _ _ _ (N.tp_q_childrenTy P I A B s h X)]
  exact pairPart_pure_rfl _ _ _ (N.tp_child P I A B s h X)

/-- The typing of the folded children in `ι`, in one model. -/
theorem tp_lam_childHom_fold {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : N.Ty ℓI Γ)
    (A : N.Ty ℓA (N.ext Γ I)) (B : N.Ty ℓB (N.ext (N.ext Γ I) A))
    (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B)) (h : N.tp s = N.subTy (N.positionProj I A B) I)
    (X : N.Ty k (N.ext Γ I)) (alg : N.Tm k (N.argCtx P I A B s h X))
    (ha : N.tp alg = N.subTy (C.comp (N.p (N.childrenTy P I A B s h X)) (N.p A)) X) :
    N.tp (P.lam (N.positionTy P I A B s h (Wf.W I A B s h))
        (N.subTm (N.childHom P I A B s h (Wf.W I A B s h)) (Wf.fold I A B s h X alg ha))) =
      N.subTy (N.p (N.childrenTy P I A B s h (Wf.W I A B s h))) (N.childrenTy P I A B s h X) := by
  rw [P.tp_lam, N.tp_subTm, Wf.tp_fold, ← N.subTy_comp (N.childHom _ _ _ _ _ _ _), childHom,
    N.p_pair, N.subTy_comp]
  exact (P.subTy_Pi _ _ _).symm

theorem foldSup_pure {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : N.Ty ℓI Γ) (A : N.Ty ℓA (N.ext Γ I))
    (B : N.Ty ℓB (N.ext (N.ext Γ I) A)) (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B))
    (h : N.tp s = N.subTy (N.positionProj I A B) I) (X : N.Ty k (N.ext Γ I))
    (t : N.Tm k (N.argCtx P I A B s h X))
    (ht : N.tp t = N.subTy (C.comp (N.p (N.childrenTy P I A B s h X)) (N.p A)) X) :
    foldSupLeftPart P Wf (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩) (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩)
        (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩) (PartialValue.pure ⟨N.ext Γ I, X⟩)
        (PartialValue.pure ⟨N.argCtx P I A B s h X, t⟩) =
      foldSupRightPart P Wf (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩)
        (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩) (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩)
        (PartialValue.pure ⟨N.ext Γ I, X⟩) (PartialValue.pure ⟨N.argCtx P I A B s h X, t⟩) := by
  unfold foldSupLeftPart foldSupRightPart positionTyPart
  rw [supPart_pure I A B s h, foldPart_pure I A B s h X t ht, inductiveTyPart_pure I A B s h,
    childHomPart_pure I A B s h, childrenTyPart_pure I A B s h, childrenTyPart_pure I A B s h]
  simp only [PartialValue.map_pure, pTotal, subTyPart_pure_rfl, subTmPart_pure_rfl]
  rw [lamPart_pure_rfl, pairPart_pure_rfl _ _ _ (tp_lam_childHom_fold I A B s h X t ht)]
  simp only [subTmPart_pure_rfl]
  exact congrArg PartialValue.pure (congrArg (Sigma.mk _)
    (Wf.fold_sup I A B s h X t ht (tp_lam_childHom_fold I A B s h X t ht)))

theorem foldSup_at {ℓI ℓA ℓB k : Nat} :
    ∀ (I : N.TypeInContext ℓI) (A : N.TypeInContext ℓA) (B : N.TypeInContext ℓB) (S : N.TermInContext ℓI) (X : N.TypeInContext k) (T : N.TermInContext k)
      (_ : A.1 = N.extTotal I) (_ : B.1 = N.extTotal A)
      (_ : PartialValue.map N.tpTotal (PartialValue.pure S) =
        N.subTyPart ℓI (positionProjPart (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B)) (PartialValue.pure I))
      (_ : X.1 = N.extTotal I)
      (_ : PartialValue.map N.tpTotal (PartialValue.pure T) =
        algebraTyPart P (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) (PartialValue.pure X)),
      foldSupLeftPart P Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) (PartialValue.pure X) (PartialValue.pure T) =
        foldSupRightPart P Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) (PartialValue.pure X) (PartialValue.pure T)
  | ⟨Γ, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨Δs, s⟩, ⟨Δx, X⟩, ⟨Δt, t⟩, rfl, rfl, hS, ex, hT => by
    rw [childIndexTyPart_pure] at hS
    have hS' := PartialValue.val_eq hS trivial trivial
    obtain rfl : Δs = N.ext (N.ext (N.ext Γ I) A) B := congrArg Sigma.fst hS'
    obtain rfl : Δx = N.ext Γ I := ex
    rw [algebraTyPart_pure I A B s (sigma_eq_snd hS')] at hT
    have hT' := PartialValue.val_eq hT trivial trivial
    obtain rfl : Δt = N.argCtx P I A B s (sigma_eq_snd hS') X := congrArg Sigma.fst hT'
    exact foldSup_pure I A B s (sigma_eq_snd hS') X t (sigma_eq_snd hT')

end CwF

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}
  (P : ∀ i, (N i).PiF Level.imax) (Wf : ∀ i, (N i).InductiveF (P i))

/-- The germ of the positions in the argument contexts (`CwF.positionTy`). -/
def germPositionTy {ℓI ℓA ℓB k : Nat} (Ix : GermTy N F ℓI) (A : GermTy N F ℓA) (B : GermTy N F ℓB)
    (S : GermTm N F ℓI) (X : GermTy N F k) : GermTy N F ℓB :=
  germSubTy N (germP N (germChildrenTy P Ix A B S X)) B

/-- The germ of the children of the generic node (`CwF.child`). -/
def germChild {ℓI ℓA ℓB k : Nat} (Ix : GermTy N F ℓI) (A : GermTy N F ℓA) (B : GermTy N F ℓB)
    (S : GermTm N F ℓI) (X : GermTy N F k) : GermTm N F k :=
  germUnlam P (germPositionTy P Ix A B S X)
    (germSubTy N (germWkM (germP N (germChildrenTy P Ix A B S X)) B) (germSubTy N (germChildIndexHom Ix A B S) X))
    (germQ N (germChildrenTy P Ix A B S X))

/-- The germ of the children with their indices (`CwF.childHom`). -/
def germChildHom {ℓI ℓA ℓB k : Nat} (Ix : GermTy N F ℓI) (A : GermTy N F ℓA) (B : GermTy N F ℓB)
    (S : GermTm N F ℓI) (X : GermTy N F k) : GermHom C F :=
  germPair N (germComp (germWkM (germP N (germChildrenTy P Ix A B S X)) B) (germChildIndexHom Ix A B S))
    (germChild P Ix A B S X) X

variable {P Wf}

theorem germFold_sup {ℓI ℓA ℓB k : Nat} {Ix : GermTy N F ℓI} {A : GermTy N F ℓA} {B : GermTy N F ℓB}
    {S : GermTm N F ℓI} {X : GermTy N F k} {T : GermTm N F k} (hI : F.Defined Ix)
    (Ha : germContext _ A = germExt N Ix) (Hb : germContext _ B = germExt N A)
    (Hh : germTp N S = germSubTy N (germComp (germP N B) (germComp (germP N A) (germP N Ix))) Ix)
    (Hx : germContext _ X = germExt N Ix)
    (Ht : germTp N T = germSubTy N (germComp (germP N (germChildrenTy P Ix A B S X)) (germP N A)) X) :
    germSubTm N (germSup P Wf Ix A B S) (germFold P Wf Ix A B S X T) =
      germSubTm N (germPair N (germP N (germChildrenTy P Ix A B S (germInductiveTy Wf Ix A B S)))
        (germLam P (germPositionTy P Ix A B S (germInductiveTy Wf Ix A B S))
          (germSubTm N (germChildHom P Ix A B S (germInductiveTy Wf Ix A B S)) (germFold P Wf Ix A B S X T)))
        (germChildrenTy P Ix A B S X)) T := by
  revert hI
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
  intro hI
  refine F.germ_sound (F.mono (F.inter_mem hI (F.inter_mem (F.germ_exact Ha)
    (F.inter_mem (F.germ_exact Hb) (F.inter_mem (F.germ_exact Hh)
      (F.inter_mem (F.germ_exact Hx) (F.germ_exact Ht)))))) fun i ⟨hx, ea, eb, eh, ey, et⟩ => ?_)
  have ha : (a i).dom := (PartialValue.dom_iff ea).2 hx
  have hb : (b i).dom := (PartialValue.dom_iff eb).2 ha
  have hy : (y i).dom := (PartialValue.dom_iff ey).2 hx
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
  show foldSupLeftPart (P i) (Wf i) (x i) (a i) (b i) (s i) (y i) (t i) =
    foldSupRightPart (P i) (Wf i) (x i) (a i) (b i) (s i) (y i) (t i)
  rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs, pure_of_dom hy,
    pure_of_dom ht] at et
  rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs, pure_of_dom hy,
    pure_of_dom ht]
  exact foldSup_at _ _ _ _ _ _ eva evb eh evy et

end SetFilter

/-! ## Induction at one index -/

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C} (P : N.PiF Level.imax) (Wf : N.InductiveF P)

/-- The type of the induction steps, at one index. -/
def inductionStepTyVal {ℓI ℓA ℓB : Nat} : (I : N.TypeInContext ℓI) → (A : N.TypeInContext ℓA) → (B : N.TypeInContext ℓB) →
    (S : N.TermInContext ℓI) → (e1 : A.1 = N.extTotal I) → (e2 : B.1 = N.extTotal A) →
    (e3 : S.1 = (childIndexTyVal I A B e1 e2).1) → (h : N.tpTotal S = childIndexTyVal I A B e1 e2) →
    (Q : N.TypeInContext 0) → Q.1 = N.extTotal (inductiveTyVal Wf I A B S e1 e2 e3 h) → N.TypeInContext 0
  | ⟨_, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨_, s⟩, rfl, rfl, rfl, h, ⟨_, Q⟩, rfl =>
    ⟨N.ext (N.argCtx P I A B s (sigma_eq_snd h) (Wf.W I A B s (sigma_eq_snd h)))
      (P.piProp (N.positionTy P I A B s (sigma_eq_snd h) (Wf.W I A B s (sigma_eq_snd h)))
        (N.subTy (N.childHom P I A B s (sigma_eq_snd h) (Wf.W I A B s (sigma_eq_snd h))) Q)),
      N.subTy (C.comp (N.p _) (Wf.supHom I A B s (sigma_eq_snd h))) Q⟩

/-- Induction along the equations of the contexts and the typings. -/
def inductionVal {ℓI ℓA ℓB : Nat} : (I : N.TypeInContext ℓI) → (A : N.TypeInContext ℓA) → (B : N.TypeInContext ℓB) →
    (S : N.TermInContext ℓI) → (e1 : A.1 = N.extTotal I) → (e2 : B.1 = N.extTotal A) →
    (e3 : S.1 = (childIndexTyVal I A B e1 e2).1) → (h : N.tpTotal S = childIndexTyVal I A B e1 e2) →
    (Q : N.TypeInContext 0) → (eq : Q.1 = N.extTotal (inductiveTyVal Wf I A B S e1 e2 e3 h)) → (M : N.TermInContext 0) →
    M.1 = (inductionStepTyVal P Wf I A B S e1 e2 e3 h Q eq).1 →
    N.tpTotal M = inductionStepTyVal P Wf I A B S e1 e2 e3 h Q eq → N.TermInContext 0
  | ⟨Γ, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨_, s⟩, rfl, rfl, rfl, h, ⟨_, Q⟩, rfl, ⟨_, m⟩, rfl, hm =>
    ⟨N.ext (N.ext Γ I) (Wf.W I A B s (sigma_eq_snd h)),
      Wf.ind I A B s (sigma_eq_snd h) Q m (sigma_eq_snd hm)⟩

/-- Induction of partial values. -/
def inductionPart {ℓI ℓA ℓB : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) (q : PartialValue (N.TypeInContext 0)) (m : PartialValue (N.TermInContext 0)) : PartialValue (N.TermInContext 0) :=
  PartialValue.bind₆ i a b s q m fun I A B S Q M =>
    ⟨∃ (e1 : A.1 = N.extTotal I) (e2 : B.1 = N.extTotal A) (e3 : S.1 = (childIndexTyVal I A B e1 e2).1)
        (h : N.tpTotal S = childIndexTyVal I A B e1 e2) (eq : Q.1 = N.extTotal (inductiveTyVal Wf I A B S e1 e2 e3 h))
        (_ : M.1 = (inductionStepTyVal P Wf I A B S e1 e2 e3 h Q eq).1),
        N.tpTotal M = inductionStepTyVal P Wf I A B S e1 e2 e3 h Q eq,
      fun H => inductionVal P Wf I A B S H.fst H.snd.fst H.snd.snd.fst H.snd.snd.snd.fst Q
        H.snd.snd.snd.snd.fst M H.snd.snd.snd.snd.snd.fst H.snd.snd.snd.snd.snd.snd⟩

/-- The type of the induction steps, on partial values. -/
def inductionTargetPart {ℓI ℓA ℓB : Nat} (i : PartialValue (N.TypeInContext ℓI)) (a : PartialValue (N.TypeInContext ℓA)) (b : PartialValue (N.TypeInContext ℓB))
    (s : PartialValue (N.TermInContext ℓI)) (q : PartialValue (N.TypeInContext 0)) : PartialValue (N.TypeInContext 0) :=
  N.subTyPart 0 (compPart (PartialValue.map N.pTotal (PiPart P (positionTyPart P i a b s (inductiveTyPart Wf i a b s))
    (N.subTyPart 0 (childHomPart P i a b s (inductiveTyPart Wf i a b s)) q))) (supPart P Wf i a b s)) q

variable {P Wf}

theorem inductionTargetPart_pure {ℓI ℓA ℓB : Nat} {Γ : C.Obj} (I : N.Ty ℓI Γ) (A : N.Ty ℓA (N.ext Γ I))
    (B : N.Ty ℓB (N.ext (N.ext Γ I) A)) (s : N.Tm ℓI (N.ext (N.ext (N.ext Γ I) A) B))
    (h : N.tp s = N.subTy (N.positionProj I A B) I) (Q : N.Ty 0 (N.ext (N.ext Γ I) (Wf.W I A B s h))) :
    inductionTargetPart P Wf (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩) (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩)
        (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩) (PartialValue.pure ⟨N.ext (N.ext Γ I) (Wf.W I A B s h), Q⟩) =
      PartialValue.pure (⟨N.ext (N.argCtx P I A B s h (Wf.W I A B s h))
        (P.piProp (N.positionTy P I A B s h (Wf.W I A B s h))
          (N.subTy (N.childHom P I A B s h (Wf.W I A B s h)) Q)),
        N.subTy (C.comp (N.p _) (Wf.supHom I A B s h)) Q⟩ : N.TypeInContext 0) := by
  unfold inductionTargetPart positionTyPart
  rw [inductiveTyPart_pure I A B s h, childHomPart_pure I A B s h, supPart_pure I A B s h, childrenTyPart_pure I A B s h]
  simp only [PartialValue.map_pure, pTotal, subTyPart_pure_rfl]
  rw [PiPart_pure_rfl]
  simp only [PartialValue.map_pure, pTotal, compPart_pure_rfl, subTyPart_pure_rfl]
  rfl

theorem inductionPart_fst_tp_at {ℓI ℓA ℓB : Nat} :
    ∀ (I : N.TypeInContext ℓI) (A : N.TypeInContext ℓA) (B : N.TypeInContext ℓB) (S : N.TermInContext ℓI) (Q : N.TypeInContext 0) (M : N.TermInContext 0)
      (_ : A.1 = N.extTotal I) (_ : B.1 = N.extTotal A)
      (_ : PartialValue.map N.tpTotal (PartialValue.pure S) =
        N.subTyPart ℓI (positionProjPart (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B)) (PartialValue.pure I))
      (_ : PartialValue.map Sigma.fst (PartialValue.pure Q) =
        PartialValue.map N.extTotal (inductiveTyPart Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)))
      (_ : PartialValue.map N.tpTotal (PartialValue.pure M) =
        inductionTargetPart P Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) (PartialValue.pure Q)),
      PartialValue.map Sigma.fst (inductionPart P Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) (PartialValue.pure Q)
          (PartialValue.pure M)) = PartialValue.map N.extTotal (inductiveTyPart Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S)) ∧
        PartialValue.map N.tpTotal (inductionPart P Wf (PartialValue.pure I) (PartialValue.pure A) (PartialValue.pure B) (PartialValue.pure S) (PartialValue.pure Q)
          (PartialValue.pure M)) = PartialValue.pure Q
  | ⟨Γ, I⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨Δs, s⟩, ⟨Δq, Q⟩, ⟨Δm, m⟩, rfl, rfl, hS, eq, hM => by
    rw [childIndexTyPart_pure] at hS
    have hS' := PartialValue.val_eq hS trivial trivial
    obtain rfl : Δs = N.ext (N.ext (N.ext Γ I) A) B := congrArg Sigma.fst hS'
    rw [inductiveTyPart_pure I A B s (sigma_eq_snd hS')] at eq ⊢
    obtain rfl : Δq = N.ext (N.ext Γ I) (Wf.W I A B s (sigma_eq_snd hS')) :=
      PartialValue.val_eq eq trivial trivial
    rw [inductionTargetPart_pure I A B s (sigma_eq_snd hS')] at hM
    have hM' := PartialValue.val_eq hM trivial trivial
    obtain rfl := congrArg Sigma.fst hM'
    have e : inductionPart P Wf (PartialValue.pure ⟨Γ, I⟩) (PartialValue.pure ⟨N.ext Γ I, A⟩)
        (PartialValue.pure ⟨N.ext (N.ext Γ I) A, B⟩) (PartialValue.pure ⟨N.ext (N.ext (N.ext Γ I) A) B, s⟩)
        (PartialValue.pure ⟨N.ext (N.ext Γ I) (Wf.W I A B s (sigma_eq_snd hS')), Q⟩) (PartialValue.pure ⟨_, m⟩) =
        PartialValue.pure (⟨N.ext (N.ext Γ I) (Wf.W I A B s (sigma_eq_snd hS')),
          Wf.ind I A B s (sigma_eq_snd hS') Q m (sigma_eq_snd hM')⟩ : N.TermInContext 0) :=
      PartialValue.ext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial,
          rfl, rfl, rfl, hS', rfl, rfl, hM'⟩⟩ fun _ _ => rfl
    rw [e]
    exact ⟨rfl, congrArg PartialValue.pure (congrArg (Sigma.mk _) (Wf.tp_ind I A B s _ Q m _))⟩

end CwF

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}
  (P : ∀ i, (N i).PiF Level.imax) (Wf : ∀ i, (N i).InductiveF (P i))

/-- The germ of inductions. -/
def germInduction {ℓI ℓA ℓB : Nat} (Ix : GermTy N F ℓI) (A : GermTy N F ℓA) (B : GermTy N F ℓB)
    (S : GermTm N F ℓI) (Q : GermTy N F 0) (M : GermTm N F 0) : GermTm N F 0 :=
  Germ.map₆ F (fun i => inductionPart (P i) (Wf i)) Ix A B S Q M

variable {P Wf}

theorem germInduction_fst_tp {ℓI ℓA ℓB : Nat} {Ix : GermTy N F ℓI} {A : GermTy N F ℓA} {B : GermTy N F ℓB}
    {S : GermTm N F ℓI} {Q : GermTy N F 0} {M : GermTm N F 0} (hI : F.Defined Ix)
    (Ha : germContext _ A = germExt N Ix) (Hb : germContext _ B = germExt N A)
    (Hh : germTp N S = germSubTy N (germComp (germP N B) (germComp (germP N A) (germP N Ix))) Ix)
    (Hq : germContext _ Q = germExt N (germInductiveTy Wf Ix A B S))
    (Hm : germTp N M = germSubTy N (germComp (germP N (germPi P (germPositionTy P Ix A B S (germInductiveTy Wf Ix A B S))
      (germSubTy N (germChildHom P Ix A B S (germInductiveTy Wf Ix A B S)) Q))) (germSup P Wf Ix A B S)) Q) :
    germContext _ (germInduction P Wf Ix A B S Q M) = germExt N (germInductiveTy Wf Ix A B S) ∧
      germTp N (germInduction P Wf Ix A B S Q M) = Q := by
  revert hI
  induction Ix using Quotient.inductionOn with
  | h x =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h b =>
  induction S using Quotient.inductionOn with
  | h s =>
  induction Q using Quotient.inductionOn with
  | h q =>
  induction M using Quotient.inductionOn with
  | h m =>
  intro hI
  have key : F.mem fun i =>
      PartialValue.map Sigma.fst (inductionPart (P i) (Wf i) (x i) (a i) (b i) (s i) (q i) (m i)) =
          PartialValue.map (N i).extTotal (inductiveTyPart (Wf i) (x i) (a i) (b i) (s i)) ∧
        PartialValue.map (N i).tpTotal (inductionPart (P i) (Wf i) (x i) (a i) (b i) (s i) (q i) (m i)) = q i := by
    refine F.mono (F.inter_mem hI (F.inter_mem (F.germ_exact Ha)
      (F.inter_mem (F.germ_exact Hb) (F.inter_mem (F.germ_exact Hh)
        (F.inter_mem (F.germ_exact Hq) (F.germ_exact Hm)))))) fun i ⟨hx, ea, eb, eh, eq, em⟩ => ?_
    have ha : (a i).dom := (PartialValue.dom_iff ea).2 hx
    have hb : (b i).dom := (PartialValue.dom_iff eb).2 ha
    have eva : ((a i).val ha).1 = (N i).extTotal ((x i).val hx) := PartialValue.val_eq ea ha hx
    have evb : ((b i).val hb).1 = (N i).extTotal ((a i).val ha) := PartialValue.val_eq eb hb ha
    change PartialValue.map (N i).tpTotal (s i) = (N i).subTyPart ℓI (positionProjPart (x i) (a i) (b i)) (x i) at eh
    change PartialValue.map Sigma.fst (q i) = PartialValue.map (N i).extTotal (inductiveTyPart (Wf i) (x i) (a i) (b i) (s i)) at eq
    change PartialValue.map (N i).tpTotal (m i) = inductionTargetPart (P i) (Wf i) (x i) (a i) (b i) (s i) (q i) at em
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
    have hW : (inductiveTyPart (Wf i) (x i) (a i) (b i) (s i)).dom := by
      rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs]
      revert eva evb eh
      generalize (x i).val hx = X'
      generalize (a i).val ha = A'
      generalize (b i).val hb = B'
      generalize (s i).val hs = S'
      intro eva evb eh
      obtain ⟨Γ, X'⟩ := X'
      obtain ⟨_, A'⟩ := A'
      obtain ⟨_, B'⟩ := B'
      obtain ⟨Δs, S'⟩ := S'
      cases eva
      cases evb
      rw [childIndexTyPart_pure] at eh
      have eh' := PartialValue.val_eq eh trivial trivial
      obtain rfl : Δs = (N i).ext ((N i).ext ((N i).ext Γ X') A') B' := congrArg Sigma.fst eh'
      rw [inductiveTyPart_pure X' A' B' S' (sigma_eq_snd eh')]
      trivial
    have hq : (q i).dom := (PartialValue.dom_iff eq).2 hW
    have hm : (m i).dom := by
      refine (PartialValue.dom_iff em).2 ?_
      rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs, pure_of_dom hq]
      rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs, pure_of_dom hq] at eq
      revert eva evb eh eq
      generalize (x i).val hx = X'
      generalize (a i).val ha = A'
      generalize (b i).val hb = B'
      generalize (s i).val hs = S'
      generalize (q i).val hq = Q'
      intro eva evb eh eq
      obtain ⟨Γ, X'⟩ := X'
      obtain ⟨_, A'⟩ := A'
      obtain ⟨_, B'⟩ := B'
      obtain ⟨Δs, S'⟩ := S'
      obtain ⟨Δq, Q'⟩ := Q'
      cases eva
      cases evb
      rw [childIndexTyPart_pure] at eh
      have eh' := PartialValue.val_eq eh trivial trivial
      obtain rfl : Δs = (N i).ext ((N i).ext ((N i).ext Γ X') A') B' := congrArg Sigma.fst eh'
      rw [inductiveTyPart_pure X' A' B' S' (sigma_eq_snd eh')] at eq
      obtain rfl : Δq = (N i).ext ((N i).ext Γ X') ((Wf i).W X' A' B' S' (sigma_eq_snd eh')) :=
        PartialValue.val_eq eq trivial trivial
      rw [inductionTargetPart_pure X' A' B' S' (sigma_eq_snd eh')]
      trivial
    rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs, pure_of_dom hq] at eq
    rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs, pure_of_dom hq,
      pure_of_dom hm] at em
    rw [pure_of_dom hx, pure_of_dom ha, pure_of_dom hb, pure_of_dom hs, pure_of_dom hq,
      pure_of_dom hm]
    exact inductionPart_fst_tp_at _ _ _ _ _ _ eva evb eh eq em
  exact ⟨F.germ_sound (F.mono key fun _ h => h.1), F.germ_sound (F.mono key fun _ h => h.2)⟩

end SetFilter

end Cwf
