/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.NaturalModel

/-!
# The universe of propositions of the filter quotient

`filterOmega O` is the universe `Ω` of `filterCwF N F`, from those of the factors. Proof irrelevance
and the uniqueness of the classifying proposition hold at each index. The classifier of a subsingleton
germ of types is the germ of the classifiers of the factors, defined where the representative is a
subsingleton (`classifyTotal`).

This uses that a subsingleton of the filter quotient is a subsingleton at the indices of a set of the
filter (`germSub_of_isSubsingleton`). By `isSubsingleton_iff_generic`, a subsingleton is given by an
equation between two terms, and an equation between germs holds on a set of the filter.
-/

namespace Cwf

universe uI u v w

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C} (O : N.OmegaF)

/-! ## At one index -/

/-- A subsingleton without computational content (the domain of the classifier). -/
abbrev SubNoContent {ℓ : Nat} (A : N.TypeInContext ℓ) : Prop := N.IsSubsingleton A.2 ∧ O.NoContent A.2

/-- The classifying proposition, defined at a subsingleton without computational content. -/
def classifyTotal {ℓ : Nat} (A : N.TypeInContext ℓ) : PartialValue (N.TypeInContext 0) :=
  ⟨SubNoContent O A, fun h => ⟨A.1, O.classify A.2 h.1 h.2⟩⟩

/-- The term of the classifying proposition over the subsingleton. -/
def classifyInTotal {ℓ : Nat} (A : N.TypeInContext ℓ) : PartialValue (N.TermInContext 0) :=
  ⟨SubNoContent O A, fun h => ⟨N.extTotal A, O.classifyIn A.2 h.1 h.2⟩⟩

/-- The term of the subsingleton over its classifying proposition. -/
def classifyOutTotal {ℓ : Nat} (A : N.TypeInContext ℓ) : PartialValue (N.TermInContext ℓ) :=
  ⟨SubNoContent O A, fun h => ⟨N.ext A.1 (O.classify A.2 h.1 h.2), O.classifyOut A.2 h.1 h.2⟩⟩

theorem noContent_subVal {ℓ : Nat} : ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (e : f.2.1 = A.1), O.NoContent A.2 →
    O.NoContent (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e).2
  | ⟨_, _, σ⟩, ⟨_, A⟩, rfl, h => O.noContent_subTy σ A h

variable {O}

theorem tpTotal_classifyIn {ℓ : Nat} :
    ∀ (A : N.TypeInContext ℓ) (h : SubNoContent O A) (e : (N.pTotal A).2.1 = ((classifyTotal O A).val h).1),
      N.tpTotal ((classifyInTotal O A).val h) =
        subVal (N.Ty 0) (fun σ A => N.subTy σ A) (N.pTotal A) ((classifyTotal O A).val h) e
  | ⟨Γ, A⟩, h, e => by
    cases e
    show (⟨N.ext Γ A, N.tp (O.classifyIn A h.1 h.2)⟩ : N.TypeInContext 0) =
      ⟨N.ext Γ A, N.subTy (N.p A) (O.classify A h.1 h.2)⟩
    rw [O.tp_classifyIn]

theorem tpTotal_classifyOut {ℓ : Nat} :
    ∀ (A : N.TypeInContext ℓ) (h : SubNoContent O A) (e : (N.pTotal ((classifyTotal O A).val h)).2.1 = A.1),
      N.tpTotal ((classifyOutTotal O A).val h) =
        subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (N.pTotal ((classifyTotal O A).val h)) A e
  | ⟨Γ, A⟩, h, e => by
    cases e
    show (⟨N.ext Γ (O.classify A h.1 h.2), N.tp (O.classifyOut A h.1 h.2)⟩ : N.TypeInContext ℓ) =
      ⟨N.ext Γ (O.classify A h.1 h.2), N.subTy (N.p (O.classify A h.1 h.2)) A⟩
    rw [O.tp_classifyOut]

theorem prop_irrelVal (O : N.OmegaF) : ∀ (s t : N.TermInContext 0), s.1 = t.1 → N.tpTotal s = N.tpTotal t → s = t
  | ⟨Γ, s⟩, ⟨_, t⟩, rfl, h => congrArg (Sigma.mk Γ) (O.prop_irrel s t (sigma_eq_snd h))

theorem prop_extVal (O : N.OmegaF) :
    ∀ (P Q : N.TypeInContext 0) (f g : N.TermInContext 0) (_ : Q.1 = P.1) (e1 : (N.pTotal P).2.1 = Q.1)
      (_ : N.tpTotal f = subVal (N.Ty 0) (fun σ A => N.subTy σ A) (N.pTotal P) Q e1)
      (e2 : (N.pTotal Q).2.1 = P.1)
      (_ : N.tpTotal g = subVal (N.Ty 0) (fun σ A => N.subTy σ A) (N.pTotal Q) P e2), P = Q
  | ⟨Γ, P⟩, ⟨_, Q⟩, ⟨Γf, f⟩, ⟨Γg, g⟩, rfl, e1, hf, e2, hg => by
    cases e1
    cases e2
    have ef : Γf = N.ext Γ P := congrArg Sigma.fst hf
    have eg : Γg = N.ext Γ Q := congrArg Sigma.fst hg
    subst ef eg
    exact congrArg (Sigma.mk Γ) (O.prop_ext P Q f g (sigma_eq_snd hf) (sigma_eq_snd hg))

theorem generic_of_genericVal {ℓ : Nat} :
    ∀ (A : N.TypeInContext ℓ) (e : (N.pTotal A).2.1 = A.1)
      (e' : (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (N.pTotal A) A e)).2.1 = (N.qTotal A).1),
      subVal (N.Tm ℓ) (fun σ t => N.subTm σ t) (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A)
        (N.pTotal A) A e)) (N.qTotal A) e' = N.qTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (N.pTotal A) A e) →
      N.subTm (N.p (N.wkSelf A.2)) (N.q A.2) = N.q (N.wkSelf A.2)
  | ⟨Γ, A⟩, e, e', h => by
    cases e
    cases e'
    exact sigma_eq_snd h

section PartialValue

variable {ℓ : Nat} {a : PartialValue (N.TypeInContext ℓ)}

theorem classifyPart_dom (Hs : ∀ ha : a.dom, SubNoContent O (a.val ha)) :
    (PartialValue.bind a (classifyTotal O)).dom ↔ a.dom :=
  ⟨fun h => h.fst, fun ha => ⟨ha, Hs ha⟩⟩

theorem classifyPart_fst (Hs : ∀ ha : a.dom, SubNoContent O (a.val ha)) :
    PartialValue.map Sigma.fst (PartialValue.bind a (classifyTotal O)) = PartialValue.map Sigma.fst a :=
  PartialValue.ext (classifyPart_dom Hs) fun _ _ => rfl

theorem classifyInPart_fst (Hs : ∀ ha : a.dom, SubNoContent O (a.val ha)) :
    PartialValue.map Sigma.fst (PartialValue.bind a (classifyInTotal O)) = PartialValue.map N.extTotal a :=
  PartialValue.ext (classifyPart_dom (O := O) Hs) fun _ _ => rfl

theorem tp_classifyInPart :
    PartialValue.map N.tpTotal (PartialValue.bind a (classifyInTotal O)) =
      N.subTyPart 0 (PartialValue.map N.pTotal a) (PartialValue.bind a (classifyTotal O)) :=
  PartialValue.ext ⟨fun h => ⟨h.fst, h, rfl⟩, fun h => h.snd.fst⟩
    fun hx h => tpTotal_classifyIn _ hx.snd h.snd.snd

theorem classifyOutPart_fst (Hs : ∀ ha : a.dom, SubNoContent O (a.val ha)) :
    PartialValue.map Sigma.fst (PartialValue.bind a (classifyOutTotal O)) =
      PartialValue.map N.extTotal (PartialValue.bind a (classifyTotal O)) :=
  PartialValue.ext ((classifyPart_dom (O := O) Hs).trans (classifyPart_dom (O := O) Hs).symm) fun _ _ => rfl

theorem tp_classifyOutPart :
    PartialValue.map N.tpTotal (PartialValue.bind a (classifyOutTotal O)) =
      N.subTyPart ℓ (PartialValue.map N.pTotal (PartialValue.bind a (classifyTotal O))) a :=
  PartialValue.ext ⟨fun h => ⟨h, h.fst, rfl⟩, fun h => h.fst⟩
    fun hx h => tpTotal_classifyOut _ hx.snd h.snd.snd

theorem prop_irrelPart (O : N.OmegaF) {s t : PartialValue (N.TermInContext 0)} (Hst : PartialValue.map Sigma.fst s = PartialValue.map Sigma.fst t)
    (Htp : PartialValue.map N.tpTotal s = PartialValue.map N.tpTotal t) : s = t := by
  obtain ⟨hd, hv⟩ := PartialValue.map_eq_iff.1 Hst
  exact PartialValue.ext hd fun hs ht => prop_irrelVal O _ _ (hv hs ht) (PartialValue.val_eq Htp hs ht)

theorem prop_extPart (O : N.OmegaF) {P Q : PartialValue (N.TypeInContext 0)} {f g : PartialValue (N.TermInContext 0)}
    (HQ : PartialValue.map Sigma.fst Q = PartialValue.map Sigma.fst P)
    (Hf : PartialValue.map N.tpTotal f = N.subTyPart 0 (PartialValue.map N.pTotal P) Q)
    (Hg : PartialValue.map N.tpTotal g = N.subTyPart 0 (PartialValue.map N.pTotal Q) P) : P = Q := by
  obtain ⟨hd, hv⟩ := PartialValue.map_eq_iff.1 HQ
  have hdf := PartialValue.dom_iff Hf
  have hdg := PartialValue.dom_iff Hg
  refine PartialValue.ext hd.symm fun hP hQ => ?_
  have e1 : (N.pTotal (P.val hP)).2.1 = (Q.val hQ).1 := (hv hQ hP).symm
  have e2 : (N.pTotal (Q.val hQ)).2.1 = (P.val hP).1 := hv hQ hP
  have hf := hdf.2 ⟨hP, hQ, e1⟩
  have hg := hdg.2 ⟨hQ, hP, e2⟩
  exact prop_extVal O _ _ _ _ (hv hQ hP) e1 (PartialValue.val_eq Hf hf ⟨hP, hQ, e1⟩) e2
    (PartialValue.val_eq Hg hg ⟨hQ, hP, e2⟩)

theorem generic_of_genericPart
    (h : N.subTmPart ℓ (PartialValue.map N.pTotal (N.subTyPart ℓ (PartialValue.map N.pTotal a) a)) (PartialValue.map N.qTotal a) =
      PartialValue.map N.qTotal (N.subTyPart ℓ (PartialValue.map N.pTotal a) a)) (ha : a.dom) :
    N.subTm (N.p (N.wkSelf (a.val ha).2)) (N.q (a.val ha).2) = N.q (N.wkSelf (a.val ha).2) := by
  have e : (N.pTotal (a.val ha)).2.1 = (a.val ha).1 := rfl
  have e' : (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (N.pTotal (a.val ha)) (a.val ha) e)).2.1 =
      (N.qTotal (a.val ha)).1 := subVal_fst (sub := fun σ A => N.subTy σ A) _ _ e
  exact generic_of_genericVal _ e e' (PartialValue.val_eq h ⟨⟨ha, ha, e⟩, ha, e'⟩ ⟨ha, ha, e⟩)

theorem isSubsingleton_of_genericPart
    (h : N.subTmPart ℓ (PartialValue.map N.pTotal (N.subTyPart ℓ (PartialValue.map N.pTotal a) a)) (PartialValue.map N.qTotal a) =
      PartialValue.map N.qTotal (N.subTyPart ℓ (PartialValue.map N.pTotal a) a)) (ha : a.dom) :
    N.IsSubsingleton (a.val ha).2 :=
  (N.isSubsingleton_iff_generic (a.val ha).2).mpr (generic_of_genericPart h ha)

end PartialValue

end CwF

/-! ## Germs -/

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}
  (O : ∀ i, (N i).OmegaF)

/-- A germ of types that is a subsingleton at the indices of a set of the filter, for every
representative. -/
def GermSubsingleton {ℓ : Nat} (A : GermTy N F ℓ) : Prop :=
  ∀ a : ∀ i, PartialValue ((N i).TypeInContext ℓ), F.germ a = A →
    F.mem fun i => ∀ ha : (a i).dom, (N i).IsSubsingleton ((a i).val ha).2

/-- A germ of types **without computational content**: in the factors' `NoContent` at the indices of a
set of the filter, for every representative. -/
def GermNoContent {ℓ : Nat} (A : GermTy N F ℓ) : Prop :=
  ∀ a : ∀ i, PartialValue ((N i).TypeInContext ℓ), F.germ a = A →
    F.mem fun i => ∀ ha : (a i).dom, (O i).NoContent ((a i).val ha).2

/-- The germ of classifying propositions. -/
def germClassify {ℓ : Nat} (A : GermTy N F ℓ) : GermTy N F 0 :=
  Germ.map F (fun i a => PartialValue.bind a (classifyTotal (O i))) A

/-- The germ of the terms of the classifying propositions. -/
def germClassifyIn {ℓ : Nat} (A : GermTy N F ℓ) : GermTm N F 0 :=
  Germ.map F (fun i a => PartialValue.bind a (classifyInTotal (O i))) A

/-- The germ of the terms of the subsingletons. -/
def germClassifyOut {ℓ : Nat} (A : GermTy N F ℓ) : GermTm N F ℓ :=
  Germ.map F (fun i a => PartialValue.bind a (classifyOutTotal (O i))) A

variable {O}

/-- **A subsingleton of the filter quotient is a subsingleton on a set of the filter.** -/
theorem germSub_of_isSubsingleton {ℓ : Nat} {X : (Cat.filterCat C F).Obj}
    (A : (filterCwF N F).Ty ℓ X) (h : (filterCwF N F).IsSubsingleton A) : GermSubsingleton A.1 := by
  intro a ha
  have hg := congrArg Subtype.val (((filterCwF N F).isSubsingleton_iff_generic A).mp h)
  change germSubTm N (germP N (germSubTy N (germP N A.1) A.1)) (germQ N A.1) = germQ N (germSubTy N (germP N A.1) A.1)
    at hg
  rw [← ha] at hg
  exact F.mono (F.germ_exact hg) fun _ e ha => isSubsingleton_of_genericPart e ha

/-- `NoContent` of germs is stable under substitution. -/
theorem germNoContent_germSubTy {ℓ : Nat} (f : GermHom C F) (A : GermTy N F ℓ) (hA : GermNoContent O A) :
    GermNoContent O (germSubTy N f A) := by
  induction f using Quotient.inductionOn with
  | h s =>
  induction A using Quotient.inductionOn with
  | h a =>
  intro c hc
  have e : F.mem fun i => c i = subPart (fun Γ => (N i).Ty ℓ Γ) (fun σ A => (N i).subTy σ A)
      (s i) (a i) := F.germ_exact hc
  refine F.mono (F.inter_mem e (hA a rfl)) fun i ⟨ei, hi⟩ hci => ?_
  have hd := (PartialValue.dom_iff ei).mp hci
  rw [PartialValue.val_eq ei hci hd]
  obtain ⟨_, ha, he⟩ := hd
  exact noContent_subVal (O i) _ _ he (hi ha)

section
variable {ℓ : Nat} {A : GermTy N F ℓ}

theorem germSubNoContent (hs : GermSubsingleton A) (hI : GermNoContent O A) (a : ∀ i, PartialValue ((N i).TypeInContext ℓ)) (e : F.germ a = A) :
    F.mem fun i => ∀ ha : (a i).dom, SubNoContent (O i) ((a i).val ha) :=
  F.mono (F.inter_mem (hs a e) (hI a e)) fun _ ⟨h₁, h₂⟩ ha => ⟨h₁ ha, h₂ ha⟩

theorem germContext_germClassify (hs : GermSubsingleton A) (hI : GermNoContent O A) : germContext _ (germClassify O A) = germContext _ A := by
  induction A using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono (germSubNoContent hs hI a rfl) fun _ e => classifyPart_fst e)

theorem germContext_germClassifyIn (hs : GermSubsingleton A) (hI : GermNoContent O A) :
    germContext _ (germClassifyIn O A) = germExt N A := by
  induction A using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono (germSubNoContent hs hI a rfl) fun _ e => classifyInPart_fst e)

theorem germContext_germClassifyOut (hs : GermSubsingleton A) (hI : GermNoContent O A) :
    germContext _ (germClassifyOut O A) = germExt N (germClassify O A) := by
  induction A using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono (germSubNoContent hs hI a rfl) fun _ e => classifyOutPart_fst e)

theorem germTp_germClassifyIn : germTp N (germClassifyIn O A) = germSubTy N (germP N A) (germClassify O A) := by
  induction A using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono F.univ_mem fun _ _ => tp_classifyInPart)

theorem germTp_germClassifyOut : germTp N (germClassifyOut O A) = germSubTy N (germP N (germClassify O A)) A := by
  induction A using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono F.univ_mem fun _ _ => tp_classifyOutPart)

end

theorem germProp_irrel (O : ∀ i, (N i).OmegaF) {s t : GermTm N F 0} (Hst : germContext _ s = germContext _ t) (Htp : germTp N s = germTp N t) :
    s = t := by
  induction s using Quotient.inductionOn with
  | h s =>
  induction t using Quotient.inductionOn with
  | h t =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hst) (F.germ_exact Htp))
    fun i ⟨e1, e2⟩ => prop_irrelPart (O i) e1 e2)

theorem germProp_ext (O : ∀ i, (N i).OmegaF) {P Q : GermTy N F 0} {f g : GermTm N F 0} (HQ : germContext _ Q = germContext _ P)
    (Hf : germTp N f = germSubTy N (germP N P) Q) (Hg : germTp N g = germSubTy N (germP N Q) P) : P = Q := by
  induction P using Quotient.inductionOn with
  | h P =>
  induction Q using Quotient.inductionOn with
  | h Q =>
  induction f using Quotient.inductionOn with
  | h f =>
  induction g using Quotient.inductionOn with
  | h g =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact HQ)
    (F.inter_mem (F.germ_exact Hf) (F.germ_exact Hg))) fun i ⟨e1, e2, e3⟩ =>
      prop_extPart (O i) e1 e2 e3)

end SetFilter

/-! ## The former -/

namespace CwF

open SetFilter

variable {I : Type uI} {C : I → Cat.{u, v}} {N : ∀ i, CwF.{u, v, w} (C i)} {F : SetFilter I}

/-- **`Ω` of the filter quotient.** -/
def filterOmega (O : ∀ i, (N i).OmegaF) : (filterCwF N F).OmegaF where
  prop_irrel s t h := Subtype.ext (germProp_irrel O (s.2.trans t.2.symm)
    (congrArg Subtype.val h))
  NoContent A := GermNoContent O A.1
  noContent_subTy σ A hI := germNoContent_germSubTy σ.1 A.1 hI
  noContent_prop _ := fun _ _ => F.mono F.univ_mem fun i _ _ => (O i).noContent_prop _
  classify A h hI :=
    ⟨germClassify O A.1, (germContext_germClassify (germSub_of_isSubsingleton A h) hI).trans A.2⟩
  classifyIn A h hI := ⟨germClassifyIn O A.1, germContext_germClassifyIn (germSub_of_isSubsingleton A h) hI⟩
  tp_classifyIn _ _ _ := Subtype.ext germTp_germClassifyIn
  classifyOut A h hI := ⟨germClassifyOut O A.1, germContext_germClassifyOut (germSub_of_isSubsingleton A h) hI⟩
  tp_classifyOut _ _ _ := Subtype.ext germTp_germClassifyOut
  prop_ext P Q _ _ hf hg := Subtype.ext (germProp_ext O (Q.2.trans P.2.symm)
    (congrArg Subtype.val hf) (congrArg Subtype.val hg))

end CwF

end Cwf
