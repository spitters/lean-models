/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.Weakening
import FilterQuotient.Universe

/-!
# `Π`-types of the filter quotient

`filterPi P` is the `Π`-former of `filterCwF N F` with the level rule `Level.imax`, from the
`Π`-formers `P i` of the factors. `Π`, `λ` and `unlam` are computed at each index (`PiVal`, `lamVal`,
`unlamVal`), where the context of the codomain is the extension by the domain and, for `unlam`, where
the type of the function is the given `Π`-type. Naturality uses the weakenings of
`FilterQuotient.Weakening`.
-/

namespace Cwf

universe uI u v w

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C} (P : N.PiF Level.imax)

/-! ## At one index -/

/-- `Π` along the equation of the context of the codomain. -/
def PiVal {ℓ ℓ' : Nat} : (A : N.TypeInContext ℓ) → (B : N.TypeInContext ℓ') → B.1 = N.extTotal A →
    N.TypeInContext (Level.imax ℓ ℓ')
  | ⟨Γ, A⟩, ⟨_, B⟩, rfl => ⟨Γ, P.Pi A B⟩

/-- `Π` of partial values. -/
def PiPart {ℓ ℓ' : Nat} (a : PartialValue (N.TypeInContext ℓ)) (b : PartialValue (N.TypeInContext ℓ')) : PartialValue (N.TypeInContext (Level.imax ℓ ℓ')) :=
  PartialValue.bind₂ a b fun A B => ⟨B.1 = N.extTotal A, PiVal P A B⟩

/-- `λ` along the equation of the context of the body. -/
def lamVal {ℓ ℓ' : Nat} : (A : N.TypeInContext ℓ) → (b : N.TermInContext ℓ') → b.1 = N.extTotal A →
    N.TermInContext (Level.imax ℓ ℓ')
  | ⟨Γ, A⟩, ⟨_, b⟩, rfl => ⟨Γ, P.lam A b⟩

/-- `λ` of partial values. -/
def lamPart {ℓ ℓ' : Nat} (a : PartialValue (N.TypeInContext ℓ)) (b : PartialValue (N.TermInContext ℓ')) : PartialValue (N.TermInContext (Level.imax ℓ ℓ')) :=
  PartialValue.bind₂ a b fun A b => ⟨b.1 = N.extTotal A, lamVal P A b⟩

/-- `unlam` along the equations of the contexts and the typing. -/
def unlamVal {ℓ ℓ' : Nat} : (A : N.TypeInContext ℓ) → (B : N.TypeInContext ℓ') → (f : N.TermInContext (Level.imax ℓ ℓ')) →
    (e1 : B.1 = N.extTotal A) → f.1 = A.1 → N.tpTotal f = PiVal P A B e1 → N.TermInContext ℓ'
  | ⟨Γ, A⟩, ⟨_, B⟩, ⟨_, f⟩, rfl, rfl, h => ⟨N.ext Γ A, P.unlam A B f (sigma_eq_snd h)⟩

/-- `unlam`, defined where the equations hold. -/
def unlamTotal {ℓ ℓ' : Nat} (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (f : N.TermInContext (Level.imax ℓ ℓ')) :
    PartialValue (N.TermInContext ℓ') :=
  ⟨∃ (e1 : B.1 = N.extTotal A) (_ : f.1 = A.1), N.tpTotal f = PiVal P A B e1,
    fun h => unlamVal P A B f h.fst h.snd.fst h.snd.snd⟩

/-- `unlam` of partial values. -/
def unlamPart {ℓ ℓ' : Nat} (a : PartialValue (N.TypeInContext ℓ)) (b : PartialValue (N.TypeInContext ℓ')) (t : PartialValue (N.TermInContext (Level.imax ℓ ℓ'))) :
    PartialValue (N.TermInContext ℓ') :=
  PartialValue.bind₃ a b t (unlamTotal P)

variable {P}

theorem PiVal_fst {ℓ ℓ' : Nat} :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (e : B.1 = N.extTotal A), (PiVal P A B e).1 = A.1
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem lamVal_fst {ℓ ℓ' : Nat} :
    ∀ (A : N.TypeInContext ℓ) (b : N.TermInContext ℓ') (e : b.1 = N.extTotal A), (lamVal P A b e).1 = A.1
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem unlamVal_fst {ℓ ℓ' : Nat} :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (f : N.TermInContext (Level.imax ℓ ℓ')) (e1 : B.1 = N.extTotal A)
      (e2 : f.1 = A.1) (h : N.tpTotal f = PiVal P A B e1), (unlamVal P A B f e1 e2 h).1 = N.extTotal A
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, rfl, rfl, _ => rfl

theorem tpTotal_lamVal {ℓ ℓ' : Nat} :
    ∀ (A : N.TypeInContext ℓ) (b : N.TermInContext ℓ') (e : b.1 = N.extTotal A),
      N.tpTotal (lamVal P A b e) = PiVal P A (N.tpTotal b) e
  | ⟨Γ, A⟩, ⟨_, b⟩, rfl => by
    show (⟨Γ, N.tp (P.lam A b)⟩ : N.TypeInContext (Level.imax ℓ ℓ')) = ⟨Γ, P.Pi A (N.tp b)⟩
    rw [P.tp_lam]

theorem tpTotal_unlamVal {ℓ ℓ' : Nat} :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (f : N.TermInContext (Level.imax ℓ ℓ')) (e1 : B.1 = N.extTotal A)
      (e2 : f.1 = A.1) (h : N.tpTotal f = PiVal P A B e1), N.tpTotal (unlamVal P A B f e1 e2 h) = B
  | ⟨Γ, A⟩, ⟨_, B⟩, ⟨_, f⟩, rfl, rfl, h => by
    show (⟨N.ext Γ A, N.tp (P.unlam A B f (sigma_eq_snd h))⟩ : N.TypeInContext ℓ') = ⟨N.ext Γ A, B⟩
    rw [P.tp_unlam]

theorem unlamVal_lamVal {ℓ ℓ' : Nat} :
    ∀ (A : N.TypeInContext ℓ) (b : N.TermInContext ℓ') (e : b.1 = N.extTotal A) (e1 : (N.tpTotal b).1 = N.extTotal A)
      (e2 : (lamVal P A b e).1 = A.1) (h : N.tpTotal (lamVal P A b e) = PiVal P A (N.tpTotal b) e1),
      unlamVal P A (N.tpTotal b) (lamVal P A b e) e1 e2 h = b
  | ⟨Γ, A⟩, ⟨_, b⟩, rfl, e1, e2, h => by
    cases e1
    cases e2
    show (⟨N.ext Γ A, P.unlam A (N.tp b) (P.lam A b) (sigma_eq_snd h)⟩ : N.TermInContext ℓ') =
      ⟨N.ext Γ A, b⟩
    rw [P.unlam_lam]

theorem lamVal_unlamVal {ℓ ℓ' : Nat} :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (f : N.TermInContext (Level.imax ℓ ℓ')) (e1 : B.1 = N.extTotal A)
      (e2 : f.1 = A.1) (h : N.tpTotal f = PiVal P A B e1)
      (e : (unlamVal P A B f e1 e2 h).1 = N.extTotal A), lamVal P A (unlamVal P A B f e1 e2 h) e = f
  | ⟨Γ, A⟩, ⟨_, B⟩, ⟨_, f⟩, rfl, rfl, h, e => by
    cases e
    show (⟨Γ, P.lam A (P.unlam A B f (sigma_eq_snd h))⟩ : N.TermInContext (Level.imax ℓ ℓ')) = ⟨Γ, f⟩
    rw [P.lam_unlam]

theorem subVal_PiVal {ℓ ℓ' : Nat} :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (e : B.1 = N.extTotal A)
      (e' : f.2.1 = (PiVal P A B e).1) (eA : f.2.1 = A.1) (eB : (N.wkVal f A eA).2.1 = B.1)
      (e3 : (subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.wkVal f A eA) B eB).1 =
        N.extTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)),
      subVal (N.Ty (Level.imax ℓ ℓ')) (fun σ A => N.subTy σ A) f (PiVal P A B e) e' =
        PiVal P (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
          (subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.wkVal f A eA) B eB) e3
  | ⟨d, _, σ⟩, ⟨_, A⟩, ⟨_, B⟩, rfl, e', rfl, eB, e3 => by
    cases e'
    cases eB
    cases e3
    show (⟨d, N.subTy σ (P.Pi A B)⟩ : N.TypeInContext (Level.imax ℓ ℓ')) =
      ⟨d, P.Pi (N.subTy σ A) (N.subTy (N.wk σ A) B)⟩
    rw [P.subTy_Pi]

theorem subVal_lamVal {ℓ ℓ' : Nat} :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (b : N.TermInContext ℓ') (e : b.1 = N.extTotal A)
      (e' : f.2.1 = (lamVal P A b e).1) (eA : f.2.1 = A.1) (eB : (N.wkVal f A eA).2.1 = b.1)
      (e3 : (subVal (N.Tm ℓ') (fun σ t => N.subTm σ t) (N.wkVal f A eA) b eB).1 =
        N.extTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)),
      subVal (N.Tm (Level.imax ℓ ℓ')) (fun σ t => N.subTm σ t) f (lamVal P A b e) e' =
        lamVal P (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
          (subVal (N.Tm ℓ') (fun σ t => N.subTm σ t) (N.wkVal f A eA) b eB) e3
  | ⟨d, _, σ⟩, ⟨_, A⟩, ⟨_, b⟩, rfl, e', rfl, eB, e3 => by
    cases e'
    cases eB
    cases e3
    show (⟨d, N.subTm σ (P.lam A b)⟩ : N.TermInContext (Level.imax ℓ ℓ')) =
      ⟨d, P.lam (N.subTy σ A) (N.subTm (N.wk σ A) b)⟩
    rw [P.subTm_lam]

section PartialValue

variable {ℓ ℓ' : Nat} {a : PartialValue (N.TypeInContext ℓ)}

theorem PiPart_fst {b : PartialValue (N.TypeInContext ℓ')} (Hb : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a) :
    PartialValue.map Sigma.fst (PiPart P a b) = PartialValue.map Sigma.fst a := by
  obtain ⟨hd, hv⟩ := PartialValue.map_eq_iff.1 Hb
  exact PartialValue.ext ⟨fun h => h.fst, fun ha => ⟨ha, hd.2 ha, hv _ _⟩⟩ fun _ _ => PiVal_fst _ _ _

theorem lamPart_fst {b : PartialValue (N.TermInContext ℓ')} (Hb : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a) :
    PartialValue.map Sigma.fst (lamPart P a b) = PartialValue.map Sigma.fst a := by
  obtain ⟨hd, hv⟩ := PartialValue.map_eq_iff.1 Hb
  exact PartialValue.ext ⟨fun h => h.fst, fun ha => ⟨ha, hd.2 ha, hv _ _⟩⟩ fun _ _ => lamVal_fst _ _ _

theorem tp_lamPart (b : PartialValue (N.TermInContext ℓ')) :
    PartialValue.map N.tpTotal (lamPart P a b) = PiPart P a (PartialValue.map N.tpTotal b) :=
  PartialValue.ext Iff.rfl fun h _ => tpTotal_lamVal _ _ h.snd.snd

theorem subTyPart_Pi {u : PartialValue C.Arrow} {b : PartialValue (N.TypeInContext ℓ')}
    (Hu : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a) (Hb : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a) :
    N.subTyPart (Level.imax ℓ ℓ') u (PiPart P a b) =
      PiPart P (N.subTyPart ℓ u a) (N.subTyPart ℓ' (N.wkPart u a) b) := by
  obtain ⟨hdu, hvu⟩ := PartialValue.map_eq_iff.1 Hu
  obtain ⟨hdb, hvb⟩ := PartialValue.map_eq_iff.1 Hb
  refine PartialValue.ext ⟨fun h => ?_, fun h => ?_⟩ fun h h' => subVal_PiVal _ _ _ _ _ _ _ _
  · obtain ⟨hu, ⟨ha, hb, _⟩, _⟩ := h
    have eA : (u.val hu).2.1 = (a.val ha).1 := hvu hu ha
    have eB : (N.wkVal (u.val hu) (a.val ha) eA).2.1 = (b.val hb).1 :=
      (wkVal_tgt _ _ _).trans (hvb hb ha).symm
    have e3 := (subVal_fst (sub := fun σ A => N.subTy σ A) _ _ eB).trans (wkVal_src _ _ eA)
    exact ⟨⟨hu, ha, eA⟩, ⟨⟨hu, ha, eA⟩, hb, eB⟩, e3⟩
  · obtain ⟨⟨hu, ha, _⟩, ⟨_, hb, _⟩, _⟩ := h
    exact ⟨hu, ⟨ha, hb, hvb hb ha⟩, (hvu hu ha).trans (PiVal_fst _ _ _).symm⟩

theorem subTmPart_lam {u : PartialValue C.Arrow} {b : PartialValue (N.TermInContext ℓ')}
    (Hu : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a) (Hb : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a) :
    N.subTmPart (Level.imax ℓ ℓ') u (lamPart P a b) =
      lamPart P (N.subTyPart ℓ u a) (N.subTmPart ℓ' (N.wkPart u a) b) := by
  obtain ⟨hdu, hvu⟩ := PartialValue.map_eq_iff.1 Hu
  obtain ⟨hdb, hvb⟩ := PartialValue.map_eq_iff.1 Hb
  refine PartialValue.ext ⟨fun h => ?_, fun h => ?_⟩ fun h h' => subVal_lamVal _ _ _ _ _ _ _ _
  · obtain ⟨hu, ⟨ha, hb, _⟩, _⟩ := h
    have eA : (u.val hu).2.1 = (a.val ha).1 := hvu hu ha
    have eB : (N.wkVal (u.val hu) (a.val ha) eA).2.1 = (b.val hb).1 :=
      (wkVal_tgt _ _ _).trans (hvb hb ha).symm
    have e3 := (subVal_fst (sub := fun σ t => N.subTm σ t) _ _ eB).trans (wkVal_src _ _ eA)
    exact ⟨⟨hu, ha, eA⟩, ⟨⟨hu, ha, eA⟩, hb, eB⟩, e3⟩
  · obtain ⟨⟨hu, ha, _⟩, ⟨_, hb, _⟩, _⟩ := h
    exact ⟨hu, ⟨ha, hb, hvb hb ha⟩, (hvu hu ha).trans (lamVal_fst _ _ _).symm⟩

section Unlam

variable {b : PartialValue (N.TypeInContext ℓ')} {t : PartialValue (N.TermInContext (Level.imax ℓ ℓ'))}

theorem unlamPart_dom (Hb : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Ht : PartialValue.map Sigma.fst t = PartialValue.map Sigma.fst a) (Hh : PartialValue.map N.tpTotal t = PiPart P a b) :
    (unlamPart P a b t).dom ↔ a.dom := by
  obtain ⟨hdb, hvb⟩ := PartialValue.map_eq_iff.1 Hb
  obtain ⟨hdt, hvt⟩ := PartialValue.map_eq_iff.1 Ht
  have hdh := PartialValue.dom_iff Hh
  refine ⟨fun h => h.fst, fun ha => ?_⟩
  have hb := hdb.2 ha
  have ht := hdt.2 ha
  exact ⟨ha, hb, ht, hvb hb ha, hvt ht ha, PartialValue.val_eq Hh ht (hdh.1 ht)⟩

theorem unlamPart_fst (Hb : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Ht : PartialValue.map Sigma.fst t = PartialValue.map Sigma.fst a) (Hh : PartialValue.map N.tpTotal t = PiPart P a b) :
    PartialValue.map Sigma.fst (unlamPart P a b t) = PartialValue.map N.extTotal a :=
  PartialValue.ext (unlamPart_dom Hb Ht Hh) fun _ _ => unlamVal_fst _ _ _ _ _ _

theorem tp_unlamPart (Hb : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Ht : PartialValue.map Sigma.fst t = PartialValue.map Sigma.fst a) (Hh : PartialValue.map N.tpTotal t = PiPart P a b) :
    PartialValue.map N.tpTotal (unlamPart P a b t) = b := by
  have hdb := PartialValue.dom_iff Hb
  exact PartialValue.ext ((unlamPart_dom Hb Ht Hh).trans hdb.symm) fun _ _ => tpTotal_unlamVal _ _ _ _ _ _

theorem lam_unlamPart (Hb : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Ht : PartialValue.map Sigma.fst t = PartialValue.map Sigma.fst a) (Hh : PartialValue.map N.tpTotal t = PiPart P a b) :
    lamPart P a (unlamPart P a b t) = t := by
  have hdt := PartialValue.dom_iff Ht
  refine PartialValue.ext ⟨fun h => hdt.2 h.fst, fun ht => ?_⟩ fun h _ => lamVal_unlamVal _ _ _ _ _ _ _
  have hu := (unlamPart_dom Hb Ht Hh).2 (hdt.1 ht)
  exact ⟨hdt.1 ht, hu, unlamVal_fst _ _ _ _ _ _⟩

end Unlam

theorem unlam_lamPart {b : PartialValue (N.TermInContext ℓ')} (Hb : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a) :
    unlamPart P a (PartialValue.map N.tpTotal b) (lamPart P a b) = b := by
  obtain ⟨hdb, hvb⟩ := PartialValue.map_eq_iff.1 Hb
  refine PartialValue.ext ⟨fun h => h.snd.fst, fun hb => ?_⟩ fun h _ => unlamVal_lamVal _ _ _ _ _ _
  have ha := hdb.1 hb
  exact ⟨ha, hb, ⟨ha, hb, hvb hb ha⟩, hvb hb ha, lamVal_fst _ _ _, tpTotal_lamVal _ _ _⟩

end PartialValue

end CwF

/-! ## Germs -/

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}
  (P : ∀ i, (N i).PiF Level.imax)

/-- The germ of `Π`-types. -/
def germPi {ℓ ℓ' : Nat} (A : GermTy N F ℓ) (B : GermTy N F ℓ') : GermTy N F (Level.imax ℓ ℓ') :=
  Germ.map₂ F (fun i => PiPart (P i)) A B

/-- The germ of `λ`-abstractions. -/
def germLam {ℓ ℓ' : Nat} (A : GermTy N F ℓ) (b : GermTm N F ℓ') : GermTm N F (Level.imax ℓ ℓ') :=
  Germ.map₂ F (fun i => lamPart (P i)) A b

/-- The germ of `unlam`. -/
def germUnlam {ℓ ℓ' : Nat} (A : GermTy N F ℓ) (B : GermTy N F ℓ') (t : GermTm N F (Level.imax ℓ ℓ')) :
    GermTm N F ℓ' :=
  Germ.map₃ F (fun i => unlamPart (P i)) A B t

variable {P}

section
variable {ℓ ℓ' : Nat} {A : GermTy N F ℓ}

theorem germContext_germPi {B : GermTy N F ℓ'} (Hb : germContext _ B = germExt N A) : germContext _ (germPi P A B) = germContext _ A := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h b => exact F.germ_sound (F.mono (F.germ_exact Hb) fun _ e => PiPart_fst e)

theorem germContext_germLam {b : GermTm N F ℓ'} (Hb : germContext _ b = germExt N A) : germContext _ (germLam P A b) = germContext _ A := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction b using Quotient.inductionOn with
  | h b => exact F.germ_sound (F.mono (F.germ_exact Hb) fun _ e => lamPart_fst e)

theorem germTp_germLam (b : GermTm N F ℓ') : germTp N (germLam P A b) = germPi P A (germTp N b) := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction b using Quotient.inductionOn with
  | h b => exact F.germ_sound (F.mono F.univ_mem fun i _ => tp_lamPart (b i))

theorem germSubTy_germPi {f : GermHom C F} {B : GermTy N F ℓ'} (Hu : germTgt f = germContext _ A)
    (Hb : germContext _ B = germExt N A) :
    germSubTy N f (germPi P A B) = germPi P (germSubTy N f A) (germSubTy N (germWk N f A) B) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h b =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hu) (F.germ_exact Hb))
    fun _ ⟨e1, e2⟩ => subTyPart_Pi e1 e2)

theorem germSubTm_germLam {f : GermHom C F} {b : GermTm N F ℓ'} (Hu : germTgt f = germContext _ A)
    (Hb : germContext _ b = germExt N A) :
    germSubTm N f (germLam P A b) = germLam P (germSubTy N f A) (germSubTm N (germWk N f A) b) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction b using Quotient.inductionOn with
  | h b =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hu) (F.germ_exact Hb))
    fun _ ⟨e1, e2⟩ => subTmPart_lam e1 e2)

section Unlam

variable {B : GermTy N F ℓ'} {t : GermTm N F (Level.imax ℓ ℓ')}

theorem germContext_germUnlam (Hb : germContext _ B = germExt N A) (Ht : germContext _ t = germContext _ A)
    (Hh : germTp N t = germPi P A B) : germContext _ (germUnlam P A B t) = germExt N A := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h b =>
  induction t using Quotient.inductionOn with
  | h t =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hb)
    (F.inter_mem (F.germ_exact Ht) (F.germ_exact Hh))) fun _ ⟨e1, e2, e3⟩ => unlamPart_fst e1 e2 e3)

theorem germTp_germUnlam (Hb : germContext _ B = germExt N A) (Ht : germContext _ t = germContext _ A)
    (Hh : germTp N t = germPi P A B) : germTp N (germUnlam P A B t) = B := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h b =>
  induction t using Quotient.inductionOn with
  | h t =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hb)
    (F.inter_mem (F.germ_exact Ht) (F.germ_exact Hh))) fun _ ⟨e1, e2, e3⟩ => tp_unlamPart e1 e2 e3)

theorem germLam_germUnlam (Hb : germContext _ B = germExt N A) (Ht : germContext _ t = germContext _ A)
    (Hh : germTp N t = germPi P A B) : germLam P A (germUnlam P A B t) = t := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h b =>
  induction t using Quotient.inductionOn with
  | h t =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hb)
    (F.inter_mem (F.germ_exact Ht) (F.germ_exact Hh))) fun _ ⟨e1, e2, e3⟩ => lam_unlamPart e1 e2 e3)

end Unlam

theorem germUnlam_germLam {b : GermTm N F ℓ'} (Hb : germContext _ b = germExt N A) :
    germUnlam P A (germTp N b) (germLam P A b) = b := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction b using Quotient.inductionOn with
  | h b => exact F.germ_sound (F.mono (F.germ_exact Hb) fun _ e => unlam_lamPart e)

end

end SetFilter

/-! ## The former -/

namespace CwF

open SetFilter

variable {I : Type uI} {C : I → Cat.{u, v}} {N : ∀ i, CwF.{u, v, w} (C i)} {F : SetFilter I}

/-- **`Π`-types of the filter quotient.** -/
def filterPi (P : ∀ i, (N i).PiF Level.imax) : (filterCwF N F).PiF Level.imax where
  Pi A B := ⟨germPi P A.1 B.1, (germContext_germPi B.2).trans A.2⟩
  subTy_Pi σ A B := Subtype.ext ((germSubTy_germPi (σ.2.2.trans A.2.symm) B.2).trans
    (congrArg (fun w => germPi P (germSubTy N σ.1 A.1) (germSubTy N w B.1))
      (germPair_wk (σ.2.2.trans A.2.symm)).symm))
  lam A b := ⟨germLam P A.1 b.1, (germContext_germLam b.2).trans A.2⟩
  tp_lam _ b := Subtype.ext (germTp_germLam b.1)
  subTm_lam σ A b := Subtype.ext ((germSubTm_germLam (σ.2.2.trans A.2.symm) b.2).trans
    (congrArg (fun w => germLam P (germSubTy N σ.1 A.1) (germSubTm N w b.1))
      (germPair_wk (σ.2.2.trans A.2.symm)).symm))
  unlam A B f h := ⟨germUnlam P A.1 B.1 f.1, germContext_germUnlam B.2 (f.2.trans A.2.symm)
    (congrArg Subtype.val h)⟩
  tp_unlam A B f h := Subtype.ext (germTp_germUnlam B.2 (f.2.trans A.2.symm) (congrArg Subtype.val h))
  unlam_lam _ b _ := Subtype.ext (germUnlam_germLam b.2)
  lam_unlam A B f h := Subtype.ext (germLam_germUnlam B.2 (f.2.trans A.2.symm) (congrArg Subtype.val h))

end CwF

end Cwf
