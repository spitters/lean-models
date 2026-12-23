/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.NaturalModel

/-!
# Universes, `False` and identity types of the filter quotient

The formers `Univ`, `EmptyF` and `ExtIdAll` of `filterCwF N F`, from those of the factors. Each
operation is that of the factor at the indices where its conditions hold: for the decoding `elTotal`
that the term is a code, for `absurdTotal` that the term proves `False`, for `IdTotal` that the two
terms have the same context. The universes are universes à la Tarski (Hofmann, *Syntax and semantics
of dependent types*).
-/

namespace Cwf

universe uI u v w

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C}

/-! ## Universes at one index -/

section Univ

variable (V : N.Univ)

/-- The universe over a context. -/
def UTotal (ℓ : Nat) (Γ : C.Obj) : N.TypeInContext (ℓ + 1) := ⟨Γ, V.U ℓ Γ⟩

/-- The code of a type. -/
def codeTotal {ℓ : Nat} (A : N.TypeInContext ℓ) : N.TermInContext (ℓ + 1) := ⟨A.1, V.code A.2⟩

/-- The decoding, defined when the term is typed by the universe. -/
def elTotal {ℓ : Nat} (t : N.TermInContext (ℓ + 1)) : PartialValue (N.TypeInContext ℓ) :=
  ⟨N.tp t.2 = V.U ℓ t.1, fun h => ⟨t.1, V.el t.2 h⟩⟩

/-- The decoding of partial terms. -/
def elPart {ℓ : Nat} (t : PartialValue (N.TermInContext (ℓ + 1))) : PartialValue (N.TypeInContext ℓ) := PartialValue.bind t (elTotal V)

variable {V}

theorem subVal_UTotal (ℓ : Nat) :
    ∀ (f : C.Arrow) (e : f.2.1 = (UTotal V ℓ f.2.1).1),
      subVal (N.Ty (ℓ + 1)) (fun σ A => N.subTy σ A) f (UTotal V ℓ f.2.1) e = UTotal V ℓ f.1
  | ⟨d, x, σ⟩, e => by
    cases e
    show (⟨d, N.subTy σ (V.U ℓ x)⟩ : N.TypeInContext (ℓ + 1)) = ⟨d, V.U ℓ d⟩
    rw [V.subTy_U]

theorem subVal_codeTotal {ℓ : Nat} :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (e : f.2.1 = A.1),
      subVal (N.Tm (ℓ + 1)) (fun σ t => N.subTm σ t) f (codeTotal V A) e =
        codeTotal V (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)
  | ⟨d, _, σ⟩, ⟨_, A⟩, rfl => by
    show (⟨d, N.subTm σ (V.code A)⟩ : N.TermInContext (ℓ + 1)) = ⟨d, V.code (N.subTy σ A)⟩
    rw [V.subTm_code]

theorem subTyPart_U (ℓ : Nat) {u : PartialValue C.Arrow} {x y : PartialValue C.Obj} (h1 : PartialValue.map Arrow.tgt u = x)
    (h2 : PartialValue.map Arrow.src u = y) :
    N.subTyPart (ℓ + 1) u (PartialValue.map (UTotal V ℓ) x) = PartialValue.map (UTotal V ℓ) y := by
  subst h1 h2
  exact PartialValue.ext ⟨fun h => h.fst, fun hu => ⟨hu, hu, rfl⟩⟩ fun h _ => subVal_UTotal ℓ _ h.snd.snd

theorem tpTotal_codeTotal {ℓ : Nat} : ∀ A : N.TypeInContext ℓ, N.tpTotal (codeTotal V A) = UTotal V ℓ A.1
  | ⟨Γ, A⟩ => by
    show (⟨Γ, N.tp (V.code A)⟩ : N.TypeInContext (ℓ + 1)) = ⟨Γ, V.U ℓ Γ⟩
    rw [V.tp_code]

theorem el_codeTotal {ℓ : Nat} : ∀ (A : N.TypeInContext ℓ) (h : N.tp (V.code A.2) = V.U ℓ A.1),
    (⟨A.1, V.el (V.code A.2) h⟩ : N.TypeInContext ℓ) = A
  | ⟨Γ, A⟩, h => by
    show (⟨Γ, V.el (V.code A) h⟩ : N.TypeInContext ℓ) = ⟨Γ, A⟩
    rw [V.el_code]

theorem code_elTotal {ℓ : Nat} : ∀ (t : N.TermInContext (ℓ + 1)) (h : N.tp t.2 = V.U ℓ t.1),
    (⟨t.1, V.code (V.el t.2 h)⟩ : N.TermInContext (ℓ + 1)) = t
  | ⟨Γ, t⟩, h => by
    show (⟨Γ, V.code (V.el t h)⟩ : N.TermInContext (ℓ + 1)) = ⟨Γ, t⟩
    rw [V.code_el]

theorem tp_codePart {ℓ : Nat} (a : PartialValue (N.TypeInContext ℓ)) :
    PartialValue.map N.tpTotal (PartialValue.map (codeTotal V) a) = PartialValue.map (fun A => UTotal V ℓ A.1) a :=
  PartialValue.ext Iff.rfl fun _ _ => tpTotal_codeTotal _

theorem subTmPart_code {ℓ : Nat} (u : PartialValue C.Arrow) (a : PartialValue (N.TypeInContext ℓ)) :
    N.subTmPart (ℓ + 1) u (PartialValue.map (codeTotal V) a) = PartialValue.map (codeTotal V) (N.subTyPart ℓ u a) :=
  PartialValue.ext Iff.rfl fun h _ => subVal_codeTotal _ _ h.snd.snd

theorem elPart_dom {ℓ : Nat} {t : PartialValue (N.TermInContext (ℓ + 1))}
    (H : PartialValue.map N.tpTotal t = PartialValue.map (fun t => UTotal V ℓ t.1) t) : (elPart V t).dom ↔ t.dom :=
  ⟨fun h => h.fst, fun ht => ⟨ht, sigma_eq_snd (PartialValue.val_eq H ht ht)⟩⟩

theorem elPart_fst {ℓ : Nat} {t : PartialValue (N.TermInContext (ℓ + 1))}
    (H : PartialValue.map N.tpTotal t = PartialValue.map (fun t => UTotal V ℓ t.1) t) :
    PartialValue.map Sigma.fst (elPart V t) = PartialValue.map Sigma.fst t :=
  PartialValue.ext (elPart_dom H) fun _ _ => rfl

theorem el_codePart {ℓ : Nat} (a : PartialValue (N.TypeInContext ℓ)) : elPart V (PartialValue.map (codeTotal V) a) = a :=
  PartialValue.ext ⟨fun h => h.fst, fun ha => ⟨ha, V.tp_code _⟩⟩ fun _ _ => el_codeTotal _ _

theorem code_elPart {ℓ : Nat} {t : PartialValue (N.TermInContext (ℓ + 1))}
    (H : PartialValue.map N.tpTotal t = PartialValue.map (fun t => UTotal V ℓ t.1) t) :
    PartialValue.map (codeTotal V) (elPart V t) = t :=
  PartialValue.ext (elPart_dom H) fun _ _ => code_elTotal _ _

end Univ

/-! ## `False` at one index -/

section Empty

variable (E : N.EmptyF)

/-- `False` over a context. -/
def EmptyTotal (Γ : C.Obj) : N.TypeInContext 0 := ⟨Γ, E.Empty Γ⟩

/-- `False.rec` along the equations of the context and the typing. -/
def absurdVal {ℓ : Nat} : (A : N.TypeInContext ℓ) → (t : N.TermInContext 0) → t.1 = A.1 →
    N.tp t.2 = E.Empty t.1 → N.TermInContext ℓ
  | ⟨Γ, A⟩, ⟨_, t⟩, rfl, h => ⟨Γ, E.absurd A t h⟩

/-- `False.rec`, defined where the equations hold. -/
def absurdTotal {ℓ : Nat} (A : N.TypeInContext ℓ) (t : N.TermInContext 0) : PartialValue (N.TermInContext ℓ) :=
  ⟨∃ _ : t.1 = A.1, N.tp t.2 = E.Empty t.1, fun h => absurdVal E A t h.fst h.snd⟩

/-- `False.rec` of partial values. -/
def absurdPart {ℓ : Nat} (a : PartialValue (N.TypeInContext ℓ)) (t : PartialValue (N.TermInContext 0)) : PartialValue (N.TermInContext ℓ) :=
  PartialValue.bind₂ a t (absurdTotal E)

variable {E}

theorem subVal_EmptyTotal :
    ∀ (f : C.Arrow) (e : f.2.1 = (EmptyTotal E f.2.1).1),
      subVal (N.Ty 0) (fun σ A => N.subTy σ A) f (EmptyTotal E f.2.1) e = EmptyTotal E f.1
  | ⟨d, x, σ⟩, e => by
    cases e
    show (⟨d, N.subTy σ (E.Empty x)⟩ : N.TypeInContext 0) = ⟨d, E.Empty d⟩
    rw [E.subTy_Empty]

theorem tpTotal_absurdVal {ℓ : Nat} :
    ∀ (A : N.TypeInContext ℓ) (t : N.TermInContext 0) (e : t.1 = A.1) (h : N.tp t.2 = E.Empty t.1),
      N.tpTotal (absurdVal E A t e h) = A
  | ⟨Γ, A⟩, ⟨_, t⟩, rfl, h => by
    show (⟨Γ, N.tp (E.absurd A t h)⟩ : N.TypeInContext ℓ) = ⟨Γ, A⟩
    rw [E.tp_absurd]

theorem absurdVal_unique {ℓ : Nat} :
    ∀ (s : N.TermInContext ℓ) (A : N.TypeInContext ℓ) (t : N.TermInContext 0) (e : t.1 = A.1) (h : N.tp t.2 = E.Empty t.1),
      N.tpTotal s = A → s = absurdVal E A t e h
  | ⟨Γ', s⟩, ⟨Γ, A⟩, ⟨_, t⟩, rfl, h, es => by
    have e1 : Γ' = Γ := congrArg Sigma.fst es
    subst e1
    show (⟨Γ', s⟩ : N.TermInContext ℓ) = ⟨Γ', E.absurd A t h⟩
    rw [← E.absurd_unique A t h s (sigma_eq_snd es)]

theorem subTyPart_Empty {u : PartialValue C.Arrow} {x y : PartialValue C.Obj} (h1 : PartialValue.map Arrow.tgt u = x)
    (h2 : PartialValue.map Arrow.src u = y) :
    N.subTyPart 0 u (PartialValue.map (EmptyTotal E) x) = PartialValue.map (EmptyTotal E) y := by
  subst h1 h2
  exact PartialValue.ext ⟨fun h => h.fst, fun hu => ⟨hu, hu, rfl⟩⟩ fun h _ => subVal_EmptyTotal _ h.snd.snd

section Absurd

variable {ℓ : Nat} {a : PartialValue (N.TypeInContext ℓ)} {t : PartialValue (N.TermInContext 0)}

theorem absurdPart_dom (Ht : PartialValue.map Sigma.fst t = PartialValue.map Sigma.fst a)
    (He : PartialValue.map N.tpTotal t = PartialValue.map (fun t => EmptyTotal E t.1) t) : (absurdPart E a t).dom ↔ a.dom := by
  obtain ⟨hd, hv⟩ := PartialValue.map_eq_iff.1 Ht
  exact ⟨fun h => h.fst, fun ha => ⟨ha, hd.2 ha, hv _ _,
    sigma_eq_snd (PartialValue.val_eq He (hd.2 ha) (hd.2 ha))⟩⟩

theorem tp_absurdPart (Ht : PartialValue.map Sigma.fst t = PartialValue.map Sigma.fst a)
    (He : PartialValue.map N.tpTotal t = PartialValue.map (fun t => EmptyTotal E t.1) t) :
    PartialValue.map N.tpTotal (absurdPart E a t) = a :=
  PartialValue.ext (absurdPart_dom Ht He) fun _ _ => tpTotal_absurdVal _ _ _ _

theorem absurd_uniquePart (Ht : PartialValue.map Sigma.fst t = PartialValue.map Sigma.fst a)
    (He : PartialValue.map N.tpTotal t = PartialValue.map (fun t => EmptyTotal E t.1) t) {s : PartialValue (N.TermInContext ℓ)}
    (Hs : PartialValue.map N.tpTotal s = a) : s = absurdPart E a t := by
  have hd := PartialValue.dom_iff Hs
  exact PartialValue.ext (hd.trans (absurdPart_dom Ht He).symm) fun hs _ =>
    absurdVal_unique _ _ _ _ _ (PartialValue.val_eq Hs hs (hd.1 hs))

end Absurd

end Empty

/-! ## Identity types at one index -/

section Id

variable (J : N.ExtIdAll)

/-- The identity type along the equations of the contexts. -/
def IdVal {ℓ : Nat} : (A : N.TypeInContext ℓ) → (a b : N.TermInContext ℓ) → a.1 = A.1 → b.1 = A.1 → N.TypeInContext 0
  | ⟨Γ, A⟩, ⟨_, a⟩, ⟨_, b⟩, rfl, rfl => ⟨Γ, J.Id A a b⟩

/-- The identity type, defined where the contexts agree. -/
def IdTotal {ℓ : Nat} (A : N.TypeInContext ℓ) (a b : N.TermInContext ℓ) : PartialValue (N.TypeInContext 0) :=
  ⟨∃ _ : a.1 = A.1, b.1 = A.1, fun h => IdVal J A a b h.fst h.snd⟩

/-- The identity type of partial values. -/
def IdPart {ℓ : Nat} (A : PartialValue (N.TypeInContext ℓ)) (a b : PartialValue (N.TermInContext ℓ)) : PartialValue (N.TypeInContext 0) :=
  PartialValue.bind₃ A a b (IdTotal J)

/-- Reflexivity along the equation of the contexts. -/
def reflVal {ℓ : Nat} : (A : N.TypeInContext ℓ) → (a : N.TermInContext ℓ) → a.1 = A.1 → N.TermInContext 0
  | ⟨Γ, A⟩, ⟨_, a⟩, rfl => ⟨Γ, J.refl A a⟩

/-- Reflexivity of partial values. -/
def reflPart {ℓ : Nat} (A : PartialValue (N.TypeInContext ℓ)) (a : PartialValue (N.TermInContext ℓ)) : PartialValue (N.TermInContext 0) :=
  PartialValue.bind₂ A a fun A a => ⟨a.1 = A.1, reflVal J A a⟩

variable {J}

theorem IdVal_fst {ℓ : Nat} :
    ∀ (A : N.TypeInContext ℓ) (a b : N.TermInContext ℓ) (e1 : a.1 = A.1) (e2 : b.1 = A.1), (IdVal J A a b e1 e2).1 = A.1
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

theorem subVal_IdVal {ℓ : Nat} :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (a b : N.TermInContext ℓ) (e1 : a.1 = A.1) (e2 : b.1 = A.1)
      (e : f.2.1 = (IdVal J A a b e1 e2).1) (eA : f.2.1 = A.1) (ea : f.2.1 = a.1) (eb : f.2.1 = b.1)
      (e1' : (subVal (N.Tm ℓ) (fun σ t => N.subTm σ t) f a ea).1 =
        (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA).1)
      (e2' : (subVal (N.Tm ℓ) (fun σ t => N.subTm σ t) f b eb).1 =
        (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA).1),
      subVal (N.Ty 0) (fun σ A => N.subTy σ A) f (IdVal J A a b e1 e2) e =
        IdVal J (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
          (subVal (N.Tm ℓ) (fun σ t => N.subTm σ t) f a ea)
          (subVal (N.Tm ℓ) (fun σ t => N.subTm σ t) f b eb) e1' e2'
  := by
  rintro ⟨d, x, σ⟩ ⟨Γ, A⟩ ⟨Γa, a⟩ ⟨Γb, b⟩ e1 e2 e eA ea eb e1' e2'
  change Γa = Γ at e1
  change Γb = Γ at e2
  change x = Γ at eA
  subst e1 e2 eA
  cases e
  cases ea
  cases eb
  cases e1'
  cases e2'
  show (⟨d, N.subTy σ (J.Id A a b)⟩ : N.TypeInContext 0) =
    ⟨d, J.Id (N.subTy σ A) (N.subTm σ a) (N.subTm σ b)⟩
  rw [J.subTy_Id]

theorem reflVal_fst {ℓ : Nat} :
    ∀ (A : N.TypeInContext ℓ) (a : N.TermInContext ℓ) (e : a.1 = A.1), (reflVal J A a e).1 = A.1
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem tpTotal_reflVal {ℓ : Nat} :
    ∀ (A : N.TypeInContext ℓ) (a : N.TermInContext ℓ) (e : a.1 = A.1), N.tpTotal a = A →
      N.tpTotal (reflVal J A a e) = IdVal J A a a e e
  | ⟨Γ, A⟩, ⟨_, a⟩, rfl, h => by
    show (⟨Γ, N.tp (J.refl A a)⟩ : N.TypeInContext 0) = ⟨Γ, J.Id A a a⟩
    rw [J.tp_refl A a (sigma_eq_snd h)]

theorem eq_of_idVal {ℓ : Nat} :
    ∀ (A : N.TypeInContext ℓ) (a b : N.TermInContext ℓ) (t : N.TermInContext 0) (e1 : a.1 = A.1) (e2 : b.1 = A.1),
      N.tpTotal a = A → N.tpTotal b = A → N.tpTotal t = IdVal J A a b e1 e2 → a = b
  | ⟨Γ, A⟩, ⟨_, a⟩, ⟨_, b⟩, ⟨Γt, t⟩, rfl, rfl, ha, hb, ht => by
    have et : Γt = Γ := congrArg Sigma.fst ht
    subst et
    exact congrArg (Sigma.mk Γt) (J.eq_of_id A a b t (sigma_eq_snd ha) (sigma_eq_snd hb)
      (sigma_eq_snd ht))

section IdPart

variable {ℓ : Nat} {A : PartialValue (N.TypeInContext ℓ)} {a b : PartialValue (N.TermInContext ℓ)}

theorem IdPart_dom (Ha : PartialValue.map Sigma.fst a = PartialValue.map Sigma.fst A)
    (Hb : PartialValue.map Sigma.fst b = PartialValue.map Sigma.fst A) : (IdPart J A a b).dom ↔ A.dom := by
  obtain ⟨hda, hva⟩ := PartialValue.map_eq_iff.1 Ha
  obtain ⟨hdb, hvb⟩ := PartialValue.map_eq_iff.1 Hb
  exact ⟨fun h => h.fst, fun hA => ⟨hA, hda.2 hA, hdb.2 hA, hva _ _, hvb _ _⟩⟩

theorem IdPart_fst (Ha : PartialValue.map Sigma.fst a = PartialValue.map Sigma.fst A)
    (Hb : PartialValue.map Sigma.fst b = PartialValue.map Sigma.fst A) :
    PartialValue.map Sigma.fst (IdPart J A a b) = PartialValue.map Sigma.fst A :=
  PartialValue.ext (IdPart_dom Ha Hb) fun _ _ => IdVal_fst _ _ _ _ _

theorem subTyPart_Id {u : PartialValue C.Arrow} (Hu : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst A)
    (Ha : PartialValue.map Sigma.fst a = PartialValue.map Sigma.fst A)
    (Hb : PartialValue.map Sigma.fst b = PartialValue.map Sigma.fst A) :
    N.subTyPart 0 u (IdPart J A a b) =
      IdPart J (N.subTyPart ℓ u A) (N.subTmPart ℓ u a) (N.subTmPart ℓ u b) := by
  obtain ⟨hdu, hvu⟩ := PartialValue.map_eq_iff.1 Hu
  obtain ⟨hda, hva⟩ := PartialValue.map_eq_iff.1 Ha
  obtain ⟨hdb, hvb⟩ := PartialValue.map_eq_iff.1 Hb
  refine PartialValue.ext ⟨fun h => ?_, fun h => ?_⟩ fun h h' => ?_
  · obtain ⟨hu, ⟨hA, ha, hb, _⟩, _⟩ := h
    exact ⟨⟨hu, hA, hvu hu hA⟩, ⟨hu, ha, (hvu hu hA).trans (hva ha hA).symm⟩,
      ⟨hu, hb, (hvu hu hA).trans (hvb hb hA).symm⟩,
      (subVal_fst _ _ _).trans (subVal_fst _ _ _).symm, (subVal_fst _ _ _).trans (subVal_fst _ _ _).symm⟩
  · obtain ⟨⟨hu, hA, _⟩, _⟩ := h
    exact ⟨hu, ⟨hA, hda.2 hA, hdb.2 hA, hva _ _, hvb _ _⟩,
      (hvu hu hA).trans (IdVal_fst _ _ _ _ _).symm⟩
  · exact subVal_IdVal _ _ _ _ _ _ _ _ _ _ _ _

theorem reflPart_fst (Ha : PartialValue.map Sigma.fst a = PartialValue.map Sigma.fst A) :
    PartialValue.map Sigma.fst (reflPart J A a) = PartialValue.map Sigma.fst A := by
  obtain ⟨hda, hva⟩ := PartialValue.map_eq_iff.1 Ha
  exact PartialValue.ext ⟨fun h => h.fst, fun hA => ⟨hA, hda.2 hA, hva _ _⟩⟩ fun _ _ => reflVal_fst _ _ _

theorem tp_reflPart (H : PartialValue.map N.tpTotal a = A) :
    PartialValue.map N.tpTotal (reflPart J A a) = IdPart J A a a := by
  have hd := PartialValue.dom_iff H
  refine PartialValue.ext ⟨fun h => ⟨h.fst, h.snd.fst, h.snd.fst, h.snd.snd, h.snd.snd⟩,
    fun h => ⟨h.fst, h.snd.fst, h.snd.snd.snd.fst⟩⟩ fun h _ => ?_
  exact tpTotal_reflVal _ _ _ (PartialValue.val_eq H _ _)

theorem eq_of_idPart {t : PartialValue (N.TermInContext 0)} (Ha : PartialValue.map N.tpTotal a = A) (Hb : PartialValue.map N.tpTotal b = A)
    (Ht : PartialValue.map N.tpTotal t = IdPart J A a b) : a = b := by
  have hda := PartialValue.dom_iff Ha
  have hdb := PartialValue.dom_iff Hb
  have hdt := PartialValue.dom_iff Ht
  refine PartialValue.ext (hda.trans hdb.symm) fun ha hb => ?_
  have hA := hda.1 ha
  have e1 : (a.val ha).1 = (A.val hA).1 := congrArg Sigma.fst (PartialValue.val_eq Ha ha hA)
  have e2 : (b.val hb).1 = (A.val hA).1 := congrArg Sigma.fst (PartialValue.val_eq Hb hb hA)
  have ht : t.dom := hdt.2 ⟨hA, ha, hb, e1, e2⟩
  exact eq_of_idVal _ _ _ _ e1 e2 (PartialValue.val_eq Ha _ _) (PartialValue.val_eq Hb _ _)
    (PartialValue.val_eq Ht ht ⟨hA, ha, hb, e1, e2⟩)

end IdPart

end Id

end CwF

/-! ## Germs -/

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}

section Univ

variable (V : ∀ i, (N i).Univ)

/-- The germ of universes. -/
def germU (ℓ : Nat) (X : GermObj C F) : GermTy N F (ℓ + 1) := Germ.map F (fun i => PartialValue.map (UTotal (V i) ℓ)) X

/-- The germ of codes. -/
def germCode {ℓ : Nat} (A : GermTy N F ℓ) : GermTm N F (ℓ + 1) :=
  Germ.map F (fun i => PartialValue.map (codeTotal (V i))) A

/-- The germ of decodings. -/
def germEl {ℓ : Nat} (t : GermTm N F (ℓ + 1)) : GermTy N F ℓ := Germ.map F (fun i => elPart (V i)) t

variable {V}

theorem germContext_germU (ℓ : Nat) (X : GermObj C F) : germContext _ (germU V ℓ X) = X :=
  Quotient.inductionOn X fun _ => rfl

theorem germContext_germCode {ℓ : Nat} (A : GermTy N F ℓ) : germContext _ (germCode V A) = germContext _ A :=
  Quotient.inductionOn A fun _ => rfl

theorem germSubTy_germU (ℓ : Nat) {f : GermHom C F} {X Y : GermObj C F} (h1 : germTgt f = X)
    (h2 : germSrc f = Y) : germSubTy N f (germU V ℓ X) = germU V ℓ Y := by
  subst h1 h2
  induction f using Quotient.inductionOn with
  | h f => exact F.germ_sound (F.mono F.univ_mem fun _ _ => subTyPart_U ℓ rfl rfl)

theorem germTp_germCode {ℓ : Nat} (A : GermTy N F ℓ) : germTp N (germCode V A) = germU V ℓ (germContext _ A) := by
  induction A using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono F.univ_mem fun i _ => tp_codePart (a i))

theorem germSubTm_germCode {ℓ : Nat} (f : GermHom C F) (A : GermTy N F ℓ) :
    germSubTm N f (germCode V A) = germCode V (germSubTy N f A) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction A using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono F.univ_mem fun i _ => subTmPart_code (f i) (a i))

theorem germContext_germEl {ℓ : Nat} {t : GermTm N F (ℓ + 1)} (H : germTp N t = germU V ℓ (germContext _ t)) :
    germContext _ (germEl V t) = germContext _ t := by
  induction t using Quotient.inductionOn with
  | h t => exact F.germ_sound (F.mono (F.germ_exact H) fun _ e => elPart_fst e)

theorem germEl_germCode {ℓ : Nat} (A : GermTy N F ℓ) : germEl V (germCode V A) = A := by
  induction A using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono F.univ_mem fun i _ => el_codePart (a i))

theorem germCode_germEl {ℓ : Nat} {t : GermTm N F (ℓ + 1)} (H : germTp N t = germU V ℓ (germContext _ t)) :
    germCode V (germEl V t) = t := by
  induction t using Quotient.inductionOn with
  | h t => exact F.germ_sound (F.mono (F.germ_exact H) fun _ e => code_elPart e)

end Univ

section Empty

variable (E : ∀ i, (N i).EmptyF)

/-- The germ of `False`. -/
def germEmpty (X : GermObj C F) : GermTy N F 0 := Germ.map F (fun i => PartialValue.map (EmptyTotal (E i))) X

/-- The germ of `False.rec`. -/
def germAbsurd {ℓ : Nat} (A : GermTy N F ℓ) (t : GermTm N F 0) : GermTm N F ℓ :=
  Germ.map₂ F (fun i => absurdPart (E i)) A t

variable {E}

theorem germContext_germEmpty (X : GermObj C F) : germContext _ (germEmpty E X) = X :=
  Quotient.inductionOn X fun _ => rfl

theorem germSubTy_germEmpty {f : GermHom C F} {X Y : GermObj C F} (h1 : germTgt f = X) (h2 : germSrc f = Y) :
    germSubTy N f (germEmpty E X) = germEmpty E Y := by
  subst h1 h2
  induction f using Quotient.inductionOn with
  | h f => exact F.germ_sound (F.mono F.univ_mem fun _ _ => subTyPart_Empty rfl rfl)

theorem germTp_germAbsurd {ℓ : Nat} {A : GermTy N F ℓ} {t : GermTm N F 0} (Ht : germContext _ t = germContext _ A)
    (He : germTp N t = germEmpty E (germContext _ t)) : germTp N (germAbsurd E A t) = A := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction t using Quotient.inductionOn with
  | h t =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Ht) (F.germ_exact He))
    fun _ ⟨e1, e2⟩ => tp_absurdPart e1 e2)

theorem germAbsurd_unique {ℓ : Nat} {A : GermTy N F ℓ} {t : GermTm N F 0} (Ht : germContext _ t = germContext _ A)
    (He : germTp N t = germEmpty E (germContext _ t)) {s : GermTm N F ℓ} (Hs : germTp N s = A) :
    s = germAbsurd E A t := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction t using Quotient.inductionOn with
  | h t =>
  induction s using Quotient.inductionOn with
  | h s =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Ht)
    (F.inter_mem (F.germ_exact He) (F.germ_exact Hs))) fun _ ⟨e1, e2, e3⟩ => absurd_uniquePart e1 e2 e3)

end Empty

section Id

variable (J : ∀ i, (N i).ExtIdAll)

/-- The germ of identity types. -/
def germId {ℓ : Nat} (A : GermTy N F ℓ) (a b : GermTm N F ℓ) : GermTy N F 0 :=
  Germ.map₃ F (fun i => IdPart (J i)) A a b

/-- The germ of reflexivity proofs. -/
def germRefl {ℓ : Nat} (A : GermTy N F ℓ) (a : GermTm N F ℓ) : GermTm N F 0 :=
  Germ.map₂ F (fun i => reflPart (J i)) A a

variable {J}

theorem germContext_germId {ℓ : Nat} {A : GermTy N F ℓ} {a b : GermTm N F ℓ} (Ha : germContext _ a = germContext _ A)
    (Hb : germContext _ b = germContext _ A) : germContext _ (germId J A a b) = germContext _ A := by
  induction A using Quotient.inductionOn with
  | h A =>
  induction a using Quotient.inductionOn with
  | h a =>
  induction b using Quotient.inductionOn with
  | h b =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Ha) (F.germ_exact Hb))
    fun _ ⟨e1, e2⟩ => IdPart_fst e1 e2)

theorem germContext_germRefl {ℓ : Nat} {A : GermTy N F ℓ} {a : GermTm N F ℓ} (Ha : germContext _ a = germContext _ A) :
    germContext _ (germRefl J A a) = germContext _ A := by
  induction A using Quotient.inductionOn with
  | h A =>
  induction a using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono (F.germ_exact Ha) fun _ e => reflPart_fst e)

theorem germSubTy_germId {ℓ : Nat} {f : GermHom C F} {A : GermTy N F ℓ} {a b : GermTm N F ℓ}
    (Hu : germTgt f = germContext _ A) (Ha : germContext _ a = germContext _ A) (Hb : germContext _ b = germContext _ A) :
    germSubTy N f (germId J A a b) = germId J (germSubTy N f A) (germSubTm N f a) (germSubTm N f b) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction A using Quotient.inductionOn with
  | h A =>
  induction a using Quotient.inductionOn with
  | h a =>
  induction b using Quotient.inductionOn with
  | h b =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hu)
    (F.inter_mem (F.germ_exact Ha) (F.germ_exact Hb))) fun _ ⟨e1, e2, e3⟩ => subTyPart_Id e1 e2 e3)

theorem germTp_germRefl {ℓ : Nat} {A : GermTy N F ℓ} {a : GermTm N F ℓ} (H : germTp N a = A) :
    germTp N (germRefl J A a) = germId J A a a := by
  subst H
  induction a using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono F.univ_mem fun _ _ => tp_reflPart rfl)

theorem germEq_of_id {ℓ : Nat} {A : GermTy N F ℓ} {a b : GermTm N F ℓ} {t : GermTm N F 0}
    (Ha : germTp N a = A) (Hb : germTp N b = A) (Ht : germTp N t = germId J A a b) : a = b := by
  induction A using Quotient.inductionOn with
  | h A =>
  induction a using Quotient.inductionOn with
  | h a =>
  induction b using Quotient.inductionOn with
  | h b =>
  induction t using Quotient.inductionOn with
  | h t =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Ha)
    (F.inter_mem (F.germ_exact Hb) (F.germ_exact Ht))) fun _ ⟨e1, e2, e3⟩ => eq_of_idPart e1 e2 e3)

end Id

end SetFilter

/-! ## The formers -/

namespace CwF

open SetFilter

variable {I : Type uI} {C : I → Cat.{u, v}} {N : ∀ i, CwF.{u, v, w} (C i)} {F : SetFilter I}

/-- **The universe tower of the filter quotient.** -/
def filterUniv (V : ∀ i, (N i).Univ) : (filterCwF N F).Univ where
  U ℓ X := ⟨germU V ℓ X.1, germContext_germU ℓ X.1⟩
  subTy_U ℓ _ _ σ := Subtype.ext (germSubTy_germU ℓ σ.2.2 σ.2.1)
  code A := ⟨germCode V A.1, (germContext_germCode A.1).trans A.2⟩
  tp_code A := Subtype.ext ((germTp_germCode A.1).trans (congrArg (germU V _) A.2))
  subTm_code σ A := Subtype.ext (germSubTm_germCode σ.1 A.1)
  el a h := ⟨germEl V a.1, (germContext_germEl ((congrArg Subtype.val h).trans
    (congrArg (germU V _) a.2.symm))).trans a.2⟩
  el_code A _ := Subtype.ext (germEl_germCode A.1)
  code_el a h := Subtype.ext (germCode_germEl ((congrArg Subtype.val h).trans
    (congrArg (germU V _) a.2.symm)))

/-- **`False` in the filter quotient.** -/
def filterEmpty (E : ∀ i, (N i).EmptyF) : (filterCwF N F).EmptyF where
  Empty X := ⟨germEmpty E X.1, germContext_germEmpty X.1⟩
  subTy_Empty σ := Subtype.ext (germSubTy_germEmpty σ.2.2 σ.2.1)
  absurd A e he := ⟨germAbsurd E A.1 e.1, ((germContext_germTp _).symm.trans (congrArg (germContext _)
    (germTp_germAbsurd (e.2.trans A.2.symm) ((congrArg Subtype.val he).trans
      (congrArg (germEmpty E) e.2.symm))))).trans A.2⟩
  tp_absurd A e he := Subtype.ext (germTp_germAbsurd (e.2.trans A.2.symm)
    ((congrArg Subtype.val he).trans (congrArg (germEmpty E) e.2.symm)))
  absurd_unique A e he _ ht := Subtype.ext (germAbsurd_unique (e.2.trans A.2.symm)
    ((congrArg Subtype.val he).trans (congrArg (germEmpty E) e.2.symm)) (congrArg Subtype.val ht))

/-- **Identity types of the filter quotient**, with equality reflection. -/
def filterId (J : ∀ i, (N i).ExtIdAll) : (filterCwF N F).ExtIdAll where
  Id A a b := ⟨germId J A.1 a.1 b.1, (germContext_germId (a.2.trans A.2.symm) (b.2.trans A.2.symm)).trans A.2⟩
  subTy_Id σ A a b := Subtype.ext (germSubTy_germId (σ.2.2.trans A.2.symm) (a.2.trans A.2.symm)
    (b.2.trans A.2.symm))
  refl A a := ⟨germRefl J A.1 a.1, (germContext_germRefl (a.2.trans A.2.symm)).trans A.2⟩
  tp_refl _ _ h := Subtype.ext (germTp_germRefl (congrArg Subtype.val h))
  eq_of_id _ _ _ _ ha hb he := Subtype.ext (germEq_of_id (congrArg Subtype.val ha)
    (congrArg Subtype.val hb) (congrArg Subtype.val he))

end CwF

end Cwf
