/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.NaturalModel
import Cwf.Bool

/-!
# The type of two elements of the filter quotient

`filterBool Bo` is the former `BoolF` of `filterCwF N F`, from those of the factors. The type, its
two elements and their sections are computed at each index. The elimination is that of the factor
where the family lives over the extension by the type and the two cases have the types given by the
sections of the two elements (`elimVal`, `elimPart`). The section of `true` in the filter quotient is
the germ of the sections in the factors (`germPair_germSecTt`).
-/

namespace Cwf

universe uI u v w

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C} (Bo : N.BoolF)

/-! ## At one index -/

/-- `Bool` with its context. -/
def BoolF.BTotal (Γ : C.Obj) : N.TypeInContext 1 := ⟨Γ, Bo.B Γ⟩

/-- `true` with its context. -/
def BoolF.ttTotal (Γ : C.Obj) : N.TermInContext 1 := ⟨Γ, Bo.tt Γ⟩

/-- `false` with its context. -/
def BoolF.ffTotal (Γ : C.Obj) : N.TermInContext 1 := ⟨Γ, Bo.ff Γ⟩

/-- The extension by `Bool`. -/
def BoolF.extBTotal (Γ : C.Obj) : C.Obj := N.ext Γ (Bo.B Γ)

/-- The section of `true`. -/
def BoolF.secTtTotal (Γ : C.Obj) : C.Arrow := ⟨Γ, N.ext Γ (Bo.B Γ), N.sec (Bo.tt Γ) (Bo.tp_tt Γ)⟩

/-- The section of `false`. -/
def BoolF.secFfTotal (Γ : C.Obj) : C.Arrow := ⟨Γ, N.ext Γ (Bo.B Γ), N.sec (Bo.ff Γ) (Bo.tp_ff Γ)⟩

/-- The elimination along the equations of the contexts and the typings of the cases. -/
def BoolF.elimVal {k : Nat} : (Γ : C.Obj) → (P : N.TypeInContext k) → (t f : N.TermInContext k) →
    (eP : N.ext Γ (Bo.B Γ) = P.1) → t.1 = Γ → f.1 = Γ →
    N.tpTotal t = subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secTtTotal Γ) P eP →
    N.tpTotal f = subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secFfTotal Γ) P eP → N.TermInContext k
  | Γ, ⟨_, P⟩, ⟨_, t⟩, ⟨_, f⟩, rfl, rfl, rfl, ht, hf =>
    ⟨N.ext Γ (Bo.B Γ), Bo.elim P t f (sigma_eq_snd ht) (sigma_eq_snd hf)⟩

/-- The domain of the elimination at one index. -/
def BoolF.elimDomVal {k : Nat} (Γ : C.Obj) (P : N.TypeInContext k) (t f : N.TermInContext k) : Prop :=
  ∃ (eP : N.ext Γ (Bo.B Γ) = P.1) (_ : t.1 = Γ) (_ : f.1 = Γ)
    (_ : N.tpTotal t = subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secTtTotal Γ) P eP),
    N.tpTotal f = subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secFfTotal Γ) P eP

/-- The elimination, defined where the equations hold. -/
def BoolF.elimTotal {k : Nat} (Γ : C.Obj) (P : N.TypeInContext k) (t f : N.TermInContext k) : PartialValue (N.TermInContext k) :=
  ⟨Bo.elimDomVal Γ P t f, fun h => Bo.elimVal Γ P t f h.fst h.snd.fst h.snd.snd.fst
    h.snd.snd.snd.fst h.snd.snd.snd.snd⟩

/-- The elimination of partial values. -/
def BoolF.elimPart {k : Nat} (x : PartialValue C.Obj) (p : PartialValue (N.TypeInContext k)) (t f : PartialValue (N.TermInContext k)) :
    PartialValue (N.TermInContext k) :=
  PartialValue.bind₄ x p t f (Bo.elimTotal)

variable {Bo}

theorem BoolF.elimVal_fst {k : Nat} :
    ∀ (Γ : C.Obj) (P : N.TypeInContext k) (t f : N.TermInContext k) (eP : N.ext Γ (Bo.B Γ) = P.1) (et : t.1 = Γ)
      (ef : f.1 = Γ) (ht : N.tpTotal t = subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secTtTotal Γ) P eP)
      (hf : N.tpTotal f = subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secFfTotal Γ) P eP),
      (Bo.elimVal Γ P t f eP et ef ht hf).1 = Bo.extBTotal Γ
  | Γ, ⟨_, _P⟩, ⟨_, _t⟩, ⟨_, _f⟩, rfl, rfl, rfl, _, _ => rfl

theorem BoolF.tpTotal_elimVal {k : Nat} :
    ∀ (Γ : C.Obj) (P : N.TypeInContext k) (t f : N.TermInContext k) (eP : N.ext Γ (Bo.B Γ) = P.1) (et : t.1 = Γ)
      (ef : f.1 = Γ) (ht : N.tpTotal t = subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secTtTotal Γ) P eP)
      (hf : N.tpTotal f = subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secFfTotal Γ) P eP),
      N.tpTotal (Bo.elimVal Γ P t f eP et ef ht hf) = P
  | Γ, ⟨_, P⟩, ⟨_, t⟩, ⟨_, f⟩, rfl, rfl, rfl, ht, hf => by
    show (⟨N.ext Γ (Bo.B Γ), N.tp (Bo.elim P t f (sigma_eq_snd ht) (sigma_eq_snd hf))⟩ :
      N.TypeInContext k) = ⟨N.ext Γ (Bo.B Γ), P⟩
    exact congrArg (Sigma.mk _) (Bo.tp_elim _ _ _ _ _)

theorem BoolF.subVal_secTt_elimVal {k : Nat} :
    ∀ (Γ : C.Obj) (P : N.TypeInContext k) (t f : N.TermInContext k) (eP : N.ext Γ (Bo.B Γ) = P.1) (et : t.1 = Γ)
      (ef : f.1 = Γ) (ht : N.tpTotal t = subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secTtTotal Γ) P eP)
      (hf : N.tpTotal f = subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secFfTotal Γ) P eP)
      (e : (Bo.secTtTotal Γ).2.1 = (Bo.elimVal Γ P t f eP et ef ht hf).1),
      subVal (N.Tm k) (fun σ t => N.subTm σ t) (Bo.secTtTotal Γ) (Bo.elimVal Γ P t f eP et ef ht hf) e = t
  | Γ, ⟨_, P⟩, ⟨_, t⟩, ⟨_, f⟩, rfl, rfl, rfl, ht, hf, e => by
    cases e
    show (⟨Γ, N.subTm (N.sec (Bo.tt Γ) (Bo.tp_tt Γ))
      (Bo.elim P t f (sigma_eq_snd ht) (sigma_eq_snd hf))⟩ : N.TermInContext k) = ⟨Γ, t⟩
    exact congrArg (Sigma.mk _) (Bo.elim_tt _ _ _ _ _)

theorem BoolF.subVal_secFf_elimVal {k : Nat} :
    ∀ (Γ : C.Obj) (P : N.TypeInContext k) (t f : N.TermInContext k) (eP : N.ext Γ (Bo.B Γ) = P.1) (et : t.1 = Γ)
      (ef : f.1 = Γ) (ht : N.tpTotal t = subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secTtTotal Γ) P eP)
      (hf : N.tpTotal f = subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secFfTotal Γ) P eP)
      (e : (Bo.secFfTotal Γ).2.1 = (Bo.elimVal Γ P t f eP et ef ht hf).1),
      subVal (N.Tm k) (fun σ t => N.subTm σ t) (Bo.secFfTotal Γ) (Bo.elimVal Γ P t f eP et ef ht hf) e = f
  | Γ, ⟨_, P⟩, ⟨_, t⟩, ⟨_, f⟩, rfl, rfl, rfl, ht, hf, e => by
    cases e
    show (⟨Γ, N.subTm (N.sec (Bo.ff Γ) (Bo.tp_ff Γ))
      (Bo.elim P t f (sigma_eq_snd ht) (sigma_eq_snd hf))⟩ : N.TermInContext k) = ⟨Γ, f⟩
    exact congrArg (Sigma.mk _) (Bo.elim_ff _ _ _ _ _)

theorem BoolF.elimVal_unique {k : Nat} :
    ∀ (Γ : C.Obj) (P : N.TypeInContext k) (s : N.TermInContext k) (_ : s.1 = Bo.extBTotal Γ) (_ : N.tpTotal s = P)
      (e1 : (Bo.secTtTotal Γ).2.1 = s.1) (e2 : (Bo.secFfTotal Γ).2.1 = s.1)
      (eP : N.ext Γ (Bo.B Γ) = P.1)
      (et : (subVal (N.Tm k) (fun σ t => N.subTm σ t) (Bo.secTtTotal Γ) s e1).1 = Γ)
      (ef : (subVal (N.Tm k) (fun σ t => N.subTm σ t) (Bo.secFfTotal Γ) s e2).1 = Γ)
      (ht : N.tpTotal (subVal (N.Tm k) (fun σ t => N.subTm σ t) (Bo.secTtTotal Γ) s e1) =
        subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secTtTotal Γ) P eP)
      (hf : N.tpTotal (subVal (N.Tm k) (fun σ t => N.subTm σ t) (Bo.secFfTotal Γ) s e2) =
        subVal (N.Ty k) (fun σ A => N.subTy σ A) (Bo.secFfTotal Γ) P eP),
      s = Bo.elimVal Γ P _ _ eP et ef ht hf
  | Γ, ⟨_, P⟩, ⟨_, s⟩, es, hs, e1, e2, eP, et, ef, ht, hf => by
    change _ = N.ext Γ (Bo.B Γ) at es
    subst es
    cases eP
    show (⟨N.ext Γ (Bo.B Γ), s⟩ : N.TermInContext k) = ⟨N.ext Γ (Bo.B Γ), Bo.elim P
      (N.subTm (N.sec (Bo.tt Γ) (Bo.tp_tt Γ)) s) (N.subTm (N.sec (Bo.ff Γ) (Bo.tp_ff Γ)) s)
      (sigma_eq_snd ht) (sigma_eq_snd hf)⟩
    exact congrArg (Sigma.mk _) (Bo.elim_unique P s (sigma_eq_snd hs) _ _)

theorem BoolF.subVal_BTotal : ∀ (f : C.Arrow) (Γ : C.Obj) (e : f.2.1 = (Bo.BTotal Γ).1),
    subVal (N.Ty 1) (fun σ A => N.subTy σ A) f (Bo.BTotal Γ) e = Bo.BTotal f.1
  | ⟨d, _, σ⟩, _, rfl => by
    show (⟨d, N.subTy σ (Bo.B _)⟩ : N.TypeInContext 1) = ⟨d, Bo.B d⟩
    rw [Bo.subTy_B]

theorem BoolF.subVal_ttTotal : ∀ (f : C.Arrow) (Γ : C.Obj) (e : f.2.1 = (Bo.ttTotal Γ).1),
    subVal (N.Tm 1) (fun σ t => N.subTm σ t) f (Bo.ttTotal Γ) e = Bo.ttTotal f.1
  | ⟨d, _, σ⟩, _, rfl => by
    show (⟨d, N.subTm σ (Bo.tt _)⟩ : N.TermInContext 1) = ⟨d, Bo.tt d⟩
    rw [Bo.subTm_tt]

theorem BoolF.subVal_ffTotal : ∀ (f : C.Arrow) (Γ : C.Obj) (e : f.2.1 = (Bo.ffTotal Γ).1),
    subVal (N.Tm 1) (fun σ t => N.subTm σ t) f (Bo.ffTotal Γ) e = Bo.ffTotal f.1
  | ⟨d, _, σ⟩, _, rfl => by
    show (⟨d, N.subTm σ (Bo.ff _)⟩ : N.TermInContext 1) = ⟨d, Bo.ff d⟩
    rw [Bo.subTm_ff]

theorem BoolF.tpTotal_ttTotal (Γ : C.Obj) : N.tpTotal (Bo.ttTotal Γ) = Bo.BTotal Γ := by
  show (⟨Γ, N.tp (Bo.tt Γ)⟩ : N.TypeInContext 1) = ⟨Γ, Bo.B Γ⟩
  rw [Bo.tp_tt]

theorem BoolF.tpTotal_ffTotal (Γ : C.Obj) : N.tpTotal (Bo.ffTotal Γ) = Bo.BTotal Γ := by
  show (⟨Γ, N.tp (Bo.ff Γ)⟩ : N.TypeInContext 1) = ⟨Γ, Bo.B Γ⟩
  rw [Bo.tp_ff]

/-! ## Laws of the partial values -/

section PartialValue

theorem BoolF.subTyPart_BTotal {u : PartialValue C.Arrow} {x : PartialValue C.Obj} (Hu : PartialValue.map Arrow.tgt u = x) :
    N.subTyPart 1 u (PartialValue.map Bo.BTotal x) = PartialValue.map Bo.BTotal (PartialValue.map Arrow.src u) := by
  have hd := PartialValue.dom_iff Hu
  exact PartialValue.ext ⟨fun h => h.fst, fun hu => ⟨hu, hd.1 hu, PartialValue.val_eq Hu hu (hd.1 hu)⟩⟩
    fun _ _ => BoolF.subVal_BTotal _ _ _

theorem BoolF.subTmPart_ttTotal {u : PartialValue C.Arrow} {x : PartialValue C.Obj} (Hu : PartialValue.map Arrow.tgt u = x) :
    N.subTmPart 1 u (PartialValue.map Bo.ttTotal x) = PartialValue.map Bo.ttTotal (PartialValue.map Arrow.src u) := by
  have hd := PartialValue.dom_iff Hu
  exact PartialValue.ext ⟨fun h => h.fst, fun hu => ⟨hu, hd.1 hu, PartialValue.val_eq Hu hu (hd.1 hu)⟩⟩
    fun _ _ => BoolF.subVal_ttTotal _ _ _

theorem BoolF.subTmPart_ffTotal {u : PartialValue C.Arrow} {x : PartialValue C.Obj} (Hu : PartialValue.map Arrow.tgt u = x) :
    N.subTmPart 1 u (PartialValue.map Bo.ffTotal x) = PartialValue.map Bo.ffTotal (PartialValue.map Arrow.src u) := by
  have hd := PartialValue.dom_iff Hu
  exact PartialValue.ext ⟨fun h => h.fst, fun hu => ⟨hu, hd.1 hu, PartialValue.val_eq Hu hu (hd.1 hu)⟩⟩
    fun _ _ => BoolF.subVal_ffTotal _ _ _

theorem BoolF.pairPart_secTt (x : PartialValue C.Obj) :
    N.pairPart (PartialValue.map idTotal x) (PartialValue.map Bo.ttTotal x) (PartialValue.map Bo.BTotal x) = PartialValue.map Bo.secTtTotal x :=
  PartialValue.ext ⟨fun h => h.fst, fun hx => ⟨hx, hx, hx, rfl, rfl, by
    show (⟨_, N.tp (Bo.tt _)⟩ : N.TypeInContext 1) = ⟨_, N.subTy (C.id _) (Bo.B _)⟩
    rw [Bo.tp_tt, N.subTy_id]; rfl⟩⟩ fun _ _ => rfl

theorem BoolF.pairPart_secFf (x : PartialValue C.Obj) :
    N.pairPart (PartialValue.map idTotal x) (PartialValue.map Bo.ffTotal x) (PartialValue.map Bo.BTotal x) = PartialValue.map Bo.secFfTotal x :=
  PartialValue.ext ⟨fun h => h.fst, fun hx => ⟨hx, hx, hx, rfl, rfl, by
    show (⟨_, N.tp (Bo.ff _)⟩ : N.TypeInContext 1) = ⟨_, N.subTy (C.id _) (Bo.B _)⟩
    rw [Bo.tp_ff, N.subTy_id]; rfl⟩⟩ fun _ _ => rfl

variable {k : Nat} {x : PartialValue C.Obj} {p : PartialValue (N.TypeInContext k)} {t f : PartialValue (N.TermInContext k)}

theorem BoolF.elimPart_dom (Hp : PartialValue.map Sigma.fst p = PartialValue.map Bo.extBTotal x)
    (Ht : PartialValue.map Sigma.fst t = x) (Hf : PartialValue.map Sigma.fst f = x)
    (Hht : PartialValue.map N.tpTotal t = N.subTyPart k (PartialValue.map Bo.secTtTotal x) p)
    (Hhf : PartialValue.map N.tpTotal f = N.subTyPart k (PartialValue.map Bo.secFfTotal x) p) :
    (Bo.elimPart x p t f).dom ↔ x.dom := by
  obtain ⟨hdp, hvp⟩ := PartialValue.map_eq_iff.1 Hp
  have hdt := PartialValue.dom_iff Ht
  have hdf := PartialValue.dom_iff Hf
  refine ⟨fun h => h.fst, fun hx => ?_⟩
  have hp := hdp.2 hx
  have ht := hdt.2 hx
  have hf := hdf.2 hx
  exact ⟨hx, hp, ht, hf, (hvp hp hx).symm, PartialValue.val_eq Ht ht hx, PartialValue.val_eq Hf hf hx,
    PartialValue.val_eq Hht ht ⟨hx, hp, (hvp hp hx).symm⟩, PartialValue.val_eq Hhf hf ⟨hx, hp, (hvp hp hx).symm⟩⟩

theorem BoolF.elimPart_fst (Hp : PartialValue.map Sigma.fst p = PartialValue.map Bo.extBTotal x)
    (Ht : PartialValue.map Sigma.fst t = x) (Hf : PartialValue.map Sigma.fst f = x)
    (Hht : PartialValue.map N.tpTotal t = N.subTyPart k (PartialValue.map Bo.secTtTotal x) p)
    (Hhf : PartialValue.map N.tpTotal f = N.subTyPart k (PartialValue.map Bo.secFfTotal x) p) :
    PartialValue.map Sigma.fst (Bo.elimPart x p t f) = PartialValue.map Bo.extBTotal x :=
  PartialValue.ext (BoolF.elimPart_dom Hp Ht Hf Hht Hhf) fun _ _ => BoolF.elimVal_fst _ _ _ _ _ _ _ _ _

theorem BoolF.tp_elimPart (Hp : PartialValue.map Sigma.fst p = PartialValue.map Bo.extBTotal x)
    (Ht : PartialValue.map Sigma.fst t = x) (Hf : PartialValue.map Sigma.fst f = x)
    (Hht : PartialValue.map N.tpTotal t = N.subTyPart k (PartialValue.map Bo.secTtTotal x) p)
    (Hhf : PartialValue.map N.tpTotal f = N.subTyPart k (PartialValue.map Bo.secFfTotal x) p) :
    PartialValue.map N.tpTotal (Bo.elimPart x p t f) = p := by
  have hdp := PartialValue.dom_iff Hp
  exact PartialValue.ext ((BoolF.elimPart_dom Hp Ht Hf Hht Hhf).trans hdp.symm)
    fun _ _ => BoolF.tpTotal_elimVal _ _ _ _ _ _ _ _ _

theorem BoolF.elimPart_tt (Hp : PartialValue.map Sigma.fst p = PartialValue.map Bo.extBTotal x)
    (Ht : PartialValue.map Sigma.fst t = x) (Hf : PartialValue.map Sigma.fst f = x)
    (Hht : PartialValue.map N.tpTotal t = N.subTyPart k (PartialValue.map Bo.secTtTotal x) p)
    (Hhf : PartialValue.map N.tpTotal f = N.subTyPart k (PartialValue.map Bo.secFfTotal x) p) :
    N.subTmPart k (PartialValue.map Bo.secTtTotal x) (Bo.elimPart x p t f) = t := by
  have hdt := PartialValue.dom_iff Ht
  refine PartialValue.ext ⟨fun h => hdt.2 h.fst, fun ht => ?_⟩
    fun _ _ => BoolF.subVal_secTt_elimVal _ _ _ _ _ _ _ _ _ _
  have hx := hdt.1 ht
  exact ⟨hx, (BoolF.elimPart_dom Hp Ht Hf Hht Hhf).2 hx, (BoolF.elimVal_fst _ _ _ _ _ _ _ _ _).symm⟩

theorem BoolF.elimPart_ff (Hp : PartialValue.map Sigma.fst p = PartialValue.map Bo.extBTotal x)
    (Ht : PartialValue.map Sigma.fst t = x) (Hf : PartialValue.map Sigma.fst f = x)
    (Hht : PartialValue.map N.tpTotal t = N.subTyPart k (PartialValue.map Bo.secTtTotal x) p)
    (Hhf : PartialValue.map N.tpTotal f = N.subTyPart k (PartialValue.map Bo.secFfTotal x) p) :
    N.subTmPart k (PartialValue.map Bo.secFfTotal x) (Bo.elimPart x p t f) = f := by
  have hdf := PartialValue.dom_iff Hf
  refine PartialValue.ext ⟨fun h => hdf.2 h.fst, fun hf => ?_⟩
    fun _ _ => BoolF.subVal_secFf_elimVal _ _ _ _ _ _ _ _ _ _
  have hx := hdf.1 hf
  exact ⟨hx, (BoolF.elimPart_dom Hp Ht Hf Hht Hhf).2 hx, (BoolF.elimVal_fst _ _ _ _ _ _ _ _ _).symm⟩

theorem BoolF.elimPart_unique {s : PartialValue (N.TermInContext k)} (Hs : PartialValue.map Sigma.fst s = PartialValue.map Bo.extBTotal x)
    (Hss : PartialValue.map N.tpTotal s = p)
    (Hht : PartialValue.map N.tpTotal (N.subTmPart k (PartialValue.map Bo.secTtTotal x) s) = N.subTyPart k (PartialValue.map Bo.secTtTotal x) p)
    (Hhf : PartialValue.map N.tpTotal (N.subTmPart k (PartialValue.map Bo.secFfTotal x) s) =
      N.subTyPart k (PartialValue.map Bo.secFfTotal x) p) :
    s = Bo.elimPart x p (N.subTmPart k (PartialValue.map Bo.secTtTotal x) s) (N.subTmPart k (PartialValue.map Bo.secFfTotal x) s) := by
  obtain ⟨hds, hvs⟩ := PartialValue.map_eq_iff.1 Hs
  have hdp := PartialValue.dom_iff Hss
  refine PartialValue.ext ⟨fun hs => ?_, fun h => hds.2 h.fst⟩ fun hs _ =>
    BoolF.elimVal_unique _ _ _ (hvs hs (hds.1 hs)) (PartialValue.val_eq Hss hs (hdp.1 hs)) _ _ _ _ _ _ _
  have hx := hds.1 hs
  have hp := hdp.1 hs
  have eP : N.ext (x.val hx) (Bo.B (x.val hx)) = (p.val hp).1 :=
    (hvs hs hx).symm.trans (congrArg Sigma.fst (PartialValue.val_eq Hss hs hp))
  have hT : (N.subTmPart k (PartialValue.map Bo.secTtTotal x) s).dom := ⟨hx, hs, (hvs hs hx).symm⟩
  have hF : (N.subTmPart k (PartialValue.map Bo.secFfTotal x) s).dom := ⟨hx, hs, (hvs hs hx).symm⟩
  exact ⟨hx, hp, hT, hF, eP, subVal_fst _ _ _, subVal_fst _ _ _,
    PartialValue.val_eq Hht hT ⟨hx, hp, eP⟩, PartialValue.val_eq Hhf hF ⟨hx, hp, eP⟩⟩

end PartialValue

end CwF

/-! ## Germs -/

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}
  (Bo : ∀ i, (N i).BoolF)

/-- The germ of `Bool`. -/
def germBool (X : GermObj C F) : GermTy N F 1 := Germ.map F (fun i => PartialValue.map (Bo i).BTotal) X

/-- The germ of `true`. -/
def germTrue (X : GermObj C F) : GermTm N F 1 := Germ.map F (fun i => PartialValue.map (Bo i).ttTotal) X

/-- The germ of `false`. -/
def germFalse (X : GermObj C F) : GermTm N F 1 := Germ.map F (fun i => PartialValue.map (Bo i).ffTotal) X

/-- The germ of the sections of `true`. -/
def germSecTt (X : GermObj C F) : GermHom C F := Germ.map F (fun i => PartialValue.map (Bo i).secTtTotal) X

/-- The germ of the sections of `false`. -/
def germSecFf (X : GermObj C F) : GermHom C F := Germ.map F (fun i => PartialValue.map (Bo i).secFfTotal) X

/-- The germ of the eliminations. -/
def germElim {k : Nat} (X : GermObj C F) (P : GermTy N F k) (t f : GermTm N F k) : GermTm N F k :=
  Germ.map₄ F (fun i => (Bo i).elimPart) X P t f

variable {Bo}

theorem germContext_germBool (X : GermObj C F) : germContext _ (germBool Bo X) = X :=
  Quotient.inductionOn X fun _ => rfl

theorem germContext_germTrue (X : GermObj C F) : germContext _ (germTrue Bo X) = X :=
  Quotient.inductionOn X fun _ => rfl

theorem germContext_germFalse (X : GermObj C F) : germContext _ (germFalse Bo X) = X :=
  Quotient.inductionOn X fun _ => rfl

theorem germTp_germTrue (X : GermObj C F) : germTp N (germTrue Bo X) = germBool Bo X := by
  induction X using Quotient.inductionOn with
  | h x => exact F.germ_sound (F.mono F.univ_mem fun i _ =>
    PartialValue.ext Iff.rfl fun _ _ => BoolF.tpTotal_ttTotal _)

theorem germTp_germFalse (X : GermObj C F) : germTp N (germFalse Bo X) = germBool Bo X := by
  induction X using Quotient.inductionOn with
  | h x => exact F.germ_sound (F.mono F.univ_mem fun i _ =>
    PartialValue.ext Iff.rfl fun _ _ => BoolF.tpTotal_ffTotal _)

theorem germSubTy_germBool {f : GermHom C F} {X : GermObj C F} (Hu : germTgt f = X) :
    germSubTy N f (germBool Bo X) = germBool Bo (germSrc f) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction X using Quotient.inductionOn with
  | h x => exact F.germ_sound (F.mono (F.germ_exact Hu) fun _ e => BoolF.subTyPart_BTotal e)

theorem germSubTm_germTrue {f : GermHom C F} {X : GermObj C F} (Hu : germTgt f = X) :
    germSubTm N f (germTrue Bo X) = germTrue Bo (germSrc f) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction X using Quotient.inductionOn with
  | h x => exact F.germ_sound (F.mono (F.germ_exact Hu) fun _ e => BoolF.subTmPart_ttTotal e)

theorem germSubTm_germFalse {f : GermHom C F} {X : GermObj C F} (Hu : germTgt f = X) :
    germSubTm N f (germFalse Bo X) = germFalse Bo (germSrc f) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction X using Quotient.inductionOn with
  | h x => exact F.germ_sound (F.mono (F.germ_exact Hu) fun _ e => BoolF.subTmPart_ffTotal e)

theorem germPair_germSecTt (X : GermObj C F) : germPair N (germIdentity X) (germTrue Bo X) (germBool Bo X) = germSecTt Bo X := by
  induction X using Quotient.inductionOn with
  | h x => exact F.germ_sound (F.mono F.univ_mem fun i _ => BoolF.pairPart_secTt (x i))

theorem germPair_germSecFf (X : GermObj C F) : germPair N (germIdentity X) (germFalse Bo X) (germBool Bo X) = germSecFf Bo X := by
  induction X using Quotient.inductionOn with
  | h x => exact F.germ_sound (F.mono F.univ_mem fun i _ => BoolF.pairPart_secFf (x i))

section Elim

variable {k : Nat} {X : GermObj C F} {P : GermTy N F k} {t f : GermTm N F k}

theorem germContext_germElim (Hp : germContext _ P = germExt N (germBool Bo X)) (Ht : germContext _ t = X) (Hf : germContext _ f = X)
    (Hht : germTp N t = germSubTy N (germSecTt Bo X) P) (Hhf : germTp N f = germSubTy N (germSecFf Bo X) P) :
    germContext _ (germElim Bo X P t f) = germExt N (germBool Bo X) := by
  induction X using Quotient.inductionOn with
  | h x =>
  induction P using Quotient.inductionOn with
  | h p =>
  induction t using Quotient.inductionOn with
  | h t =>
  induction f using Quotient.inductionOn with
  | h f =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hp) (F.inter_mem (F.germ_exact Ht)
    (F.inter_mem (F.germ_exact Hf) (F.inter_mem (F.germ_exact Hht) (F.germ_exact Hhf)))))
    fun _ ⟨e1, e2, e3, e4, e5⟩ => BoolF.elimPart_fst e1 e2 e3 e4 e5)

theorem germTp_germElim (Hp : germContext _ P = germExt N (germBool Bo X)) (Ht : germContext _ t = X) (Hf : germContext _ f = X)
    (Hht : germTp N t = germSubTy N (germSecTt Bo X) P) (Hhf : germTp N f = germSubTy N (germSecFf Bo X) P) :
    germTp N (germElim Bo X P t f) = P := by
  induction X using Quotient.inductionOn with
  | h x =>
  induction P using Quotient.inductionOn with
  | h p =>
  induction t using Quotient.inductionOn with
  | h t =>
  induction f using Quotient.inductionOn with
  | h f =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hp) (F.inter_mem (F.germ_exact Ht)
    (F.inter_mem (F.germ_exact Hf) (F.inter_mem (F.germ_exact Hht) (F.germ_exact Hhf)))))
    fun _ ⟨e1, e2, e3, e4, e5⟩ => BoolF.tp_elimPart e1 e2 e3 e4 e5)

theorem germElim_tt (Hp : germContext _ P = germExt N (germBool Bo X)) (Ht : germContext _ t = X) (Hf : germContext _ f = X)
    (Hht : germTp N t = germSubTy N (germSecTt Bo X) P) (Hhf : germTp N f = germSubTy N (germSecFf Bo X) P) :
    germSubTm N (germSecTt Bo X) (germElim Bo X P t f) = t := by
  induction X using Quotient.inductionOn with
  | h x =>
  induction P using Quotient.inductionOn with
  | h p =>
  induction t using Quotient.inductionOn with
  | h t =>
  induction f using Quotient.inductionOn with
  | h f =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hp) (F.inter_mem (F.germ_exact Ht)
    (F.inter_mem (F.germ_exact Hf) (F.inter_mem (F.germ_exact Hht) (F.germ_exact Hhf)))))
    fun _ ⟨e1, e2, e3, e4, e5⟩ => BoolF.elimPart_tt e1 e2 e3 e4 e5)

theorem germElim_ff (Hp : germContext _ P = germExt N (germBool Bo X)) (Ht : germContext _ t = X) (Hf : germContext _ f = X)
    (Hht : germTp N t = germSubTy N (germSecTt Bo X) P) (Hhf : germTp N f = germSubTy N (germSecFf Bo X) P) :
    germSubTm N (germSecFf Bo X) (germElim Bo X P t f) = f := by
  induction X using Quotient.inductionOn with
  | h x =>
  induction P using Quotient.inductionOn with
  | h p =>
  induction t using Quotient.inductionOn with
  | h t =>
  induction f using Quotient.inductionOn with
  | h f =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hp) (F.inter_mem (F.germ_exact Ht)
    (F.inter_mem (F.germ_exact Hf) (F.inter_mem (F.germ_exact Hht) (F.germ_exact Hhf)))))
    fun _ ⟨e1, e2, e3, e4, e5⟩ => BoolF.elimPart_ff e1 e2 e3 e4 e5)

theorem germElim_unique {s : GermTm N F k} (Hs : germContext _ s = germExt N (germBool Bo X)) (Hss : germTp N s = P)
    (Hht : germTp N (germSubTm N (germSecTt Bo X) s) = germSubTy N (germSecTt Bo X) P)
    (Hhf : germTp N (germSubTm N (germSecFf Bo X) s) = germSubTy N (germSecFf Bo X) P) :
    s = germElim Bo X P (germSubTm N (germSecTt Bo X) s) (germSubTm N (germSecFf Bo X) s) := by
  induction X using Quotient.inductionOn with
  | h x =>
  induction P using Quotient.inductionOn with
  | h p =>
  induction s using Quotient.inductionOn with
  | h s =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hs) (F.inter_mem (F.germ_exact Hss)
    (F.inter_mem (F.germ_exact Hht) (F.germ_exact Hhf))))
    fun _ ⟨e1, e2, e3, e4⟩ => BoolF.elimPart_unique e1 e2 e3 e4)

end Elim

end SetFilter

/-! ## The former -/

namespace CwF

open SetFilter

variable {I : Type uI} {C : I → Cat.{u, v}} {N : ∀ i, CwF.{u, v, w} (C i)} {F : SetFilter I}

/-- **`Bool` in the filter quotient.** -/
def filterBool (Bo : ∀ i, (N i).BoolF) : (filterCwF N F).BoolF where
  B X := ⟨germBool Bo X.1, germContext_germBool X.1⟩
  subTy_B σ := Subtype.ext ((germSubTy_germBool σ.2.2).trans (congrArg (germBool Bo) σ.2.1))
  tt X := ⟨germTrue Bo X.1, germContext_germTrue X.1⟩
  tp_tt X := Subtype.ext (germTp_germTrue X.1)
  subTm_tt σ := Subtype.ext ((germSubTm_germTrue σ.2.2).trans (congrArg (germTrue Bo) σ.2.1))
  ff X := ⟨germFalse Bo X.1, germContext_germFalse X.1⟩
  tp_ff X := Subtype.ext (germTp_germFalse X.1)
  subTm_ff σ := Subtype.ext ((germSubTm_germFalse σ.2.2).trans (congrArg (germFalse Bo) σ.2.1))
  elim := fun {_ X} P t f ht hf => ⟨germElim Bo X.1 P.1 t.1 f.1, germContext_germElim P.2 t.2 f.2
    ((congrArg Subtype.val ht).trans (congrArg (fun w => germSubTy N w P.1) (germPair_germSecTt X.1)))
    ((congrArg Subtype.val hf).trans (congrArg (fun w => germSubTy N w P.1) (germPair_germSecFf X.1)))⟩
  tp_elim := fun {_ X} P t f ht hf => Subtype.ext (germTp_germElim P.2 t.2 f.2
    ((congrArg Subtype.val ht).trans (congrArg (fun w => germSubTy N w P.1) (germPair_germSecTt X.1)))
    ((congrArg Subtype.val hf).trans (congrArg (fun w => germSubTy N w P.1) (germPair_germSecFf X.1))))
  elim_tt := fun {_ X} P t f ht hf => Subtype.ext
    ((congrArg (fun w => germSubTm N w (germElim Bo X.1 P.1 t.1 f.1)) (germPair_germSecTt X.1)).trans
      (germElim_tt P.2 t.2 f.2
        ((congrArg Subtype.val ht).trans (congrArg (fun w => germSubTy N w P.1) (germPair_germSecTt X.1)))
        ((congrArg Subtype.val hf).trans
          (congrArg (fun w => germSubTy N w P.1) (germPair_germSecFf X.1)))))
  elim_ff := fun {_ X} P t f ht hf => Subtype.ext
    ((congrArg (fun w => germSubTm N w (germElim Bo X.1 P.1 t.1 f.1)) (germPair_germSecFf X.1)).trans
      (germElim_ff P.2 t.2 f.2
        ((congrArg Subtype.val ht).trans (congrArg (fun w => germSubTy N w P.1) (germPair_germSecTt X.1)))
        ((congrArg Subtype.val hf).trans
          (congrArg (fun w => germSubTy N w P.1) (germPair_germSecFf X.1)))))
  elim_unique := fun {_ X} P s hs ht hf => Subtype.ext (by
    show s.1 = germElim Bo X.1 P.1 (germSubTm N (germPair N (germIdentity X.1) (germTrue Bo X.1) (germBool Bo X.1)) s.1)
      (germSubTm N (germPair N (germIdentity X.1) (germFalse Bo X.1) (germBool Bo X.1)) s.1)
    have ht' := congrArg Subtype.val ht
    have hf' := congrArg Subtype.val hf
    change germTp N (germSubTm N (germPair N (germIdentity X.1) (germTrue Bo X.1) (germBool Bo X.1)) s.1) =
      germSubTy N (germPair N (germIdentity X.1) (germTrue Bo X.1) (germBool Bo X.1)) P.1 at ht'
    change germTp N (germSubTm N (germPair N (germIdentity X.1) (germFalse Bo X.1) (germBool Bo X.1)) s.1) =
      germSubTy N (germPair N (germIdentity X.1) (germFalse Bo X.1) (germBool Bo X.1)) P.1 at hf'
    rw [germPair_germSecTt] at ht' ⊢
    rw [germPair_germSecFf] at hf' ⊢
    exact germElim_unique s.2 (congrArg Subtype.val hs) ht' hf')

end CwF

end Cwf
