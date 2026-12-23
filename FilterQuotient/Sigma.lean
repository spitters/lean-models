/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.Weakening

/-!
# `Σ`-types of the filter quotient

`filterSig S` is the `Σ`-former of `filterCwF N F`, from the `Σ`-formers `S i` of the factors. `Σ`,
pairing and the projections are computed at each index (`SigVal`, `prVal`, `fstVal`, `sndVal`), where
the contexts agree and the typing equations hold. The typing of the second component uses the
sections of `FilterQuotient.Weakening`.
-/

namespace Cwf

universe uI u v w

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C} (S : N.SigF)

/-! ## At one index -/

/-- `Σ` along the equation of the context of the second component. -/
def SigVal {ℓ ℓ' : Nat} : (A : N.TypeInContext ℓ) → (B : N.TypeInContext ℓ') → B.1 = N.extTotal A →
    N.TypeInContext (max 1 (max ℓ ℓ'))
  | ⟨Γ, A⟩, ⟨_, B⟩, rfl => ⟨Γ, S.Sig A B⟩

/-- `Σ` of partial values. -/
def SigPart {ℓ ℓ' : Nat} (a : PartialValue (N.TypeInContext ℓ)) (b : PartialValue (N.TypeInContext ℓ')) : PartialValue (N.TypeInContext (max 1 (max ℓ ℓ'))) :=
  PartialValue.bind₂ a b fun A B => ⟨B.1 = N.extTotal A, SigVal S A B⟩

/-- The pairing along the equations of the contexts and the typings. -/
def prVal {ℓ ℓ' : Nat} : (A : N.TypeInContext ℓ) → (B : N.TypeInContext ℓ') → (a : N.TermInContext ℓ) → (b : N.TermInContext ℓ') →
    B.1 = N.extTotal A → (ea : a.1 = A.1) → (ha : N.tpTotal a = ⟨A.1, A.2⟩) → b.1 = A.1 →
    (e' : (N.secVal a A ea ha).2.1 = B.1) →
    N.tpTotal b = subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.secVal a A ea ha) B e' →
    N.TermInContext (max 1 (max ℓ ℓ'))
  | ⟨Γ, A⟩, ⟨_, B⟩, ⟨_, a⟩, ⟨_, b⟩, rfl, rfl, ha, rfl, rfl, hb =>
    ⟨Γ, S.pr A B a (sigma_eq_snd ha) b (sigma_eq_snd hb)⟩

/-- The domain of the pairing. -/
def prDom {ℓ ℓ' : Nat} (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (a : N.TermInContext ℓ) (b : N.TermInContext ℓ') : Prop :=
  ∃ (_ : B.1 = N.extTotal A) (ea : a.1 = A.1) (ha : N.tpTotal a = ⟨A.1, A.2⟩) (_ : b.1 = A.1)
    (e' : (N.secVal a A ea ha).2.1 = B.1),
    N.tpTotal b = subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.secVal a A ea ha) B e'

/-- The pairing of partial values. -/
def prPart {ℓ ℓ' : Nat} (A : PartialValue (N.TypeInContext ℓ)) (B : PartialValue (N.TypeInContext ℓ')) (a : PartialValue (N.TermInContext ℓ))
    (b : PartialValue (N.TermInContext ℓ')) : PartialValue (N.TermInContext (max 1 (max ℓ ℓ'))) :=
  PartialValue.bind₄ A B a b fun A B a b => ⟨prDom A B a b, fun h =>
    prVal S A B a b h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd.fst h.snd.snd.snd.snd.fst
      h.snd.snd.snd.snd.snd⟩

/-- The first projection along the equations of the contexts and the typing. -/
def fstVal {ℓ ℓ' : Nat} : (A : N.TypeInContext ℓ) → (B : N.TypeInContext ℓ') → (s : N.TermInContext (max 1 (max ℓ ℓ'))) →
    (eB : B.1 = N.extTotal A) → s.1 = A.1 → N.tpTotal s = SigVal S A B eB → N.TermInContext ℓ
  | ⟨Γ, A⟩, ⟨_, B⟩, ⟨_, s⟩, rfl, rfl, hs => ⟨Γ, S.fst A B s (sigma_eq_snd hs)⟩

/-- The second projection along the equations of the contexts and the typing. -/
def sndVal {ℓ ℓ' : Nat} : (A : N.TypeInContext ℓ) → (B : N.TypeInContext ℓ') → (s : N.TermInContext (max 1 (max ℓ ℓ'))) →
    (eB : B.1 = N.extTotal A) → s.1 = A.1 → N.tpTotal s = SigVal S A B eB → N.TermInContext ℓ'
  | ⟨Γ, A⟩, ⟨_, B⟩, ⟨_, s⟩, rfl, rfl, hs => ⟨Γ, S.snd A B s (sigma_eq_snd hs)⟩

/-- The domain of the projections. -/
def projDom {ℓ ℓ' : Nat} (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (s : N.TermInContext (max 1 (max ℓ ℓ'))) : Prop :=
  ∃ (eB : B.1 = N.extTotal A) (_ : s.1 = A.1), N.tpTotal s = SigVal S A B eB

/-- The first projection of partial values. -/
def fstPart {ℓ ℓ' : Nat} (A : PartialValue (N.TypeInContext ℓ)) (B : PartialValue (N.TypeInContext ℓ')) (s : PartialValue (N.TermInContext (max 1 (max ℓ ℓ')))) :
    PartialValue (N.TermInContext ℓ) :=
  PartialValue.bind₃ A B s fun A B s => ⟨projDom S A B s, fun h => fstVal S A B s h.fst h.snd.fst h.snd.snd⟩

/-- The second projection of partial values. -/
def sndPart {ℓ ℓ' : Nat} (A : PartialValue (N.TypeInContext ℓ)) (B : PartialValue (N.TypeInContext ℓ')) (s : PartialValue (N.TermInContext (max 1 (max ℓ ℓ')))) :
    PartialValue (N.TermInContext ℓ') :=
  PartialValue.bind₃ A B s fun A B s => ⟨projDom S A B s, fun h => sndVal S A B s h.fst h.snd.fst h.snd.snd⟩

variable {S}

/-! ## Laws of the values -/

section Values

variable {ℓ ℓ' : Nat}

theorem SigVal_fst : ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (e : B.1 = N.extTotal A), (SigVal S A B e).1 = A.1
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem fstVal_fst :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (s : N.TermInContext (max 1 (max ℓ ℓ'))) (eB : B.1 = N.extTotal A)
      (es : s.1 = A.1) (hs : N.tpTotal s = SigVal S A B eB), (fstVal S A B s eB es hs).1 = A.1
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, rfl, rfl, _ => rfl

theorem sndVal_fst :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (s : N.TermInContext (max 1 (max ℓ ℓ'))) (eB : B.1 = N.extTotal A)
      (es : s.1 = A.1) (hs : N.tpTotal s = SigVal S A B eB), (sndVal S A B s eB es hs).1 = A.1
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, rfl, rfl, _ => rfl

theorem prVal_fst :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (a : N.TermInContext ℓ) (b : N.TermInContext ℓ') (eB : B.1 = N.extTotal A)
      (ea : a.1 = A.1) (ha : N.tpTotal a = ⟨A.1, A.2⟩) (eb : b.1 = A.1)
      (e' : (N.secVal a A ea ha).2.1 = B.1)
      (hb : N.tpTotal b = subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.secVal a A ea ha) B e'),
      (prVal S A B a b eB ea ha eb e' hb).1 = A.1
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, rfl, rfl, _, rfl, e', _ => by
    cases e'
    rfl

theorem tpTotal_prVal :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (a : N.TermInContext ℓ) (b : N.TermInContext ℓ') (eB : B.1 = N.extTotal A)
      (ea : a.1 = A.1) (ha : N.tpTotal a = ⟨A.1, A.2⟩) (eb : b.1 = A.1)
      (e' : (N.secVal a A ea ha).2.1 = B.1)
      (hb : N.tpTotal b = subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.secVal a A ea ha) B e'),
      N.tpTotal (prVal S A B a b eB ea ha eb e' hb) = SigVal S A B eB
  | ⟨Γ, A⟩, ⟨_, B⟩, ⟨_, a⟩, ⟨_, b⟩, rfl, rfl, ha, rfl, rfl, hb => by
    show (⟨Γ, N.tp (S.pr A B a (sigma_eq_snd ha) b (sigma_eq_snd hb))⟩ :
      N.TypeInContext (max 1 (max ℓ ℓ'))) = ⟨Γ, S.Sig A B⟩
    rw [S.tp_pr]

theorem tpTotal_fstVal :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (s : N.TermInContext (max 1 (max ℓ ℓ'))) (eB : B.1 = N.extTotal A)
      (es : s.1 = A.1) (hs : N.tpTotal s = SigVal S A B eB), N.tpTotal (fstVal S A B s eB es hs) = ⟨A.1, A.2⟩
  | ⟨Γ, A⟩, ⟨_, B⟩, ⟨_, s⟩, rfl, rfl, hs => by
    show (⟨Γ, N.tp (S.fst A B s (sigma_eq_snd hs))⟩ : N.TypeInContext ℓ) = ⟨Γ, A⟩
    rw [S.tp_fst]

theorem tpTotal_sndVal :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (s : N.TermInContext (max 1 (max ℓ ℓ'))) (eB : B.1 = N.extTotal A)
      (es : s.1 = A.1) (hs : N.tpTotal s = SigVal S A B eB) (e1 : (fstVal S A B s eB es hs).1 = A.1)
      (h1 : N.tpTotal (fstVal S A B s eB es hs) = ⟨A.1, A.2⟩)
      (e2 : (N.secVal (fstVal S A B s eB es hs) A e1 h1).2.1 = B.1),
      N.tpTotal (sndVal S A B s eB es hs) =
        subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.secVal (fstVal S A B s eB es hs) A e1 h1) B e2
  | ⟨Γ, A⟩, ⟨_, B⟩, ⟨_, s⟩, rfl, rfl, hs, e1, h1, e2 => by
    cases e1
    cases e2
    show (⟨Γ, N.tp (S.snd A B s (sigma_eq_snd hs))⟩ : N.TypeInContext ℓ') =
      ⟨Γ, N.subTy (N.sec (S.fst A B s (sigma_eq_snd hs)) (sigma_eq_snd h1)) B⟩
    rw [S.tp_snd]

theorem fstVal_prVal :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (a : N.TermInContext ℓ) (b : N.TermInContext ℓ') (eB : B.1 = N.extTotal A)
      (ea : a.1 = A.1) (ha : N.tpTotal a = ⟨A.1, A.2⟩) (eb : b.1 = A.1)
      (e' : (N.secVal a A ea ha).2.1 = B.1)
      (hb : N.tpTotal b = subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.secVal a A ea ha) B e')
      (es : (prVal S A B a b eB ea ha eb e' hb).1 = A.1)
      (hs : N.tpTotal (prVal S A B a b eB ea ha eb e' hb) = SigVal S A B eB),
      fstVal S A B (prVal S A B a b eB ea ha eb e' hb) eB es hs = a
  | ⟨Γ, A⟩, ⟨_, B⟩, ⟨_, a⟩, ⟨_, b⟩, rfl, rfl, ha, rfl, rfl, hb, es, hs => by
    cases es
    show (⟨Γ, S.fst A B (S.pr A B a (sigma_eq_snd ha) b (sigma_eq_snd hb)) (sigma_eq_snd hs)⟩ :
      N.TermInContext ℓ) = ⟨Γ, a⟩
    rw [S.fst_pr]

theorem sndVal_prVal :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (a : N.TermInContext ℓ) (b : N.TermInContext ℓ') (eB : B.1 = N.extTotal A)
      (ea : a.1 = A.1) (ha : N.tpTotal a = ⟨A.1, A.2⟩) (eb : b.1 = A.1)
      (e' : (N.secVal a A ea ha).2.1 = B.1)
      (hb : N.tpTotal b = subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.secVal a A ea ha) B e')
      (es : (prVal S A B a b eB ea ha eb e' hb).1 = A.1)
      (hs : N.tpTotal (prVal S A B a b eB ea ha eb e' hb) = SigVal S A B eB),
      sndVal S A B (prVal S A B a b eB ea ha eb e' hb) eB es hs = b
  | ⟨Γ, A⟩, ⟨_, B⟩, ⟨_, a⟩, ⟨_, b⟩, rfl, rfl, ha, rfl, rfl, hb, es, hs => by
    cases es
    show (⟨Γ, S.snd A B (S.pr A B a (sigma_eq_snd ha) b (sigma_eq_snd hb)) (sigma_eq_snd hs)⟩ :
      N.TermInContext ℓ') = ⟨Γ, b⟩
    rw [S.snd_pr]

theorem prVal_fstVal_sndVal :
    ∀ (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (s : N.TermInContext (max 1 (max ℓ ℓ'))) (eB : B.1 = N.extTotal A)
      (es : s.1 = A.1) (hs : N.tpTotal s = SigVal S A B eB) (ea : (fstVal S A B s eB es hs).1 = A.1)
      (ha : N.tpTotal (fstVal S A B s eB es hs) = ⟨A.1, A.2⟩) (eb : (sndVal S A B s eB es hs).1 = A.1)
      (e' : (N.secVal (fstVal S A B s eB es hs) A ea ha).2.1 = B.1)
      (hb : N.tpTotal (sndVal S A B s eB es hs) =
        subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.secVal (fstVal S A B s eB es hs) A ea ha) B e'),
      prVal S A B (fstVal S A B s eB es hs) (sndVal S A B s eB es hs) eB ea ha eb e' hb = s
  | ⟨Γ, A⟩, ⟨_, B⟩, ⟨_, s⟩, rfl, rfl, hs, ea, ha, eb, e', hb => by
    cases ea
    cases eb
    cases e'
    show (⟨Γ, S.pr A B (S.fst A B s (sigma_eq_snd hs)) (sigma_eq_snd ha)
      (S.snd A B s (sigma_eq_snd hs)) (sigma_eq_snd hb)⟩ : N.TermInContext (max 1 (max ℓ ℓ'))) = ⟨Γ, s⟩
    rw [S.pr_fst_snd]

theorem subVal_SigVal :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (e : B.1 = N.extTotal A)
      (e' : f.2.1 = (SigVal S A B e).1) (eA : f.2.1 = A.1) (eB : (N.wkVal f A eA).2.1 = B.1)
      (e3 : (subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.wkVal f A eA) B eB).1 =
        N.extTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)),
      subVal (N.Ty (max 1 (max ℓ ℓ'))) (fun σ A => N.subTy σ A) f (SigVal S A B e) e' =
        SigVal S (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
          (subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.wkVal f A eA) B eB) e3
  | ⟨d, _, σ⟩, ⟨_, A⟩, ⟨_, B⟩, rfl, e', rfl, eB, e3 => by
    cases e'
    cases eB
    cases e3
    show (⟨d, N.subTy σ (S.Sig A B)⟩ : N.TypeInContext (max 1 (max ℓ ℓ'))) =
      ⟨d, S.Sig (N.subTy σ A) (N.subTy (N.wk σ A) B)⟩
    rw [S.subTy_Sig]

theorem subVal_fstVal :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (s : N.TermInContext (max 1 (max ℓ ℓ')))
      (eB : B.1 = N.extTotal A) (es : s.1 = A.1) (hs : N.tpTotal s = SigVal S A B eB)
      (e : f.2.1 = (fstVal S A B s eB es hs).1) (eA : f.2.1 = A.1)
      (eB' : (N.wkVal f A eA).2.1 = B.1) (es' : f.2.1 = s.1)
      (eB'' : (subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.wkVal f A eA) B eB').1 =
        N.extTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA))
      (es'' : (subVal (N.Tm (max 1 (max ℓ ℓ'))) (fun σ t => N.subTm σ t) f s es').1 =
        (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA).1)
      (hs'' : N.tpTotal (subVal (N.Tm (max 1 (max ℓ ℓ'))) (fun σ t => N.subTm σ t) f s es') =
        SigVal S (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
          (subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.wkVal f A eA) B eB') eB''),
      subVal (N.Tm ℓ) (fun σ t => N.subTm σ t) f (fstVal S A B s eB es hs) e =
        fstVal S (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
          (subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.wkVal f A eA) B eB')
          (subVal (N.Tm (max 1 (max ℓ ℓ'))) (fun σ t => N.subTm σ t) f s es') eB'' es'' hs''
  | ⟨d, _, σ⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨_, s⟩, rfl, rfl, hs, e, rfl, eB', es', eB'', es'', hs'' => by
    cases e
    cases eB'
    cases es'
    cases eB''
    cases es''
    show (⟨d, N.subTm σ (S.fst A B s (sigma_eq_snd hs))⟩ : N.TermInContext ℓ) =
      ⟨d, S.fst (N.subTy σ A) (N.subTy (N.wk σ A) B) (N.subTm σ s) (sigma_eq_snd hs'')⟩
    rw [S.subTm_fst]

theorem subVal_sndVal :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (s : N.TermInContext (max 1 (max ℓ ℓ')))
      (eB : B.1 = N.extTotal A) (es : s.1 = A.1) (hs : N.tpTotal s = SigVal S A B eB)
      (e : f.2.1 = (sndVal S A B s eB es hs).1) (eA : f.2.1 = A.1)
      (eB' : (N.wkVal f A eA).2.1 = B.1) (es' : f.2.1 = s.1)
      (eB'' : (subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.wkVal f A eA) B eB').1 =
        N.extTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA))
      (es'' : (subVal (N.Tm (max 1 (max ℓ ℓ'))) (fun σ t => N.subTm σ t) f s es').1 =
        (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA).1)
      (hs'' : N.tpTotal (subVal (N.Tm (max 1 (max ℓ ℓ'))) (fun σ t => N.subTm σ t) f s es') =
        SigVal S (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
          (subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.wkVal f A eA) B eB') eB''),
      subVal (N.Tm ℓ') (fun σ t => N.subTm σ t) f (sndVal S A B s eB es hs) e =
        sndVal S (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
          (subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.wkVal f A eA) B eB')
          (subVal (N.Tm (max 1 (max ℓ ℓ'))) (fun σ t => N.subTm σ t) f s es') eB'' es'' hs''
  | ⟨d, _, σ⟩, ⟨_, A⟩, ⟨_, B⟩, ⟨_, s⟩, rfl, rfl, hs, e, rfl, eB', es', eB'', es'', hs'' => by
    cases e
    cases eB'
    cases es'
    cases eB''
    cases es''
    show (⟨d, N.subTm σ (S.snd A B s (sigma_eq_snd hs))⟩ : N.TermInContext ℓ') =
      ⟨d, S.snd (N.subTy σ A) (N.subTy (N.wk σ A) B) (N.subTm σ s) (sigma_eq_snd hs'')⟩
    rw [S.subTm_snd]

theorem tpTotal_subVal_SigVal :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (B : N.TypeInContext ℓ') (s : N.TermInContext (max 1 (max ℓ ℓ')))
      (eB : B.1 = N.extTotal A) (_ : N.tpTotal s = SigVal S A B eB) (eA : f.2.1 = A.1)
      (eB' : (N.wkVal f A eA).2.1 = B.1) (es : f.2.1 = s.1)
      (eB'' : (subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.wkVal f A eA) B eB').1 =
        N.extTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)),
      N.tpTotal (subVal (N.Tm (max 1 (max ℓ ℓ'))) (fun σ t => N.subTm σ t) f s es) =
        SigVal S (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
          (subVal (N.Ty ℓ') (fun σ A => N.subTy σ A) (N.wkVal f A eA) B eB') eB'' := by
  rintro ⟨d, x, σ⟩ ⟨Γ, A⟩ ⟨Γb, B⟩ ⟨Γs, s⟩ eB hs eA eB' es eB''
  cases eB
  cases eA
  cases es
  cases eB'
  cases eB''
  show (⟨d, N.tp (N.subTm σ s)⟩ : N.TypeInContext (max 1 (max ℓ ℓ'))) =
    ⟨d, S.Sig (N.subTy σ A) (N.subTy (N.wk σ A) B)⟩
  rw [N.tp_subTm, sigma_eq_snd hs, S.subTy_Sig]

end Values

/-! ## Laws of the partial values -/

section PartialValue

variable {ℓ ℓ' : Nat} {a : PartialValue (N.TypeInContext ℓ)} {b : PartialValue (N.TypeInContext ℓ')}

theorem SigPart_fst (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a) :
    PartialValue.map Sigma.fst (SigPart S a b) = PartialValue.map Sigma.fst a := by
  obtain ⟨hd, hv⟩ := PartialValue.map_eq_iff.1 HB
  exact PartialValue.ext ⟨fun h => h.fst, fun ha => ⟨ha, hd.2 ha, hv _ _⟩⟩ fun _ _ => SigVal_fst _ _ _

theorem SigPart_dom (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a) : (SigPart S a b).dom ↔ a.dom :=
  PartialValue.dom_iff (SigPart_fst HB)

theorem subTyPart_Sig {u : PartialValue C.Arrow} (Hu : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a)
    (Hb : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a) :
    N.subTyPart (max 1 (max ℓ ℓ')) u (SigPart S a b) =
      SigPart S (N.subTyPart ℓ u a) (N.subTyPart ℓ' (N.wkPart u a) b) := by
  obtain ⟨hdu, hvu⟩ := PartialValue.map_eq_iff.1 Hu
  obtain ⟨hdb, hvb⟩ := PartialValue.map_eq_iff.1 Hb
  refine PartialValue.ext ⟨fun h => ?_, fun h => ?_⟩ fun h h' => subVal_SigVal _ _ _ _ _ _ _ _
  · obtain ⟨hu, ⟨ha, hb, _⟩, _⟩ := h
    have eA : (u.val hu).2.1 = (a.val ha).1 := hvu hu ha
    have eB : (N.wkVal (u.val hu) (a.val ha) eA).2.1 = (b.val hb).1 :=
      (wkVal_tgt _ _ _).trans (hvb hb ha).symm
    have e3 := (subVal_fst (sub := fun σ A => N.subTy σ A) _ _ eB).trans (wkVal_src _ _ eA)
    exact ⟨⟨hu, ha, eA⟩, ⟨⟨hu, ha, eA⟩, hb, eB⟩, e3⟩
  · obtain ⟨⟨hu, ha, _⟩, ⟨_, hb, _⟩, _⟩ := h
    exact ⟨hu, ⟨ha, hb, hvb hb ha⟩, (hvu hu ha).trans (SigVal_fst _ _ _).symm⟩

section Pr

variable {t : PartialValue (N.TermInContext ℓ)} {s : PartialValue (N.TermInContext ℓ')}

theorem prPart_dom (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a) (Ha : PartialValue.map N.tpTotal t = a)
    (Hs : PartialValue.map Sigma.fst s = PartialValue.map Sigma.fst a)
    (Hst : PartialValue.map N.tpTotal s = N.subTyPart ℓ' (N.secPart t a) b) : (prPart S a b t s).dom ↔ a.dom := by
  obtain ⟨hdB, hvB⟩ := PartialValue.map_eq_iff.1 HB
  obtain ⟨hds, hvs⟩ := PartialValue.map_eq_iff.1 Hs
  have hdt := PartialValue.dom_iff Ha
  refine ⟨fun h => h.fst, fun ha => ?_⟩
  have hb := hdB.2 ha
  have ht := hdt.2 ha
  have hs := hds.2 ha
  have eB : (b.val hb).1 = N.extTotal (a.val ha) := hvB hb ha
  have ha' : N.tpTotal (t.val ht) = a.val ha := PartialValue.val_eq Ha ht ha
  have ea : (t.val ht).1 = (a.val ha).1 := congrArg Sigma.fst ha'
  have e' := (secVal_tgt _ _ ea ha').trans eB.symm
  exact ⟨ha, hb, ht, hs, eB, ea, ha', hvs hs ha, e',
    PartialValue.val_eq Hst hs ⟨⟨ht, ha, ea, ha'⟩, hb, e'⟩⟩

theorem prPart_fst (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a) (Ha : PartialValue.map N.tpTotal t = a)
    (Hs : PartialValue.map Sigma.fst s = PartialValue.map Sigma.fst a)
    (Hst : PartialValue.map N.tpTotal s = N.subTyPart ℓ' (N.secPart t a) b) :
    PartialValue.map Sigma.fst (prPart S a b t s) = PartialValue.map Sigma.fst a :=
  PartialValue.ext (prPart_dom HB Ha Hs Hst) fun _ _ => prVal_fst _ _ _ _ _ _ _ _ _ _

theorem tp_prPart (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a) (Ha : PartialValue.map N.tpTotal t = a)
    (Hs : PartialValue.map Sigma.fst s = PartialValue.map Sigma.fst a)
    (Hst : PartialValue.map N.tpTotal s = N.subTyPart ℓ' (N.secPart t a) b) :
    PartialValue.map N.tpTotal (prPart S a b t s) = SigPart S a b :=
  PartialValue.ext ((prPart_dom HB Ha Hs Hst).trans (SigPart_dom HB).symm) fun _ _ => tpTotal_prVal _ _ _ _ _ _ _ _ _ _

end Pr

section Proj

variable {s : PartialValue (N.TermInContext (max 1 (max ℓ ℓ')))}

theorem projPart_dom (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Hs : PartialValue.map Sigma.fst s = PartialValue.map Sigma.fst a) (Hss : PartialValue.map N.tpTotal s = SigPart S a b) :
    (∃ (ha : a.dom) (hb : b.dom) (hs : s.dom), projDom S (a.val ha) (b.val hb) (s.val hs)) ↔
      a.dom := by
  obtain ⟨hdB, hvB⟩ := PartialValue.map_eq_iff.1 HB
  obtain ⟨hds, hvs⟩ := PartialValue.map_eq_iff.1 Hs
  refine ⟨fun h => h.fst, fun ha => ?_⟩
  have hb := hdB.2 ha
  have hs := hds.2 ha
  exact ⟨ha, hb, hs, hvB hb ha, hvs hs ha, PartialValue.val_eq Hss hs ⟨ha, hb, hvB hb ha⟩⟩

theorem fstPart_fst (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Hs : PartialValue.map Sigma.fst s = PartialValue.map Sigma.fst a) (Hss : PartialValue.map N.tpTotal s = SigPart S a b) :
    PartialValue.map Sigma.fst (fstPart S a b s) = PartialValue.map Sigma.fst a :=
  PartialValue.ext (projPart_dom HB Hs Hss) fun _ _ => fstVal_fst _ _ _ _ _ _

theorem sndPart_fst (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Hs : PartialValue.map Sigma.fst s = PartialValue.map Sigma.fst a) (Hss : PartialValue.map N.tpTotal s = SigPart S a b) :
    PartialValue.map Sigma.fst (sndPart S a b s) = PartialValue.map Sigma.fst a :=
  PartialValue.ext (projPart_dom HB Hs Hss) fun _ _ => sndVal_fst _ _ _ _ _ _

theorem tp_fstPart (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Hs : PartialValue.map Sigma.fst s = PartialValue.map Sigma.fst a) (Hss : PartialValue.map N.tpTotal s = SigPart S a b) :
    PartialValue.map N.tpTotal (fstPart S a b s) = a :=
  PartialValue.ext (projPart_dom HB Hs Hss) fun _ _ => tpTotal_fstVal _ _ _ _ _ _

theorem tp_sndPart : PartialValue.map N.tpTotal (sndPart S a b s) = N.subTyPart ℓ' (N.secPart (fstPart S a b s) a) b := by
  refine PartialValue.ext ⟨fun h => ?_, fun h => ?_⟩ fun _ _ => tpTotal_sndVal _ _ _ _ _ _ _ _ _
  · obtain ⟨ha, hb, hs, eB, es, hss⟩ := h
    exact ⟨⟨⟨ha, hb, hs, eB, es, hss⟩, ha, fstVal_fst _ _ _ _ _ _, tpTotal_fstVal _ _ _ _ _ _⟩, hb,
      (secVal_tgt _ _ _ _).trans eB.symm⟩
  · exact h.fst.fst

theorem fst_prPart {t : PartialValue (N.TermInContext ℓ)} {s' : PartialValue (N.TermInContext ℓ')} (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Ha : PartialValue.map N.tpTotal t = a) (Hs : PartialValue.map Sigma.fst s' = PartialValue.map Sigma.fst a)
    (Hst : PartialValue.map N.tpTotal s' = N.subTyPart ℓ' (N.secPart t a) b) :
    fstPart S a b (prPart S a b t s') = t := by
  have hdt := PartialValue.dom_iff Ha
  refine PartialValue.ext ⟨fun h => hdt.2 h.fst, fun ht => ?_⟩ fun _ _ => fstVal_prVal _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨ha, hb, ht', hs, eB, ea, ha', eb, e', hb'⟩ := (prPart_dom (S := S) HB Ha Hs Hst).2 (hdt.1 ht)
  exact ⟨ha, hb, ⟨ha, hb, ht', hs, eB, ea, ha', eb, e', hb'⟩, eB, prVal_fst _ _ _ _ _ _ _ _ _ _,
    tpTotal_prVal _ _ _ _ _ _ _ _ _ _⟩

theorem snd_prPart {t : PartialValue (N.TermInContext ℓ)} {s' : PartialValue (N.TermInContext ℓ')} (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Ha : PartialValue.map N.tpTotal t = a) (Hs : PartialValue.map Sigma.fst s' = PartialValue.map Sigma.fst a)
    (Hst : PartialValue.map N.tpTotal s' = N.subTyPart ℓ' (N.secPart t a) b) :
    sndPart S a b (prPart S a b t s') = s' := by
  obtain ⟨hds, _⟩ := PartialValue.map_eq_iff.1 Hs
  refine PartialValue.ext ⟨fun h => h.snd.snd.fst.snd.snd.snd.fst, fun hs => ?_⟩
    fun _ _ => sndVal_prVal _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨ha, hb, ht', hs', eB, ea, ha', eb, e', hb'⟩ :=
    (prPart_dom (S := S) HB Ha Hs Hst).2 (hds.1 hs)
  exact ⟨ha, hb, ⟨ha, hb, ht', hs', eB, ea, ha', eb, e', hb'⟩, eB, prVal_fst _ _ _ _ _ _ _ _ _ _,
    tpTotal_prVal _ _ _ _ _ _ _ _ _ _⟩

theorem pr_fst_sndPart (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Hs : PartialValue.map Sigma.fst s = PartialValue.map Sigma.fst a) (Hss : PartialValue.map N.tpTotal s = SigPart S a b) :
    prPart S a b (fstPart S a b s) (sndPart S a b s) = s := by
  obtain ⟨hds, _⟩ := PartialValue.map_eq_iff.1 Hs
  refine PartialValue.ext ⟨fun h => h.snd.snd.fst.snd.snd.fst, fun hs => ?_⟩
    fun _ _ => prVal_fstVal_sndVal _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨ha, hb, hs', eB, es, hss⟩ := (projPart_dom (S := S) HB Hs Hss).2 (hds.1 hs)
  exact ⟨ha, hb, ⟨ha, hb, hs', eB, es, hss⟩, ⟨ha, hb, hs', eB, es, hss⟩, eB,
    fstVal_fst _ _ _ _ _ _, tpTotal_fstVal _ _ _ _ _ _, sndVal_fst _ _ _ _ _ _,
    (secVal_tgt _ _ _ _).trans eB.symm, tpTotal_sndVal _ _ _ _ _ _ _ _ _⟩

theorem subTmPart_fst {u : PartialValue C.Arrow} (Hu : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a)
    (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Hs : PartialValue.map Sigma.fst s = PartialValue.map Sigma.fst a) (Hss : PartialValue.map N.tpTotal s = SigPart S a b) :
    N.subTmPart ℓ u (fstPart S a b s) =
      fstPart S (N.subTyPart ℓ u a) (N.subTyPart ℓ' (N.wkPart u a) b) (N.subTmPart _ u s) := by
  obtain ⟨hdu, hvu⟩ := PartialValue.map_eq_iff.1 Hu
  obtain ⟨hdB, hvB⟩ := PartialValue.map_eq_iff.1 HB
  obtain ⟨hds, hvs⟩ := PartialValue.map_eq_iff.1 Hs
  have hdss := PartialValue.dom_iff Hss
  refine PartialValue.ext ⟨fun h => ?_, fun h => ?_⟩ fun _ _ => subVal_fstVal _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · obtain ⟨hu, ⟨ha, hb, hs, _⟩, _⟩ := h
    have eA : (u.val hu).2.1 = (a.val ha).1 := hvu hu ha
    have eB : (N.wkVal (u.val hu) (a.val ha) eA).2.1 = (b.val hb).1 :=
      (wkVal_tgt _ _ _).trans (hvB hb ha).symm
    have es : (u.val hu).2.1 = (s.val hs).1 := eA.trans (hvs hs ha).symm
    have eB'' := (subVal_fst (sub := fun σ A => N.subTy σ A) _ _ eB).trans (wkVal_src _ _ eA)
    have es'' := (subVal_fst (sub := fun σ t => N.subTm σ t) _ _ es).trans
      (subVal_fst (sub := fun σ A => N.subTy σ A) _ _ eA).symm
    exact ⟨⟨hu, ha, eA⟩, ⟨⟨hu, ha, eA⟩, hb, eB⟩, ⟨hu, hs, es⟩, eB'', es'',
      tpTotal_subVal_SigVal _ _ _ _ _ (PartialValue.val_eq Hss hs ⟨ha, hb, hvB hb ha⟩) _ _ _ _⟩
  · obtain ⟨⟨hu, ha, _⟩, ⟨_, hb, _⟩, ⟨_, hs, _⟩, _⟩ := h
    exact ⟨hu, ⟨ha, hb, hs, hvB hb ha, hvs hs ha, PartialValue.val_eq Hss hs ⟨ha, hb, hvB hb ha⟩⟩,
      (hvu hu ha).trans (fstVal_fst _ _ _ _ _ _).symm⟩

theorem subTmPart_snd {u : PartialValue C.Arrow} (Hu : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a)
    (HB : PartialValue.map Sigma.fst b = PartialValue.map N.extTotal a)
    (Hs : PartialValue.map Sigma.fst s = PartialValue.map Sigma.fst a) (Hss : PartialValue.map N.tpTotal s = SigPart S a b) :
    N.subTmPart ℓ' u (sndPart S a b s) =
      sndPart S (N.subTyPart ℓ u a) (N.subTyPart ℓ' (N.wkPart u a) b) (N.subTmPart _ u s) := by
  obtain ⟨hdu, hvu⟩ := PartialValue.map_eq_iff.1 Hu
  obtain ⟨hdB, hvB⟩ := PartialValue.map_eq_iff.1 HB
  obtain ⟨hds, hvs⟩ := PartialValue.map_eq_iff.1 Hs
  have hdss := PartialValue.dom_iff Hss
  refine PartialValue.ext ⟨fun h => ?_, fun h => ?_⟩ fun _ _ => subVal_sndVal _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · obtain ⟨hu, ⟨ha, hb, hs, _⟩, _⟩ := h
    have eA : (u.val hu).2.1 = (a.val ha).1 := hvu hu ha
    have eB : (N.wkVal (u.val hu) (a.val ha) eA).2.1 = (b.val hb).1 :=
      (wkVal_tgt _ _ _).trans (hvB hb ha).symm
    have es : (u.val hu).2.1 = (s.val hs).1 := eA.trans (hvs hs ha).symm
    have eB'' := (subVal_fst (sub := fun σ A => N.subTy σ A) _ _ eB).trans (wkVal_src _ _ eA)
    have es'' := (subVal_fst (sub := fun σ t => N.subTm σ t) _ _ es).trans
      (subVal_fst (sub := fun σ A => N.subTy σ A) _ _ eA).symm
    exact ⟨⟨hu, ha, eA⟩, ⟨⟨hu, ha, eA⟩, hb, eB⟩, ⟨hu, hs, es⟩, eB'', es'',
      tpTotal_subVal_SigVal _ _ _ _ _ (PartialValue.val_eq Hss hs ⟨ha, hb, hvB hb ha⟩) _ _ _ _⟩
  · obtain ⟨⟨hu, ha, _⟩, ⟨_, hb, _⟩, ⟨_, hs, _⟩, _⟩ := h
    exact ⟨hu, ⟨ha, hb, hs, hvB hb ha, hvs hs ha, PartialValue.val_eq Hss hs ⟨ha, hb, hvB hb ha⟩⟩,
      (hvu hu ha).trans (sndVal_fst _ _ _ _ _ _).symm⟩

end Proj

end PartialValue

end CwF

/-! ## Germs -/

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}
  (S : ∀ i, (N i).SigF)

/-- The germ of `Σ`-types. -/
def germSig {ℓ ℓ' : Nat} (A : GermTy N F ℓ) (B : GermTy N F ℓ') : GermTy N F (max 1 (max ℓ ℓ')) :=
  Germ.map₂ F (fun i => SigPart (S i)) A B

/-- The germ of pairs. -/
def germPr {ℓ ℓ' : Nat} (A : GermTy N F ℓ) (B : GermTy N F ℓ') (a : GermTm N F ℓ) (b : GermTm N F ℓ') :
    GermTm N F (max 1 (max ℓ ℓ')) :=
  Germ.map₄ F (fun i => prPart (S i)) A B a b

/-- The germ of first projections. -/
def germSigFst {ℓ ℓ' : Nat} (A : GermTy N F ℓ) (B : GermTy N F ℓ') (s : GermTm N F (max 1 (max ℓ ℓ'))) :
    GermTm N F ℓ :=
  Germ.map₃ F (fun i => fstPart (S i)) A B s

/-- The germ of second projections. -/
def germSigSnd {ℓ ℓ' : Nat} (A : GermTy N F ℓ) (B : GermTy N F ℓ') (s : GermTm N F (max 1 (max ℓ ℓ'))) :
    GermTm N F ℓ' :=
  Germ.map₃ F (fun i => sndPart (S i)) A B s

variable {S}

section
variable {ℓ ℓ' : Nat} {A : GermTy N F ℓ} {B : GermTy N F ℓ'}

theorem germContext_germSig (HB : germContext _ B = germExt N A) : germContext _ (germSig S A B) = germContext _ A := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h b => exact F.germ_sound (F.mono (F.germ_exact HB) fun _ e => SigPart_fst e)

theorem germSubTy_germSig {f : GermHom C F} (Hu : germTgt f = germContext _ A) (HB : germContext _ B = germExt N A) :
    germSubTy N f (germSig S A B) = germSig S (germSubTy N f A) (germSubTy N (germWk N f A) B) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h b =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hu) (F.germ_exact HB))
    fun _ ⟨e1, e2⟩ => subTyPart_Sig e1 e2)

section Pr

variable {a : GermTm N F ℓ} {b : GermTm N F ℓ'}

theorem germContext_germPr (HB : germContext _ B = germExt N A) (Ha : germTp N a = A) (Hs : germContext _ b = germContext _ A)
    (Hst : germTp N b = germSubTy N (germSec N a A) B) : germContext _ (germPr S A B a b) = germContext _ A := by
  subst Ha
  induction a using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h B =>
  induction b using Quotient.inductionOn with
  | h b =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact HB)
    (F.inter_mem (F.germ_exact Hs) (F.germ_exact Hst))) fun _ ⟨e1, e2, e3⟩ => prPart_fst e1 rfl e2 e3)

theorem germTp_germPr (HB : germContext _ B = germExt N A) (Ha : germTp N a = A) (Hs : germContext _ b = germContext _ A)
    (Hst : germTp N b = germSubTy N (germSec N a A) B) : germTp N (germPr S A B a b) = germSig S A B := by
  subst Ha
  induction a using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h B =>
  induction b using Quotient.inductionOn with
  | h b =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact HB)
    (F.inter_mem (F.germ_exact Hs) (F.germ_exact Hst))) fun _ ⟨e1, e2, e3⟩ => tp_prPart e1 rfl e2 e3)

theorem germSigFst_germPr (HB : germContext _ B = germExt N A) (Ha : germTp N a = A) (Hs : germContext _ b = germContext _ A)
    (Hst : germTp N b = germSubTy N (germSec N a A) B) : germSigFst S A B (germPr S A B a b) = a := by
  subst Ha
  induction a using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h B =>
  induction b using Quotient.inductionOn with
  | h b =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact HB)
    (F.inter_mem (F.germ_exact Hs) (F.germ_exact Hst))) fun _ ⟨e1, e2, e3⟩ => fst_prPart e1 rfl e2 e3)

theorem germSigSnd_germPr (HB : germContext _ B = germExt N A) (Ha : germTp N a = A) (Hs : germContext _ b = germContext _ A)
    (Hst : germTp N b = germSubTy N (germSec N a A) B) : germSigSnd S A B (germPr S A B a b) = b := by
  subst Ha
  induction a using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h B =>
  induction b using Quotient.inductionOn with
  | h b =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact HB)
    (F.inter_mem (F.germ_exact Hs) (F.germ_exact Hst))) fun _ ⟨e1, e2, e3⟩ => snd_prPart e1 rfl e2 e3)

end Pr

section Proj

variable {s : GermTm N F (max 1 (max ℓ ℓ'))}

theorem germContext_germSigFst (HB : germContext _ B = germExt N A) (Hs : germContext _ s = germContext _ A)
    (Hss : germTp N s = germSig S A B) : germContext _ (germSigFst S A B s) = germContext _ A := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h B =>
  induction s using Quotient.inductionOn with
  | h s =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact HB)
    (F.inter_mem (F.germ_exact Hs) (F.germ_exact Hss))) fun _ ⟨e1, e2, e3⟩ => fstPart_fst e1 e2 e3)

theorem germContext_germSigSnd (HB : germContext _ B = germExt N A) (Hs : germContext _ s = germContext _ A)
    (Hss : germTp N s = germSig S A B) : germContext _ (germSigSnd S A B s) = germContext _ A := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h B =>
  induction s using Quotient.inductionOn with
  | h s =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact HB)
    (F.inter_mem (F.germ_exact Hs) (F.germ_exact Hss))) fun _ ⟨e1, e2, e3⟩ => sndPart_fst e1 e2 e3)

theorem germTp_germSigFst (HB : germContext _ B = germExt N A) (Hs : germContext _ s = germContext _ A)
    (Hss : germTp N s = germSig S A B) : germTp N (germSigFst S A B s) = A := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h B =>
  induction s using Quotient.inductionOn with
  | h s =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact HB)
    (F.inter_mem (F.germ_exact Hs) (F.germ_exact Hss))) fun _ ⟨e1, e2, e3⟩ => tp_fstPart e1 e2 e3)

theorem germTp_germSigSnd : germTp N (germSigSnd S A B s) = germSubTy N (germSec N (germSigFst S A B s) A) B := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h B =>
  induction s using Quotient.inductionOn with
  | h s => exact F.germ_sound (F.mono F.univ_mem fun _ _ => tp_sndPart)

theorem germPr_germSigFst_germSigSnd (HB : germContext _ B = germExt N A) (Hs : germContext _ s = germContext _ A)
    (Hss : germTp N s = germSig S A B) : germPr S A B (germSigFst S A B s) (germSigSnd S A B s) = s := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h B =>
  induction s using Quotient.inductionOn with
  | h s =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact HB)
    (F.inter_mem (F.germ_exact Hs) (F.germ_exact Hss))) fun _ ⟨e1, e2, e3⟩ => pr_fst_sndPart e1 e2 e3)

theorem germSubTm_germSigFst {f : GermHom C F} (Hu : germTgt f = germContext _ A) (HB : germContext _ B = germExt N A)
    (Hs : germContext _ s = germContext _ A) (Hss : germTp N s = germSig S A B) :
    germSubTm N f (germSigFst S A B s) =
      germSigFst S (germSubTy N f A) (germSubTy N (germWk N f A) B) (germSubTm N f s) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h B =>
  induction s using Quotient.inductionOn with
  | h s =>
  exact F.germ_sound (F.mono (F.inter_mem (F.inter_mem (F.germ_exact Hu) (F.germ_exact HB))
    (F.inter_mem (F.germ_exact Hs) (F.germ_exact Hss)))
    fun _ ⟨⟨e1, e2⟩, e3, e4⟩ => subTmPart_fst e1 e2 e3 e4)

theorem germSubTm_germSigSnd {f : GermHom C F} (Hu : germTgt f = germContext _ A) (HB : germContext _ B = germExt N A)
    (Hs : germContext _ s = germContext _ A) (Hss : germTp N s = germSig S A B) :
    germSubTm N f (germSigSnd S A B s) =
      germSigSnd S (germSubTy N f A) (germSubTy N (germWk N f A) B) (germSubTm N f s) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction B using Quotient.inductionOn with
  | h B =>
  induction s using Quotient.inductionOn with
  | h s =>
  exact F.germ_sound (F.mono (F.inter_mem (F.inter_mem (F.germ_exact Hu) (F.germ_exact HB))
    (F.inter_mem (F.germ_exact Hs) (F.germ_exact Hss)))
    fun _ ⟨⟨e1, e2⟩, e3, e4⟩ => subTmPart_snd e1 e2 e3 e4)

end Proj

end

end SetFilter

/-! ## The former -/

namespace CwF

open SetFilter

variable {I : Type uI} {C : I → Cat.{u, v}} {N : ∀ i, CwF.{u, v, w} (C i)} {F : SetFilter I}

/-- **`Σ`-types of the filter quotient.** -/
def filterSig (S : ∀ i, (N i).SigF) : (filterCwF N F).SigF where
  Sig A B := ⟨germSig S A.1 B.1, (germContext_germSig B.2).trans A.2⟩
  subTy_Sig σ A B := Subtype.ext ((germSubTy_germSig (σ.2.2.trans A.2.symm) B.2).trans
    (congrArg (fun w => germSig S (germSubTy N σ.1 A.1) (germSubTy N w B.1))
      (germPair_wk (σ.2.2.trans A.2.symm)).symm))
  pr A B a ha b hb := ⟨germPr S A.1 B.1 a.1 b.1, (germContext_germPr B.2 (congrArg Subtype.val ha)
    (b.2.trans A.2.symm) ((congrArg Subtype.val hb).trans
      (congrArg (fun w => germSubTy N w B.1) (germPair_sec a.2 (congrArg Subtype.val ha))))).trans A.2⟩
  tp_pr A B a ha b hb := Subtype.ext (germTp_germPr B.2 (congrArg Subtype.val ha)
    (b.2.trans A.2.symm) ((congrArg Subtype.val hb).trans
      (congrArg (fun w => germSubTy N w B.1) (germPair_sec a.2 (congrArg Subtype.val ha)))))
  fst A B s hs := ⟨germSigFst S A.1 B.1 s.1,
    (germContext_germSigFst B.2 (s.2.trans A.2.symm) (congrArg Subtype.val hs)).trans A.2⟩
  tp_fst A B s hs := Subtype.ext (germTp_germSigFst B.2 (s.2.trans A.2.symm) (congrArg Subtype.val hs))
  snd A B s hs := ⟨germSigSnd S A.1 B.1 s.1,
    (germContext_germSigSnd B.2 (s.2.trans A.2.symm) (congrArg Subtype.val hs)).trans A.2⟩
  tp_snd A B s hs := Subtype.ext (germTp_germSigSnd.trans (congrArg (fun w => germSubTy N w B.1)
    (germPair_sec ((germContext_germSigFst B.2 (s.2.trans A.2.symm) (congrArg Subtype.val hs)).trans A.2)
      (germTp_germSigFst B.2 (s.2.trans A.2.symm) (congrArg Subtype.val hs))).symm))
  fst_pr A B a ha b hb _ := Subtype.ext (germSigFst_germPr B.2 (congrArg Subtype.val ha)
    (b.2.trans A.2.symm) ((congrArg Subtype.val hb).trans
      (congrArg (fun w => germSubTy N w B.1) (germPair_sec a.2 (congrArg Subtype.val ha)))))
  snd_pr A B a ha b hb _ := Subtype.ext (germSigSnd_germPr B.2 (congrArg Subtype.val ha)
    (b.2.trans A.2.symm) ((congrArg Subtype.val hb).trans
      (congrArg (fun w => germSubTy N w B.1) (germPair_sec a.2 (congrArg Subtype.val ha)))))
  pr_fst_snd A B s hs := Subtype.ext (germPr_germSigFst_germSigSnd B.2 (s.2.trans A.2.symm)
    (congrArg Subtype.val hs))
  subTm_fst σ A B s hs _ := Subtype.ext ((germSubTm_germSigFst (σ.2.2.trans A.2.symm) B.2
    (s.2.trans A.2.symm) (congrArg Subtype.val hs)).trans
    (congrArg (fun w => germSigFst S (germSubTy N σ.1 A.1) (germSubTy N w B.1) (germSubTm N σ.1 s.1))
      (germPair_wk (σ.2.2.trans A.2.symm)).symm))
  subTm_snd σ A B s hs _ := Subtype.ext ((germSubTm_germSigSnd (σ.2.2.trans A.2.symm) B.2
    (s.2.trans A.2.symm) (congrArg Subtype.val hs)).trans
    (congrArg (fun w => germSigSnd S (germSubTy N σ.1 A.1) (germSubTy N w B.1) (germSubTm N σ.1 s.1))
      (germPair_wk (σ.2.2.trans A.2.symm)).symm))

end CwF

end Cwf
