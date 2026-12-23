/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.NaturalModel

/-!
# Weakening and sections in the filter quotient

The weakening `wk σ A : ext Δ A[σ] → ext X A` and the section `sec a : X → ext X A` of a natural
model are defined by its pairing. In the filter quotient they are the germs of the weakenings and
sections of the factors (`germPair_wk`, `germPair_sec`). The naturality of `Π`, `Σ` and quotients
uses the first, the typing of `Σ` the second.
-/

namespace Cwf

universe uI u v w

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C}

/-! ## Weakening at one index -/

variable (N) in
/-- The weakening of a morphism along a type, along the equation of the target and the
context. -/
def wkVal {ℓ : Nat} : (f : C.Arrow) → (A : N.TypeInContext ℓ) → f.2.1 = A.1 → C.Arrow
  | ⟨d, x, σ⟩, ⟨_, A⟩, rfl => ⟨N.ext d (N.subTy σ A), N.ext x A, N.wk σ A⟩

variable (N) in
/-- The weakening, defined where the target is the context of the type. -/
def wkTotal {ℓ : Nat} (f : C.Arrow) (A : N.TypeInContext ℓ) : PartialValue C.Arrow := ⟨f.2.1 = A.1, N.wkVal f A⟩

variable (N) in
/-- The weakening of partial values. -/
def wkPart {ℓ : Nat} (u : PartialValue C.Arrow) (a : PartialValue (N.TypeInContext ℓ)) : PartialValue C.Arrow := PartialValue.bind₂ u a (N.wkTotal)

theorem wkVal_src {ℓ : Nat} :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (e : f.2.1 = A.1),
      (N.wkVal f A e).1 = N.extTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)
  | ⟨_, _, _⟩, ⟨_, _⟩, rfl => rfl

theorem wkVal_tgt {ℓ : Nat} :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (e : f.2.1 = A.1), (N.wkVal f A e).2.1 = N.extTotal A
  | ⟨_, _, _⟩, ⟨_, _⟩, rfl => rfl

theorem tpTotal_qTotal_sub {ℓ : Nat} :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (e : f.2.1 = A.1)
      (e' : (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)).2.1 = f.1)
      (e2 : (compVal (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)) f e').2.1 = A.1),
      N.tpTotal (N.qTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)) =
        subVal (N.Ty ℓ) (fun σ A => N.subTy σ A)
          (compVal (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)) f e') A e2
  | ⟨d, _, σ⟩, ⟨_, A⟩, rfl, e', e2 => by
    cases e'
    cases e2
    show (⟨N.ext d (N.subTy σ A), N.tp (N.q (N.subTy σ A))⟩ : N.TypeInContext ℓ) =
      ⟨N.ext d (N.subTy σ A), N.subTy (C.comp (N.p (N.subTy σ A)) σ) A⟩
    rw [N.tp_q_sub]

theorem pairVal_wk {ℓ : Nat} :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (e : f.2.1 = A.1)
      (e' : (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)).2.1 = f.1)
      (e1 : (N.qTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)).1 =
        (compVal (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)) f e').1)
      (e2 : (compVal (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)) f e').2.1 = A.1)
      (h : N.tpTotal (N.qTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)) =
        subVal (N.Ty ℓ) (fun σ A => N.subTy σ A)
          (compVal (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)) f e') A e2),
      N.pairVal (compVal (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)) f e')
        (N.qTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)) A e1 e2 h = N.wkVal f A e
  | ⟨_, _, _⟩, ⟨_, _⟩, rfl, e', e1, e2, _ => by
    cases e'
    cases e1
    cases e2
    rfl

/-- **The pairing that defines weakening is the componentwise weakening.** -/
theorem pair_wkPart {ℓ : Nat} {u : PartialValue C.Arrow} {a : PartialValue (N.TypeInContext ℓ)}
    (Hu : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a) :
    N.pairPart (compPart (PartialValue.map N.pTotal (N.subTyPart ℓ u a)) u) (PartialValue.map N.qTotal (N.subTyPart ℓ u a)) a =
      N.wkPart u a := by
  obtain ⟨hd, hv⟩ := PartialValue.map_eq_iff.1 Hu
  refine PartialValue.ext ⟨fun h => ⟨h.fst.snd.fst, h.snd.snd.fst, hv _ _⟩, fun h => ?_⟩ fun h h' => ?_
  · obtain ⟨hu, ha, e⟩ := h
    have e' : (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (u.val hu) (a.val ha) e)).2.1 =
        (u.val hu).1 := subVal_fst (sub := fun σ A => N.subTy σ A) (u.val hu) (a.val ha) e
    have e2 : (compVal (N.pTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (u.val hu) (a.val ha) e))
        (u.val hu) e').2.1 = (a.val ha).1 := (compVal_tgt _ _ _).trans (hv hu ha)
    have e1 := (compVal_src _ _ e').symm
    exact ⟨⟨⟨hu, ha, e⟩, hu, e'⟩, ⟨hu, ha, e⟩, ha, e1, e2, tpTotal_qTotal_sub _ _ _ _ e2⟩
  · exact pairVal_wk _ _ _ _ _ _ _

/-! ## Sections at one index -/

variable (N) in
/-- The section of a term of a type, along the equations of the contexts and the typing. -/
def secVal {ℓ : Nat} : (t : N.TermInContext ℓ) → (A : N.TypeInContext ℓ) → t.1 = A.1 →
    N.tpTotal t = ⟨A.1, A.2⟩ → C.Arrow
  | ⟨Γ, t⟩, ⟨_, A⟩, rfl, h => ⟨Γ, N.ext Γ A, N.sec t (sigma_eq_snd h)⟩

variable (N) in
/-- The section, defined where the equations hold. -/
def secTotal {ℓ : Nat} (t : N.TermInContext ℓ) (A : N.TypeInContext ℓ) : PartialValue C.Arrow :=
  ⟨∃ _ : t.1 = A.1, N.tpTotal t = ⟨A.1, A.2⟩, fun h => N.secVal t A h.fst h.snd⟩

variable (N) in
/-- The section of partial values. -/
def secPart {ℓ : Nat} (t : PartialValue (N.TermInContext ℓ)) (a : PartialValue (N.TypeInContext ℓ)) : PartialValue C.Arrow := PartialValue.bind₂ t a (N.secTotal)

theorem secVal_tgt {ℓ : Nat} :
    ∀ (t : N.TermInContext ℓ) (A : N.TypeInContext ℓ) (e : t.1 = A.1) (h : N.tpTotal t = ⟨A.1, A.2⟩),
      (N.secVal t A e h).2.1 = N.extTotal A
  | ⟨_, _⟩, ⟨_, _⟩, rfl, _ => rfl

theorem tpTotal_sec {ℓ : Nat} :
    ∀ (t : N.TermInContext ℓ) (A : N.TypeInContext ℓ) (e2 : (idTotal t.1).2.1 = A.1),
      N.tpTotal t = A → N.tpTotal t = subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (idTotal t.1) A e2
  | ⟨_, t⟩, ⟨Γ, A⟩, e2, h => by
    change _ = Γ at e2
    subst e2
    show (⟨_, N.tp t⟩ : N.TypeInContext ℓ) = ⟨_, N.subTy (C.id _) A⟩
    rw [N.subTy_id]
    exact h

theorem pairVal_sec {ℓ : Nat} :
    ∀ (t : N.TermInContext ℓ) (A : N.TypeInContext ℓ) (e1 : t.1 = (idTotal t.1).1) (e2 : (idTotal t.1).2.1 = A.1)
      (h : N.tpTotal t = subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (idTotal t.1) A e2)
      (e : t.1 = A.1) (h' : N.tpTotal t = ⟨A.1, A.2⟩),
      N.pairVal (idTotal t.1) t A e1 e2 h = N.secVal t A e h'
  | ⟨_, _⟩, ⟨_, _⟩, e1, e2, _, rfl, _ => by
    cases e1
    cases e2
    rfl

/-- **The pairing that defines a section is the componentwise section.** -/
theorem pair_secPart {ℓ : Nat} {x : PartialValue C.Obj} {t : PartialValue (N.TermInContext ℓ)} {a : PartialValue (N.TypeInContext ℓ)}
    (Ht : PartialValue.map Sigma.fst t = x) (H : PartialValue.map N.tpTotal t = a) :
    N.pairPart (PartialValue.map idTotal x) t a = N.secPart t a := by
  subst Ht
  have hd := PartialValue.dom_iff H
  refine PartialValue.ext ⟨fun h => ⟨h.snd.fst, h.snd.snd.fst,
    congrArg Sigma.fst (PartialValue.val_eq H h.snd.fst h.snd.snd.fst), PartialValue.val_eq H h.snd.fst h.snd.snd.fst⟩,
    fun h => ?_⟩ fun h h' => ?_
  · obtain ⟨ht, ha, e, h2⟩ := h
    exact ⟨ht, ht, ha, rfl, e, tpTotal_sec _ _ _ h2⟩
  · exact pairVal_sec _ _ _ _ _ _ _

end CwF

/-! ## Germs -/

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} (N : ∀ i, CwF.{u, v, w} (C i))

/-- The germ of weakenings. -/
def germWk {ℓ : Nat} (f : GermHom C F) (A : GermTy N F ℓ) : GermHom C F :=
  Germ.map₂ F (fun i => (N i).wkPart) f A

/-- The germ of sections. -/
def germSec {ℓ : Nat} (t : GermTm N F ℓ) (A : GermTy N F ℓ) : GermHom C F :=
  Germ.map₂ F (fun i => (N i).secPart) t A

variable {N}

theorem germPair_wk {ℓ : Nat} {f : GermHom C F} {A : GermTy N F ℓ} (Hu : germTgt f = germContext _ A) :
    germPair N (germComp (germP N (germSubTy N f A)) f) (germQ N (germSubTy N f A)) A = germWk N f A := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction A using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono (F.germ_exact Hu) fun _ e => pair_wkPart e)

theorem germPair_sec {ℓ : Nat} {X : GermObj C F} {t : GermTm N F ℓ} {A : GermTy N F ℓ}
    (Ht : germContext _ t = X) (H : germTp N t = A) : germPair N (germIdentity X) t A = germSec N t A := by
  subst Ht H
  induction t using Quotient.inductionOn with
  | h t => exact F.germ_sound (F.mono F.univ_mem fun _ _ => pair_secPart rfl rfl)

end SetFilter

end Cwf
