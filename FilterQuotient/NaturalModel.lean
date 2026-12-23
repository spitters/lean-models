/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.Presheaf

/-!
# The natural model of the filter quotient

For natural models `N i` over the categories `C i` and a filter `F`, `filterCwF N F` is a natural
model over `filterCat C F`:

* a type of level `ℓ` over `X` is a germ of a family of partial types with their contexts
  (`CwF.TypeInContext`) whose germ of contexts is `X`, and likewise for terms;
* substitution and typing are computed at each index;
* the extension of `X` by `A` is the germ of the extensions at each index, on the domain of `A`;
* the pairing of `σ : Δ ⟶ X` and a term of type `A[σ]` is the pairing of the factor at the indices
  where the source, the target and the type agree (`pairTotal`). The typing equation between germs
  says that these indices form a set of the filter.

Each law is a law at one index (`tp_qPart`, `p_pairPart`, `q_pairPart`, `hom_extPart`), carried to
germs. The filter quotient is that of Johnstone, *Sketches of an Elephant*; natural models are due to
Awodey (MSCS 2018).
-/

namespace Cwf

universe uI u v w

theorem sigma_eq_snd {α : Type u} {β : α → Type v} {a : α} {b c : β a}
    (h : (⟨a, b⟩ : Sigma β) = ⟨a, c⟩) : b = c :=
  eq_of_heq (Sigma.mk.inj h).2

namespace CwF

open Cat

variable {C : Cat.{u, v}} (N : CwF.{u, v, w} C)

/-! ## The sorts and operations at one index -/

/-- Types of level `ℓ` with their contexts. -/
abbrev TypeInContext (ℓ : Nat) : Type (max u w) := Σ Γ : C.Obj, N.Ty ℓ Γ

/-- Terms of level `ℓ` with their contexts. -/
abbrev TermInContext (ℓ : Nat) : Type (max u w) := Σ Γ : C.Obj, N.Tm ℓ Γ

/-- Substitution of partial types. -/
def subTyPart (ℓ : Nat) (u : PartialValue C.Arrow) (a : PartialValue (N.TypeInContext ℓ)) : PartialValue (N.TypeInContext ℓ) :=
  subPart (N.Ty ℓ) (fun σ A => N.subTy σ A) u a

/-- Substitution of partial terms. -/
def subTmPart (ℓ : Nat) (u : PartialValue C.Arrow) (a : PartialValue (N.TermInContext ℓ)) : PartialValue (N.TermInContext ℓ) :=
  subPart (N.Tm ℓ) (fun σ t => N.subTm σ t) u a

/-- The type of a term, with its context. -/
def tpTotal {ℓ : Nat} (t : N.TermInContext ℓ) : N.TypeInContext ℓ := ⟨t.1, N.tp t.2⟩

/-- The extension by a type. -/
def extTotal {ℓ : Nat} (A : N.TypeInContext ℓ) : C.Obj := N.ext A.1 A.2

/-- The display map. -/
def pTotal {ℓ : Nat} (A : N.TypeInContext ℓ) : C.Arrow := ⟨N.ext A.1 A.2, A.1, N.p A.2⟩

/-- The generic term. -/
def qTotal {ℓ : Nat} (A : N.TypeInContext ℓ) : N.TermInContext ℓ := ⟨N.ext A.1 A.2, N.q A.2⟩

/-- The morphism into the terminal object. -/
def bangTotal (a : C.Obj) : C.Arrow := ⟨a, N.one, N.bang a⟩

/-- The pairing along equations of the source, the target and the typing. -/
def pairVal {ℓ : Nat} : (f : C.Arrow) → (t : N.TermInContext ℓ) → (A : N.TypeInContext ℓ) → t.1 = f.1 →
    (e2 : f.2.1 = A.1) → N.tpTotal t = subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e2 → C.Arrow
  | ⟨d, x, σ⟩, ⟨_, t⟩, ⟨_, A⟩, rfl, rfl, h => ⟨d, N.ext x A, N.pair σ t (sigma_eq_snd h)⟩

/-- The domain of the pairing at one index. -/
def pairDom {ℓ : Nat} (f : C.Arrow) (t : N.TermInContext ℓ) (A : N.TypeInContext ℓ) : Prop :=
  ∃ (_ : t.1 = f.1) (e2 : f.2.1 = A.1), N.tpTotal t = subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e2

/-- The pairing, defined where the equations hold. -/
def pairTotal {ℓ : Nat} (f : C.Arrow) (t : N.TermInContext ℓ) (A : N.TypeInContext ℓ) : PartialValue C.Arrow :=
  ⟨N.pairDom f t A, fun h => N.pairVal f t A h.fst h.snd.fst h.snd.snd⟩

/-- The pairing of partial values. -/
def pairPart {ℓ : Nat} (u : PartialValue C.Arrow) (t : PartialValue (N.TermInContext ℓ)) (A : PartialValue (N.TypeInContext ℓ)) : PartialValue C.Arrow :=
  PartialValue.bind₃ u t A N.pairTotal

variable {N}

/-! ## Laws of the values -/

theorem tpTotal_subVal {ℓ : Nat} :
    ∀ (f : C.Arrow) (t : N.TermInContext ℓ) (e : f.2.1 = t.1),
      N.tpTotal (subVal (N.Tm ℓ) (fun σ t => N.subTm σ t) f t e) =
        subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f (N.tpTotal t) e
  | ⟨d, _, σ⟩, ⟨_, t⟩, rfl => by
    show (⟨d, N.tp (N.subTm σ t)⟩ : N.TypeInContext ℓ) = ⟨d, N.subTy σ (N.tp t)⟩
    rw [N.tp_subTm]

theorem tpTotal_qTotal {ℓ : Nat} :
    ∀ (A : N.TypeInContext ℓ) (e : (N.pTotal A).2.1 = A.1),
      N.tpTotal (N.qTotal A) = subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (N.pTotal A) A e
  | ⟨Γ, A⟩, e => by
    cases e
    show (⟨N.ext Γ A, N.tp (N.q A)⟩ : N.TypeInContext ℓ) = ⟨N.ext Γ A, N.subTy (N.p A) A⟩
    rw [N.tp_q]

theorem pairVal_src {ℓ : Nat} :
    ∀ (f : C.Arrow) (t : N.TermInContext ℓ) (A : N.TypeInContext ℓ) (e1 : t.1 = f.1) (e2 : f.2.1 = A.1)
      (h : N.tpTotal t = subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e2),
      (N.pairVal f t A e1 e2 h).1 = f.1
  | ⟨_, _, _⟩, ⟨_, _⟩, ⟨_, _⟩, rfl, rfl, _ => rfl

theorem pairVal_tgt {ℓ : Nat} :
    ∀ (f : C.Arrow) (t : N.TermInContext ℓ) (A : N.TypeInContext ℓ) (e1 : t.1 = f.1) (e2 : f.2.1 = A.1)
      (h : N.tpTotal t = subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e2),
      (N.pairVal f t A e1 e2 h).2.1 = N.extTotal A
  | ⟨_, _, _⟩, ⟨_, _⟩, ⟨_, _⟩, rfl, rfl, _ => rfl

theorem compVal_pairVal_pTotal {ℓ : Nat} :
    ∀ (f : C.Arrow) (t : N.TermInContext ℓ) (A : N.TypeInContext ℓ) (e1 : t.1 = f.1) (e2 : f.2.1 = A.1)
      (h : N.tpTotal t = subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e2)
      (e : (N.pairVal f t A e1 e2 h).2.1 = (N.pTotal A).1),
      compVal (N.pairVal f t A e1 e2 h) (N.pTotal A) e = f
  | ⟨d, x, σ⟩, ⟨_, t⟩, ⟨_, A⟩, rfl, rfl, h, e => by
    cases e
    show (⟨d, x, C.comp (N.pair σ t (sigma_eq_snd h)) (N.p A)⟩ : C.Arrow) = ⟨d, x, σ⟩
    rw [N.p_pair]

theorem subVal_pairVal_qTotal {ℓ : Nat} :
    ∀ (f : C.Arrow) (t : N.TermInContext ℓ) (A : N.TypeInContext ℓ) (e1 : t.1 = f.1) (e2 : f.2.1 = A.1)
      (h : N.tpTotal t = subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e2)
      (e : (N.pairVal f t A e1 e2 h).2.1 = (N.qTotal A).1),
      subVal (N.Tm ℓ) (fun σ t => N.subTm σ t) (N.pairVal f t A e1 e2 h) (N.qTotal A) e = t
  | ⟨d, x, σ⟩, ⟨_, t⟩, ⟨_, A⟩, rfl, rfl, h, e => by
    cases e
    show (⟨d, N.subTm (N.pair σ t (sigma_eq_snd h)) (N.q A)⟩ : N.TermInContext ℓ) = ⟨d, t⟩
    rw [N.q_pair]

theorem arrow_ext {ℓ : Nat} :
    ∀ (s s' : C.Arrow) (A : N.TypeInContext ℓ) (_ : s.2.1 = N.extTotal A) (_ : s'.2.1 = N.extTotal A)
      (_ : s.1 = s'.1) (c1 : s.2.1 = (N.pTotal A).1) (c1' : s'.2.1 = (N.pTotal A).1)
      (c2 : s.2.1 = (N.qTotal A).1) (c2' : s'.2.1 = (N.qTotal A).1),
      compVal s (N.pTotal A) c1 = compVal s' (N.pTotal A) c1' →
      subVal (N.Tm ℓ) (fun σ t => N.subTm σ t) s (N.qTotal A) c2 =
        subVal (N.Tm ℓ) (fun σ t => N.subTm σ t) s' (N.qTotal A) c2' → s = s'
  | ⟨d, y, τ⟩, ⟨d', y', τ'⟩, ⟨Γ, A⟩, e, e', hs, c1, c1', c2, c2', h1, h2 => by
    change d = d' at hs
    change y = N.ext Γ A at e
    change y' = N.ext Γ A at e'
    subst hs e e'
    cases c1
    cases c1'
    cases c2
    cases c2'
    change (⟨d, Γ, C.comp τ (N.p A)⟩ : C.Arrow) = ⟨d, Γ, C.comp τ' (N.p A)⟩ at h1
    change (⟨d, N.subTm τ (N.q A)⟩ : N.TermInContext ℓ) = ⟨d, N.subTm τ' (N.q A)⟩ at h2
    have h1' := sigma_eq_snd (β := fun b => C.Hom d b)
      (sigma_eq_snd (β := fun a => Σ b, C.Hom a b) h1)
    rw [N.hom_ext τ τ' h1' (sigma_eq_snd (β := fun a => N.Tm ℓ a) h2)]

theorem bangTotal_unique : ∀ (s : C.Arrow), s.2.1 = N.one → s = N.bangTotal s.1
  | ⟨a, b, f⟩, e => by
    change b = N.one at e
    subst e
    show (⟨a, N.one, f⟩ : C.Arrow) = ⟨a, N.one, N.bang a⟩
    rw [N.bang_unique f]

/-! ## Laws of the partial values -/

theorem tp_subTmPart {ℓ : Nat} {u : PartialValue C.Arrow} {t : PartialValue (N.TermInContext ℓ)} :
    PartialValue.map N.tpTotal (N.subTmPart ℓ u t) = N.subTyPart ℓ u (PartialValue.map N.tpTotal t) :=
  PartialValue.ext Iff.rfl fun h _ => tpTotal_subVal _ _ h.snd.snd

theorem tp_qPart {ℓ : Nat} (a : PartialValue (N.TypeInContext ℓ)) :
    PartialValue.map N.tpTotal (PartialValue.map N.qTotal a) = N.subTyPart ℓ (PartialValue.map N.pTotal a) a :=
  PartialValue.ext ⟨fun h => ⟨h, h, rfl⟩, fun h => h.fst⟩ fun _ h => tpTotal_qTotal _ h.snd.snd

theorem bangPart_tgt {x : PartialValue C.Obj} (hx : x.dom) :
    PartialValue.map Arrow.tgt (PartialValue.map N.bangTotal x) = PartialValue.pure N.one :=
  PartialValue.ext ⟨fun _ => trivial, fun _ => hx⟩ fun _ _ => rfl

theorem bangPart_unique {u : PartialValue C.Arrow} (h : PartialValue.map Arrow.tgt u = PartialValue.pure N.one) :
    u = PartialValue.map N.bangTotal (PartialValue.map Arrow.src u) :=
  PartialValue.ext Iff.rfl fun hu _ => bangTotal_unique _ (PartialValue.val_eq h hu trivial)

section Pair

variable {ℓ : Nat} {u : PartialValue C.Arrow} {t : PartialValue (N.TermInContext ℓ)} {a : PartialValue (N.TypeInContext ℓ)}

theorem pairPart_dom (H1 : PartialValue.map Arrow.src u = PartialValue.map Sigma.fst t)
    (H2 : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a)
    (H3 : PartialValue.map N.tpTotal t = N.subTyPart ℓ u a) : (N.pairPart u t a).dom ↔ u.dom := by
  obtain ⟨hd1, hv1⟩ := PartialValue.map_eq_iff.1 H1
  obtain ⟨hd2, hv2⟩ := PartialValue.map_eq_iff.1 H2
  have hd3 := PartialValue.dom_iff H3
  refine ⟨fun h => h.fst, fun hu => ⟨hu, hd1.1 hu, hd2.1 hu, (hv1 _ _).symm, hv2 _ _, ?_⟩⟩
  exact PartialValue.val_eq H3 (hd1.1 hu) (hd3.1 (hd1.1 hu))

theorem pairPart_src (H1 : PartialValue.map Arrow.src u = PartialValue.map Sigma.fst t)
    (H2 : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a)
    (H3 : PartialValue.map N.tpTotal t = N.subTyPart ℓ u a) :
    PartialValue.map Arrow.src (N.pairPart u t a) = PartialValue.map Arrow.src u :=
  PartialValue.ext (pairPart_dom H1 H2 H3) fun _ _ => pairVal_src _ _ _ _ _ _

theorem pairPart_tgt (H1 : PartialValue.map Arrow.src u = PartialValue.map Sigma.fst t)
    (H2 : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a)
    (H3 : PartialValue.map N.tpTotal t = N.subTyPart ℓ u a) :
    PartialValue.map Arrow.tgt (N.pairPart u t a) = PartialValue.map N.extTotal a := by
  have hd2 := PartialValue.dom_iff H2
  exact PartialValue.ext ⟨fun h => h.snd.snd.fst, fun ha => (pairPart_dom H1 H2 H3).2 (hd2.2 ha)⟩
    fun _ _ => pairVal_tgt _ _ _ _ _ _

theorem p_pairPart (H1 : PartialValue.map Arrow.src u = PartialValue.map Sigma.fst t)
    (H2 : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a)
    (H3 : PartialValue.map N.tpTotal t = N.subTyPart ℓ u a) :
    compPart (N.pairPart u t a) (PartialValue.map N.pTotal a) = u := by
  have hd2 := PartialValue.dom_iff H2
  exact PartialValue.ext ⟨fun h => (pairPart_dom H1 H2 H3).1 h.fst,
      fun hu => ⟨(pairPart_dom H1 H2 H3).2 hu, hd2.1 hu, pairVal_tgt _ _ _ _ _ _⟩⟩
    fun h _ => compVal_pairVal_pTotal _ _ _ _ _ _ h.snd.snd

theorem q_pairPart (H1 : PartialValue.map Arrow.src u = PartialValue.map Sigma.fst t)
    (H2 : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a)
    (H3 : PartialValue.map N.tpTotal t = N.subTyPart ℓ u a) :
    N.subTmPart ℓ (N.pairPart u t a) (PartialValue.map N.qTotal a) = t := by
  have hd1 := PartialValue.dom_iff H1
  have hd2 := PartialValue.dom_iff H2
  exact PartialValue.ext ⟨fun h => hd1.1 ((pairPart_dom H1 H2 H3).1 h.fst),
      fun ht => ⟨(pairPart_dom H1 H2 H3).2 (hd1.2 ht), hd2.1 (hd1.2 ht), pairVal_tgt _ _ _ _ _ _⟩⟩
    fun h _ => subVal_pairVal_qTotal _ _ _ _ _ _ h.snd.snd

end Pair

theorem hom_extPart {ℓ : Nat} {u u' : PartialValue C.Arrow} {a : PartialValue (N.TypeInContext ℓ)}
    (e : PartialValue.map Arrow.tgt u = PartialValue.map N.extTotal a) (e' : PartialValue.map Arrow.tgt u' = PartialValue.map N.extTotal a)
    (hs : PartialValue.map Arrow.src u = PartialValue.map Arrow.src u')
    (h1 : compPart u (PartialValue.map N.pTotal a) = compPart u' (PartialValue.map N.pTotal a))
    (h2 : N.subTmPart ℓ u (PartialValue.map N.qTotal a) = N.subTmPart ℓ u' (PartialValue.map N.qTotal a)) : u = u' := by
  obtain ⟨hde, hve⟩ := PartialValue.map_eq_iff.1 e
  obtain ⟨hde', hve'⟩ := PartialValue.map_eq_iff.1 e'
  obtain ⟨hds, hvs⟩ := PartialValue.map_eq_iff.1 hs
  refine PartialValue.ext hds fun hu hu' => ?_
  exact arrow_ext _ _ _ (hve hu (hde.1 hu)) (hve' hu' (hde'.1 hu')) (hvs hu hu') _ _ _ _
    (PartialValue.val_eq h1 ⟨hu, hde.1 hu, hve hu (hde.1 hu)⟩ ⟨hu', hde'.1 hu', hve' hu' (hde'.1 hu')⟩)
    (PartialValue.val_eq h2 ⟨hu, hde.1 hu, hve hu (hde.1 hu)⟩ ⟨hu', hde'.1 hu', hve' hu' (hde'.1 hu')⟩)

end CwF

/-! ## Germs of types and terms -/

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} (N : ∀ i, CwF.{u, v, w} (C i))

/-- Germs of families of partial types of level `ℓ` with their contexts. -/
abbrev GermTy (F : SetFilter I) (ℓ : Nat) : Type (max uI u w) := GermSec (fun i => (N i).Ty ℓ) F

/-- Germs of families of partial terms of level `ℓ` with their contexts. -/
abbrev GermTm (F : SetFilter I) (ℓ : Nat) : Type (max uI u w) := GermSec (fun i => (N i).Tm ℓ) F

/-- Substitution in germs of types. -/
abbrev germSubTy {ℓ : Nat} (f : GermHom C F) (A : GermTy N F ℓ) : GermTy N F ℓ :=
  germSub (fun i => (N i).Ty ℓ) (fun i {_ _} σ A => (N i).subTy σ A) f A

/-- Substitution in germs of terms. -/
abbrev germSubTm {ℓ : Nat} (f : GermHom C F) (t : GermTm N F ℓ) : GermTm N F ℓ :=
  germSub (fun i => (N i).Tm ℓ) (fun i {_ _} σ t => (N i).subTm σ t) f t

/-- The germ of the types of a germ of terms. -/
def germTp {ℓ : Nat} (t : GermTm N F ℓ) : GermTy N F ℓ := Germ.map F (fun i => PartialValue.map (N i).tpTotal) t

/-- The germ of extensions. -/
def germExt {ℓ : Nat} (A : GermTy N F ℓ) : GermObj C F := Germ.map F (fun i => PartialValue.map (N i).extTotal) A

/-- The germ of display maps. -/
def germP {ℓ : Nat} (A : GermTy N F ℓ) : GermHom C F := Germ.map F (fun i => PartialValue.map (N i).pTotal) A

/-- The germ of generic terms. -/
def germQ {ℓ : Nat} (A : GermTy N F ℓ) : GermTm N F ℓ := Germ.map F (fun i => PartialValue.map (N i).qTotal) A

/-- The germ of the terminal objects. -/
def germOne : GermObj C F := F.germ fun i => PartialValue.pure (N i).one

/-- The germ of the morphisms into the terminal objects. -/
def germBang (X : GermObj C F) : GermHom C F := Germ.map F (fun i => PartialValue.map (N i).bangTotal) X

/-- The germ of pairings. -/
def germPair {ℓ : Nat} (f : GermHom C F) (t : GermTm N F ℓ) (A : GermTy N F ℓ) : GermHom C F :=
  Germ.map₃ F (fun i => (N i).pairPart) f t A

variable {N}

theorem germContext_germTp {ℓ : Nat} (t : GermTm N F ℓ) : germContext _ (germTp N t) = germContext _ t :=
  Quotient.inductionOn t fun _ => rfl

theorem germTp_germSub {ℓ : Nat} (f : GermHom C F) (t : GermTm N F ℓ) :
    germTp N (germSubTm N f t) = germSubTy N f (germTp N t) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction t using Quotient.inductionOn with
  | h t => exact F.germ_sound (F.mono F.univ_mem fun _ _ => tp_subTmPart)

theorem germSrc_germP {ℓ : Nat} (A : GermTy N F ℓ) : germSrc (germP N A) = germExt N A :=
  Quotient.inductionOn A fun _ => rfl

theorem germTgt_germP {ℓ : Nat} (A : GermTy N F ℓ) : germTgt (germP N A) = germContext _ A :=
  Quotient.inductionOn A fun _ => rfl

theorem germContext_germQ {ℓ : Nat} (A : GermTy N F ℓ) : germContext _ (germQ N A) = germExt N A :=
  Quotient.inductionOn A fun _ => rfl

theorem germTp_germQ {ℓ : Nat} (A : GermTy N F ℓ) : germTp N (germQ N A) = germSubTy N (germP N A) A := by
  induction A using Quotient.inductionOn with
  | h A => exact F.germ_sound (F.mono F.univ_mem fun i _ => tp_qPart (A i))

theorem germSrc_germBang (X : GermObj C F) : germSrc (germBang N X) = X :=
  Quotient.inductionOn X fun _ => rfl

theorem germTgt_germBang {X : GermObj C F} (hX : F.Defined X) : germTgt (germBang N X) = germOne N := by
  induction X using Quotient.inductionOn with
  | h x => exact F.germ_sound (F.mono hX fun _ h => bangPart_tgt h)

theorem germBang_unique {X : GermObj C F} {f : GermHom C F} (h1 : germSrc f = X) (h2 : germTgt f = germOne N) :
    f = germBang N X := by
  subst h1
  induction f using Quotient.inductionOn with
  | h f => exact F.germ_sound (F.mono (F.germ_exact h2) fun _ e => bangPart_unique e)

theorem defined_germExt {ℓ : Nat} {X : GermObj C F} {A : GermTy N F ℓ} (hA : germContext _ A = X) (hX : F.Defined X) :
    F.Defined (germExt N A) :=
  F.defined_map _ (F.defined_of_map_eq hA hX)

section Pair

variable {ℓ : Nat} {f : GermHom C F} {t : GermTm N F ℓ} {A : GermTy N F ℓ}

theorem germSrc_germPair (H1 : germSrc f = germContext _ t) (H2 : germTgt f = germContext _ A)
    (H3 : germTp N t = germSubTy N f A) : germSrc (germPair N f t A) = germSrc f := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction t using Quotient.inductionOn with
  | h t =>
  induction A using Quotient.inductionOn with
  | h A =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact H1)
    (F.inter_mem (F.germ_exact H2) (F.germ_exact H3))) fun _ ⟨e1, e2, e3⟩ => pairPart_src e1 e2 e3)

theorem germTgt_germPair (H1 : germSrc f = germContext _ t) (H2 : germTgt f = germContext _ A)
    (H3 : germTp N t = germSubTy N f A) : germTgt (germPair N f t A) = germExt N A := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction t using Quotient.inductionOn with
  | h t =>
  induction A using Quotient.inductionOn with
  | h A =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact H1)
    (F.inter_mem (F.germ_exact H2) (F.germ_exact H3))) fun _ ⟨e1, e2, e3⟩ => pairPart_tgt e1 e2 e3)

theorem germP_germPair (H1 : germSrc f = germContext _ t) (H2 : germTgt f = germContext _ A)
    (H3 : germTp N t = germSubTy N f A) : germComp (germPair N f t A) (germP N A) = f := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction t using Quotient.inductionOn with
  | h t =>
  induction A using Quotient.inductionOn with
  | h A =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact H1)
    (F.inter_mem (F.germ_exact H2) (F.germ_exact H3))) fun _ ⟨e1, e2, e3⟩ => p_pairPart e1 e2 e3)

theorem germQ_germPair (H1 : germSrc f = germContext _ t) (H2 : germTgt f = germContext _ A)
    (H3 : germTp N t = germSubTy N f A) : germSubTm N (germPair N f t A) (germQ N A) = t := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction t using Quotient.inductionOn with
  | h t =>
  induction A using Quotient.inductionOn with
  | h A =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact H1)
    (F.inter_mem (F.germ_exact H2) (F.germ_exact H3))) fun _ ⟨e1, e2, e3⟩ => q_pairPart e1 e2 e3)

end Pair

theorem germHom_ext {ℓ : Nat} {τ τ' : GermHom C F} {A : GermTy N F ℓ} (e : germTgt τ = germExt N A)
    (e' : germTgt τ' = germExt N A) (hs : germSrc τ = germSrc τ') (h1 : germComp τ (germP N A) = germComp τ' (germP N A))
    (h2 : germSubTm N τ (germQ N A) = germSubTm N τ' (germQ N A)) : τ = τ' := by
  induction τ using Quotient.inductionOn with
  | h τ =>
  induction τ' using Quotient.inductionOn with
  | h τ' =>
  induction A using Quotient.inductionOn with
  | h A =>
  exact F.germ_sound (F.mono (F.inter_mem (F.inter_mem (F.germ_exact e) (F.germ_exact e'))
    (F.inter_mem (F.germ_exact hs) (F.inter_mem (F.germ_exact h1) (F.germ_exact h2))))
    fun _ ⟨⟨e1, e2⟩, e3, e4, e5⟩ => hom_extPart e1 e2 e3 e4 e5)

end SetFilter

/-! ## The natural model -/

namespace CwF

open SetFilter

variable {I : Type uI} {C : I → Cat.{u, v}} (N : ∀ i, CwF.{u, v, w} (C i)) (F : SetFilter I)

/-- **The natural model of the filter quotient**: dependent germs of types and terms,
with comprehension. -/
def filterCwF : CwF.{max uI u, max uI u v, max uI u w} (Cat.filterCat C F) where
  one := ⟨germOne N, F.mono F.univ_mem fun _ _ => trivial⟩
  bang X := ⟨germBang N X.1, germSrc_germBang X.1, germTgt_germBang X.2⟩
  bang_unique f := Subtype.ext (germBang_unique f.2.1 f.2.2)
  Ty ℓ X := {A : GermTy N F ℓ // germContext _ A = X.1}
  subTy σ A := ⟨germSubTy N σ.1 A.1, (germSub_germContext (σ.2.2.trans A.2.symm)).trans σ.2.1⟩
  subTy_id A := Subtype.ext (germSub_germIdentity (fun i {_} A => (N i).subTy_id A) A.2)
  subTy_comp σ τ A := Subtype.ext (germSub_germComp (fun i {_ _ _} σ τ A => (N i).subTy_comp σ τ A)
    (σ.2.2.trans τ.2.1.symm) (τ.2.2.trans A.2.symm))
  Tm ℓ X := {t : GermTm N F ℓ // germContext _ t = X.1}
  subTm σ t := ⟨germSubTm N σ.1 t.1, (germSub_germContext (σ.2.2.trans t.2.symm)).trans σ.2.1⟩
  subTm_id t := Subtype.ext (germSub_germIdentity (fun i {_} t => (N i).subTm_id t) t.2)
  subTm_comp σ τ t := Subtype.ext (germSub_germComp (fun i {_ _ _} σ τ t => (N i).subTm_comp σ τ t)
    (σ.2.2.trans τ.2.1.symm) (τ.2.2.trans t.2.symm))
  tp t := ⟨germTp N t.1, (germContext_germTp t.1).trans t.2⟩
  tp_subTm σ t := Subtype.ext (germTp_germSub σ.1 t.1)
  ext _ A := ⟨germExt N A.1, defined_germExt A.2 (Subtype.property _)⟩
  p A := ⟨germP N A.1, germSrc_germP A.1, (germTgt_germP A.1).trans A.2⟩
  q A := ⟨germQ N A.1, germContext_germQ A.1⟩
  tp_q A := Subtype.ext (germTp_germQ A.1)
  pair := fun {_ _ _ A} σ a h => ⟨germPair N σ.1 a.1 A.1,
    (germSrc_germPair (σ.2.1.trans a.2.symm) (σ.2.2.trans A.2.symm) (congrArg Subtype.val h)).trans σ.2.1,
    germTgt_germPair (σ.2.1.trans a.2.symm) (σ.2.2.trans A.2.symm) (congrArg Subtype.val h)⟩
  p_pair := fun {_ _ _ A} σ a h => Subtype.ext
    (germP_germPair (σ.2.1.trans a.2.symm) (σ.2.2.trans A.2.symm) (congrArg Subtype.val h))
  q_pair := fun {_ _ _ A} σ a h => Subtype.ext
    (germQ_germPair (σ.2.1.trans a.2.symm) (σ.2.2.trans A.2.symm) (congrArg Subtype.val h))
  hom_ext := fun {_ _ _ _} τ τ' h1 h2 => Subtype.ext (germHom_ext τ.2.2 τ'.2.2
    (τ.2.1.trans τ'.2.1.symm) (congrArg Subtype.val h1) (congrArg Subtype.val h2))

end CwF

end Cwf
