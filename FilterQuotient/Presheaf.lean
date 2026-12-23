/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.Category

/-!
# Presheaves over the filter quotient

A presheaf on a category is given here by its sections `P Γ` and its action `sub`; the types and the
terms of one level of a natural model are examples. On partial values of sections with their contexts
(`Σ Γ, P Γ`) the partial morphisms act partially (`subPart`): the action is defined where the target
of the morphism is the context of the section. The laws at one index (`subPart_fst`, `subPart_id`,
`subPart_comp`) give the laws of the action on germs (`germSub_germContext`,
`germSub_germIdentity`, `germSub_germComp`).
-/

namespace Cwf

universe uI u v w

namespace Cat

variable {C : Cat.{u, v}} (P : C.Obj → Type w)
  (sub : ∀ {Δ Γ : C.Obj}, C.Hom Δ Γ → P Γ → P Δ)

/-- The action of a morphism on a section, along an equation of the target and the context. -/
def subVal : (f : C.Arrow) → (a : Σ Γ, P Γ) → f.2.1 = a.1 → Σ Γ, P Γ
  | ⟨d, _, σ⟩, ⟨_, a⟩, rfl => ⟨d, sub σ a⟩

/-- The action, defined when the target of the morphism is the context of the section. -/
def subTotal (f : C.Arrow) (a : Σ Γ, P Γ) : PartialValue (Σ Γ, P Γ) := ⟨f.2.1 = a.1, subVal P sub f a⟩

/-- The action on partial values. -/
def subPart (u : PartialValue C.Arrow) (a : PartialValue (Σ Γ, P Γ)) : PartialValue (Σ Γ, P Γ) := PartialValue.bind₂ u a (subTotal P sub)

variable {P sub}

theorem subVal_fst : ∀ (f : C.Arrow) (a : Σ Γ, P Γ) (e : f.2.1 = a.1), (subVal P sub f a e).1 = f.1
  | ⟨_, _, _⟩, ⟨_, _⟩, rfl => rfl

theorem subVal_idTotal (sub_id : ∀ {Γ : C.Obj} (a : P Γ), sub (C.id Γ) a = a) :
    ∀ (a : Σ Γ, P Γ) (e : (idTotal a.1).2.1 = a.1), subVal P sub (idTotal a.1) a e = a
  | ⟨Γ, a⟩, e => by
    cases e
    show (⟨Γ, sub (C.id Γ) a⟩ : Σ Γ, P Γ) = ⟨Γ, a⟩
    rw [sub_id]

theorem subVal_compVal
    (sub_comp : ∀ {Θ Δ Γ : C.Obj} (σ : C.Hom Θ Δ) (τ : C.Hom Δ Γ) (a : P Γ),
      sub (C.comp σ τ) a = sub σ (sub τ a)) :
    ∀ (f g : C.Arrow) (a : Σ Γ, P Γ) (e1 : f.2.1 = g.1) (e2 : (compVal f g e1).2.1 = a.1)
      (e3 : g.2.1 = a.1) (e4 : f.2.1 = (subVal P sub g a e3).1),
      subVal P sub (compVal f g e1) a e2 = subVal P sub f (subVal P sub g a e3) e4
  | ⟨a, b, f⟩, ⟨b', c, g⟩, ⟨c', t⟩, e1, e2, e3, e4 => by
    change b = b' at e1
    change c = c' at e3
    subst e1 e3
    show (⟨a, sub (C.comp f g) t⟩ : Σ Γ, P Γ) = ⟨a, sub f (sub g t)⟩
    rw [sub_comp]

theorem subPart_fst {u : PartialValue C.Arrow} {a : PartialValue (Σ Γ, P Γ)}
    (h : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a) :
    PartialValue.map Sigma.fst (subPart P sub u a) = PartialValue.map Arrow.src u := by
  obtain ⟨hd, hv⟩ := PartialValue.map_eq_iff.1 h
  exact PartialValue.ext ⟨fun h => h.fst, fun hu => ⟨hu, hd.1 hu, hv hu (hd.1 hu)⟩⟩
    fun _ _ => subVal_fst _ _ _

theorem subPart_id (sub_id : ∀ {Γ : C.Obj} (a : P Γ), sub (C.id Γ) a = a) {x : PartialValue C.Obj}
    {a : PartialValue (Σ Γ, P Γ)} (h : PartialValue.map Sigma.fst a = x) : subPart P sub (PartialValue.map idTotal x) a = a := by
  subst h
  exact PartialValue.ext ⟨fun h => h.snd.fst, fun ha => ⟨ha, ha, rfl⟩⟩
    fun h _ => subVal_idTotal sub_id _ h.snd.snd

theorem subPart_comp
    (sub_comp : ∀ {Θ Δ Γ : C.Obj} (σ : C.Hom Θ Δ) (τ : C.Hom Δ Γ) (a : P Γ),
      sub (C.comp σ τ) a = sub σ (sub τ a))
    {u v : PartialValue C.Arrow} {a : PartialValue (Σ Γ, P Γ)} (h1 : PartialValue.map Arrow.tgt u = PartialValue.map Arrow.src v)
    (h2 : PartialValue.map Arrow.tgt v = PartialValue.map Sigma.fst a) :
    subPart P sub (compPart u v) a = subPart P sub u (subPart P sub v a) := by
  obtain ⟨hd1, hv1⟩ := PartialValue.map_eq_iff.1 h1
  obtain ⟨hd2, hv2⟩ := PartialValue.map_eq_iff.1 h2
  exact PartialValue.ext ⟨fun h => ⟨h.fst.fst, ⟨h.fst.snd.fst, h.snd.fst, hv2 _ _⟩,
      (hv1 _ _).trans (subVal_fst _ _ _).symm⟩,
    fun h => ⟨⟨h.fst, h.snd.fst.fst, hv1 _ _⟩, h.snd.fst.snd.fst,
      (compVal_tgt _ _ _).trans (hv2 _ _)⟩⟩
    fun h h' => subVal_compVal sub_comp _ _ _ h.fst.snd.snd h.snd.snd h'.snd.fst.snd.snd h'.snd.snd

end Cat

namespace SetFilter

open Cat

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} (P : ∀ i, (C i).Obj → Type w)
  (sub : ∀ i {Δ Γ : (C i).Obj}, (C i).Hom Δ Γ → P i Γ → P i Δ)

/-- Germs of families of partial sections with their contexts. -/
abbrev GermSec (F : SetFilter I) : Type (max uI u w) := F.Germ fun i => PartialValue (Σ Γ, P i Γ)

/-- The germ of contexts. -/
def germContext (a : GermSec P F) : GermObj C F := Germ.map F (fun _ => PartialValue.map Sigma.fst) a

/-- The action of germs of partial morphisms on germs of partial sections. -/
def germSub (f : GermHom C F) (a : GermSec P F) : GermSec P F :=
  Germ.map₂ F (fun i => subPart (P i) (sub i)) f a

variable {P sub}

theorem germSub_germContext {f : GermHom C F} {a : GermSec P F} (h : germTgt f = germContext P a) :
    germContext P (germSub P sub f a) = germSrc f := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction a using Quotient.inductionOn with
  | h a =>
  exact F.germ_sound (F.mono (F.germ_exact h) fun _ e => subPart_fst e)

theorem germSub_germIdentity (sub_id : ∀ i {Γ : (C i).Obj} (a : P i Γ), sub i ((C i).id Γ) a = a)
    {X : GermObj C F} {a : GermSec P F} (h : germContext P a = X) : germSub P sub (germIdentity X) a = a := by
  subst h
  induction a using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono F.univ_mem fun i _ => subPart_id (sub_id i) rfl)

theorem germSub_germComp
    (sub_comp : ∀ i {Θ Δ Γ : (C i).Obj} (σ : (C i).Hom Θ Δ) (τ : (C i).Hom Δ Γ) (a : P i Γ),
      sub i ((C i).comp σ τ) a = sub i σ (sub i τ a))
    {f g : GermHom C F} {a : GermSec P F} (h1 : germTgt f = germSrc g) (h2 : germTgt g = germContext P a) :
    germSub P sub (germComp f g) a = germSub P sub f (germSub P sub g a) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction g using Quotient.inductionOn with
  | h g =>
  induction a using Quotient.inductionOn with
  | h a =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact h1) (F.germ_exact h2))
    fun i ⟨e1, e2⟩ => subPart_comp (sub_comp i) e1 e2)

end SetFilter

end Cwf
