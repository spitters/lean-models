/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.SetFilter

/-!
# Partial values and their germs

A partial value `PartialValue β` is a proposition `dom` with a value of `β` under a proof of it.
These are the partial elements of Johnstone, *Sketches of an Elephant*, A2.4. The filter quotient is
built from germs of families of partial values. A germ is **defined** (`SetFilter.Defined`) when the
domains of a representative form a set of the filter.

A partial value carries its own domain. So each operation of the filter quotient is an operation at
each index, defined where the matching conditions of the factor hold. It needs no representative of a
germ and no decision whether a value is defined, and hence no choice.
-/

namespace Cwf

universe uI u v w w₁ w₂ w₃ w₄ w₅

/-- **A partial value**: a proposition and a value under a proof of it. -/
structure PartialValue (β : Type w) : Type w where
  /-- The domain of definition. -/
  dom : Prop
  /-- The value, under a proof of the domain. -/
  val : dom → β

namespace PartialValue

variable {β : Type w₁} {γ : Type w₂} {δ : Type w₃} {ε : Type w₄}

/-- **Extensionality of partial values**: equivalent domains and equal values. -/
theorem ext {x y : PartialValue β} (hd : x.dom ↔ y.dom) (hv : ∀ hx hy, x.val hx = y.val hy) : x = y := by
  cases x with
  | mk d f =>
  cases y with
  | mk d' g =>
  cases propext hd
  exact congrArg (PartialValue.mk d) (funext fun h => hv h h)

theorem dom_iff {x y : PartialValue β} (h : x = y) : x.dom ↔ y.dom := h ▸ Iff.rfl

theorem val_eq {x y : PartialValue β} (h : x = y) (hx : x.dom) (hy : y.dom) : x.val hx = y.val hy := by
  subst h
  rfl

theorem ext_iff {x y : PartialValue β} : x = y ↔ (x.dom ↔ y.dom) ∧ ∀ hx hy, x.val hx = y.val hy :=
  ⟨fun h => ⟨dom_iff h, val_eq h⟩, fun h => ext h.1 h.2⟩

/-- The total partial value. -/
def pure (b : β) : PartialValue β := ⟨True, fun _ => b⟩

/-- The componentwise map. -/
def map (f : β → γ) (x : PartialValue β) : PartialValue γ := ⟨x.dom, fun h => f (x.val h)⟩

/-- Binding along a partial function. -/
def bind (x : PartialValue β) (f : β → PartialValue γ) : PartialValue γ :=
  ⟨∃ hx : x.dom, (f (x.val hx)).dom, fun h => (f (x.val h.fst)).val h.snd⟩

/-- Binding two partial values along a partial function. -/
def bind₂ (x : PartialValue β) (y : PartialValue γ) (f : β → γ → PartialValue δ) : PartialValue δ :=
  ⟨∃ (hx : x.dom) (hy : y.dom), (f (x.val hx) (y.val hy)).dom,
    fun h => (f (x.val h.fst) (y.val h.snd.fst)).val h.snd.snd⟩

/-- Binding three partial values along a partial function. -/
def bind₃ (x : PartialValue β) (y : PartialValue γ) (z : PartialValue δ) (f : β → γ → δ → PartialValue ε) : PartialValue ε :=
  ⟨∃ (hx : x.dom) (hy : y.dom) (hz : z.dom), (f (x.val hx) (y.val hy) (z.val hz)).dom,
    fun h => (f (x.val h.fst) (y.val h.snd.fst) (z.val h.snd.snd.fst)).val h.snd.snd.snd⟩

/-- Binding four partial values along a partial function. -/
def bind₄ {ζ : Type w₅} (x : PartialValue β) (y : PartialValue γ) (z : PartialValue δ) (t : PartialValue ε) (f : β → γ → δ → ε → PartialValue ζ) :
    PartialValue ζ :=
  ⟨∃ (hx : x.dom) (hy : y.dom) (hz : z.dom) (ht : t.dom),
      (f (x.val hx) (y.val hy) (z.val hz) (t.val ht)).dom,
    fun h => (f (x.val h.fst) (y.val h.snd.fst) (z.val h.snd.snd.fst)
      (t.val h.snd.snd.snd.fst)).val h.snd.snd.snd.snd⟩

theorem map_eq_iff {f : β → δ} {g : γ → δ} {x : PartialValue β} {y : PartialValue γ} :
    map f x = map g y ↔ (x.dom ↔ y.dom) ∧ ∀ hx hy, f (x.val hx) = g (y.val hy) :=
  ext_iff

theorem map_pure (f : β → γ) (b : β) : map f (pure b) = pure (f b) := rfl

theorem bind₂_pure(b : β) (c : γ) (f : β → γ → PartialValue δ) : bind₂ (pure b) (pure c) f = f b c :=
  ext ⟨fun h => h.snd.snd, fun h => ⟨trivial, trivial, h⟩⟩ fun _ _ => rfl

theorem bind₃_pure (b : β) (c : γ) (d : δ) (f : β → γ → δ → PartialValue ε) :
    bind₃ (pure b) (pure c) (pure d) f = f b c d :=
  ext ⟨fun h => h.snd.snd.snd, fun h => ⟨trivial, trivial, trivial, h⟩⟩ fun _ _ => rfl

theorem bind₄_pure {ζ : Type w₅} (b : β) (c : γ) (d : δ) (e : ε) (f : β → γ → δ → ε → PartialValue ζ) :
    bind₄ (pure b) (pure c) (pure d) (pure e) f = f b c d e :=
  ext ⟨fun h => h.snd.snd.snd.snd, fun h => ⟨trivial, trivial, trivial, trivial, h⟩⟩ fun _ _ => rfl

/-- A partial value whose domain holds is total. -/
theorem mk_of {P : Prop} (h : P) (v : P → β) : (⟨P, v⟩ : PartialValue β) = pure (v h) :=
  ext ⟨fun _ => trivial, fun _ => h⟩ fun _ _ => rfl

end PartialValue

namespace SetFilter

variable {I : Type uI} (F : SetFilter I)

/-- **A defined germ** of a family of partial values: the domains of a representative form a set
of the filter. -/
def Defined {β : I → Type w} (X : F.Germ fun i => PartialValue (β i)) : Prop :=
  Quotient.liftOn X (fun x => F.mem fun i => (x i).dom) fun _ _ h =>
    propext ⟨fun hx => F.mono (F.inter_mem hx h) fun _ ⟨hd, e⟩ => (PartialValue.dom_iff e).1 hd,
      fun hy => F.mono (F.inter_mem hy h) fun _ ⟨hd, e⟩ => (PartialValue.dom_iff e).2 hd⟩

/-- A germ with the same domains as a defined germ is defined. -/
theorem defined_of_map_eq {β : I → Type w₁} {γ : I → Type w₂} {φ : ∀ i, β i → γ i}
    {X : F.Germ fun i => PartialValue (β i)} {Y : F.Germ fun i => PartialValue (γ i)}
    (h : Germ.map F (fun i => PartialValue.map (φ i)) X = Y) (hY : F.Defined Y) : F.Defined X := by
  induction X using Quotient.inductionOn with
  | h x =>
  subst h
  exact F.mono hY fun _ h => h

/-- Defined germs are preserved by maps. -/
theorem defined_map {β : I → Type w₁} {γ : I → Type w₂} (φ : ∀ i, β i → γ i)
    {X : F.Germ fun i => PartialValue (β i)} (hX : F.Defined X) :
    F.Defined (Germ.map F (fun i => PartialValue.map (φ i)) X) := by
  induction X using Quotient.inductionOn with
  | h x => exact hX

/-- **Lifting a componentwise statement to germs**: an equation of germs of families holds when it
holds on a set of the filter. -/
theorem germ_sound {β : I → Type w} {f g : ∀ i, β i} (h : F.mem fun i => f i = g i) :
    F.germ f = F.germ g :=
  Quotient.sound h

theorem germ_exact {β : I → Type w} {f g : ∀ i, β i} (h : F.germ f = F.germ g) :
    F.mem fun i => f i = g i :=
  Quotient.exact h

/-- The componentwise map of germs along a family of ternary functions. -/
def Germ.map₃ {β : I → Type w₁} {γ : I → Type w₂} {δ : I → Type w₃} {ε : I → Type w₄}
    (φ : ∀ i, β i → γ i → δ i → ε i) (x : F.Germ β) (y : F.Germ γ) (z : F.Germ δ) : F.Germ ε :=
  Germ.map₂ F (fun _ f d => f d) (Germ.map₂ F (fun i b c => φ i b c) x y) z

/-- The componentwise map of germs along a family of quaternary functions. -/
def Germ.map₄ {β : I → Type w₁} {γ : I → Type w₂} {δ : I → Type w₃} {ε : I → Type w₄}
    {ζ : I → Type w} (φ : ∀ i, β i → γ i → δ i → ε i → ζ i) (x : F.Germ β) (y : F.Germ γ)
    (z : F.Germ δ) (t : F.Germ ε) : F.Germ ζ :=
  Germ.map₂ F (fun _ f d => f d) (Germ.map₃ F (fun i b c d => φ i b c d) x y z) t

end SetFilter

end Cwf
