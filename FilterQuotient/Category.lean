/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.PartialValue

/-!
# The filter quotient of a family of categories

`filterCat C F` is the filter quotient of the categories `C i` modulo the filter `F` (Johnstone,
*Sketches of an Elephant*), built without representatives:

* an object is a defined germ of a family of partial objects;
* a morphism from `X` to `Y` is a germ of a family of partial morphisms with their sources and
  targets (`Cat.Arrow`), whose germ of sources is `X` and whose germ of targets is `Y`;
* identities and composition are computed at each index; composition is defined where the middle
  objects agree (`Cat.compTotal`).

Two morphisms are equal when their germs are equal. So a law of the category is a law at each index
(`compPart_src`, `id_compPart`, `assocPart`) that holds on a set of the filter.

Names: for an operation `op`, `opTotal` acts on objects, morphisms, types and terms that carry their
contexts, `opVal` is the operation along equations between these contexts, `opPart` acts on partial
values, and `germOp` acts on germs.
-/

namespace Cwf

universe uI u v

namespace Cat

variable (C : Cat.{u, v})

/-- A morphism of `C` with its source and target. -/
abbrev Arrow : Type (max u v) := Σ a : C.Obj, Σ b : C.Obj, C.Hom a b

variable {C}

/-- The source. -/
def Arrow.src (f : C.Arrow) : C.Obj := f.1

/-- The target. -/
def Arrow.tgt (f : C.Arrow) : C.Obj := f.2.1

/-- The identity with its source and target. -/
def idTotal (a : C.Obj) : C.Arrow := ⟨a, a, C.id a⟩

/-- The composite of two morphisms along an equation of the middle objects. -/
def compVal : (f g : C.Arrow) → f.2.1 = g.1 → C.Arrow
  | ⟨a, _, f⟩, ⟨_, c, g⟩, rfl => ⟨a, c, C.comp f g⟩

/-- Composition of morphisms with sources and targets, defined when the middle objects agree. -/
def compTotal (f g : C.Arrow) : PartialValue C.Arrow := ⟨f.2.1 = g.1, compVal f g⟩

/-- Composition of partial morphisms. -/
def compPart (u v : PartialValue C.Arrow) : PartialValue C.Arrow := PartialValue.bind₂ u v compTotal

theorem compVal_src : ∀ (f g : C.Arrow) (e : f.2.1 = g.1), (compVal f g e).1 = f.1
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

theorem compVal_tgt : ∀ (f g : C.Arrow) (e : f.2.1 = g.1), (compVal f g e).2.1 = g.2.1
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

theorem compVal_idTotal (s : C.Arrow) (e : (idTotal s.1).2.1 = s.1) : compVal (idTotal s.1) s e = s := by
  obtain ⟨a, b, g⟩ := s
  cases e
  show (⟨a, b, C.comp (C.id a) g⟩ : C.Arrow) = ⟨a, b, g⟩
  rw [C.id_comp]

theorem compVal_idTotal' (s : C.Arrow) (e : s.2.1 = (idTotal s.2.1).1) : compVal s (idTotal s.2.1) e = s := by
  obtain ⟨a, b, g⟩ := s
  cases e
  show (⟨a, b, C.comp g (C.id b)⟩ : C.Arrow) = ⟨a, b, g⟩
  rw [C.comp_id]

theorem compVal_assoc (s1 s2 s3 : C.Arrow) (e1 : s1.2.1 = s2.1) (e2 : (compVal s1 s2 e1).2.1 = s3.1)
    (e3 : s2.2.1 = s3.1) (e4 : s1.2.1 = (compVal s2 s3 e3).1) :
    compVal (compVal s1 s2 e1) s3 e2 = compVal s1 (compVal s2 s3 e3) e4 := by
  obtain ⟨a, b, f⟩ := s1
  obtain ⟨b', c, g⟩ := s2
  obtain ⟨c', d, k⟩ := s3
  change b = b' at e1
  change c = c' at e3
  subst e1 e3
  show (⟨a, d, C.comp (C.comp f g) k⟩ : C.Arrow) = ⟨a, d, C.comp f (C.comp g k)⟩
  rw [C.assoc]

/-! ## The laws at one index -/

theorem compPart_src {u v : PartialValue C.Arrow} (h : PartialValue.map Arrow.tgt u = PartialValue.map Arrow.src v) :
    PartialValue.map Arrow.src (compPart u v) = PartialValue.map Arrow.src u := by
  obtain ⟨hd, hv⟩ := PartialValue.map_eq_iff.1 h
  exact PartialValue.ext ⟨fun h => h.fst, fun hu => ⟨hu, hd.1 hu, hv hu (hd.1 hu)⟩⟩
    fun _ _ => compVal_src _ _ _

theorem compPart_tgt {u v : PartialValue C.Arrow} (h : PartialValue.map Arrow.tgt u = PartialValue.map Arrow.src v) :
    PartialValue.map Arrow.tgt (compPart u v) = PartialValue.map Arrow.tgt v := by
  obtain ⟨hd, hv⟩ := PartialValue.map_eq_iff.1 h
  exact PartialValue.ext ⟨fun h => h.snd.fst, fun hw => ⟨hd.2 hw, hw, hv (hd.2 hw) hw⟩⟩
    fun _ _ => compVal_tgt _ _ _

theorem id_compPart {x : PartialValue C.Obj} {v : PartialValue C.Arrow} (h : PartialValue.map Arrow.src v = x) :
    compPart (PartialValue.map idTotal x) v = v := by
  subst h
  exact PartialValue.ext ⟨fun h => h.snd.fst, fun hv => ⟨hv, hv, rfl⟩⟩ fun h _ => compVal_idTotal _ h.snd.snd

theorem comp_idPart {y : PartialValue C.Obj} {u : PartialValue C.Arrow} (h : PartialValue.map Arrow.tgt u = y) :
    compPart u (PartialValue.map idTotal y) = u := by
  subst h
  exact PartialValue.ext ⟨fun h => h.fst, fun hu => ⟨hu, hu, rfl⟩⟩ fun h _ => compVal_idTotal' _ h.snd.snd

theorem assocPart {u v w : PartialValue C.Arrow} (h1 : PartialValue.map Arrow.tgt u = PartialValue.map Arrow.src v)
    (h2 : PartialValue.map Arrow.tgt v = PartialValue.map Arrow.src w) :
    compPart (compPart u v) w = compPart u (compPart v w) := by
  obtain ⟨hd1, hv1⟩ := PartialValue.map_eq_iff.1 h1
  obtain ⟨hd2, hv2⟩ := PartialValue.map_eq_iff.1 h2
  exact PartialValue.ext ⟨fun h => ⟨h.fst.fst, ⟨h.fst.snd.fst, h.snd.fst, hv2 _ _⟩,
      (hv1 _ _).trans (compVal_src _ _ _).symm⟩,
    fun h => ⟨⟨h.fst, h.snd.fst.fst, hv1 _ _⟩, h.snd.fst.snd.fst,
      (compVal_tgt _ _ _).trans (hv2 _ _)⟩⟩
    fun h h' => compVal_assoc _ _ _ h.fst.snd.snd h.snd.snd h'.snd.fst.snd.snd h'.snd.snd

end Cat

/-! ## Germs of partial objects and morphisms -/

namespace SetFilter

variable {I : Type uI} (C : I → Cat.{u, v}) (F : SetFilter I)

/-- Germs of families of partial objects. -/
abbrev GermObj : Type (max uI u) := F.Germ fun i => PartialValue (C i).Obj

/-- Germs of families of partial morphisms with their sources and targets. -/
abbrev GermHom : Type (max uI u v) := F.Germ fun i => PartialValue (C i).Arrow

variable {C F}

/-- The germ of sources. -/
def germSrc (f : GermHom C F) : GermObj C F := Germ.map F (fun _ => PartialValue.map Cat.Arrow.src) f

/-- The germ of targets. -/
def germTgt (f : GermHom C F) : GermObj C F := Germ.map F (fun _ => PartialValue.map Cat.Arrow.tgt) f

/-- The germ of identities. -/
def germIdentity (X : GermObj C F) : GermHom C F := Germ.map F (fun _ => PartialValue.map Cat.idTotal) X

/-- The germ of composites. -/
def germComp (f g : GermHom C F) : GermHom C F := Germ.map₂ F (fun _ => Cat.compPart) f g

theorem germSrc_germIdentity (X : GermObj C F) : germSrc (germIdentity X) = X := Quotient.inductionOn X fun _ => rfl

theorem germTgt_germIdentity (X : GermObj C F) : germTgt (germIdentity X) = X := Quotient.inductionOn X fun _ => rfl

theorem germSrc_germComp {f g : GermHom C F} (h : germTgt f = germSrc g) : germSrc (germComp f g) = germSrc f := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction g using Quotient.inductionOn with
  | h g =>
  exact F.germ_sound (F.mono (F.germ_exact h) fun _ e => Cat.compPart_src e)

theorem germTgt_germComp {f g : GermHom C F} (h : germTgt f = germSrc g) : germTgt (germComp f g) = germTgt g := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction g using Quotient.inductionOn with
  | h g =>
  exact F.germ_sound (F.mono (F.germ_exact h) fun _ e => Cat.compPart_tgt e)

theorem germIdentity_germComp {X : GermObj C F} {f : GermHom C F} (h : germSrc f = X) : germComp (germIdentity X) f = f := by
  subst h
  induction f using Quotient.inductionOn with
  | h f => exact F.germ_sound (F.mono F.univ_mem fun _ _ => Cat.id_compPart rfl)

theorem germComp_germIdentity {Y : GermObj C F} {f : GermHom C F} (h : germTgt f = Y) : germComp f (germIdentity Y) = f := by
  subst h
  induction f using Quotient.inductionOn with
  | h f => exact F.germ_sound (F.mono F.univ_mem fun _ _ => Cat.comp_idPart rfl)

theorem germComp_assoc {f g k : GermHom C F} (h1 : germTgt f = germSrc g) (h2 : germTgt g = germSrc k) :
    germComp (germComp f g) k = germComp f (germComp g k) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction g using Quotient.inductionOn with
  | h g =>
  induction k using Quotient.inductionOn with
  | h k =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact h1) (F.germ_exact h2))
    fun _ ⟨e1, e2⟩ => Cat.assocPart e1 e2)

end SetFilter

namespace Cat

open SetFilter

variable {I : Type uI} (C : I → Cat.{u, v}) (F : SetFilter I)

/-- **The filter quotient category**: defined germs of partial objects, and germs of
partial morphisms with the given germs of sources and targets. -/
def filterCat : Cat.{max uI u, max uI u v} where
  Obj := {X : GermObj C F // F.Defined X}
  Hom X Y := {f : GermHom C F // germSrc f = X.1 ∧ germTgt f = Y.1}
  id X := ⟨germIdentity X.1, germSrc_germIdentity X.1, germTgt_germIdentity X.1⟩
  comp f g := ⟨germComp f.1 g.1, (germSrc_germComp (f.2.2.trans g.2.1.symm)).trans f.2.1,
    (germTgt_germComp (f.2.2.trans g.2.1.symm)).trans g.2.2⟩
  id_comp f := Subtype.ext (germIdentity_germComp f.2.1)
  comp_id f := Subtype.ext (germComp_germIdentity f.2.2)
  assoc f g h := Subtype.ext (germComp_assoc (f.2.2.trans g.2.1.symm) (g.2.2.trans h.2.1.symm))

end Cat

end Cwf
