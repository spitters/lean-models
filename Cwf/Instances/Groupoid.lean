/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Instances.Code

/-!
# Families of types over groupoids: the natural model

The category of contexts is the category of small groupoids and functors (`gpdCat`). A type of
level `ℓ` over a groupoid `G` is a family of codes over the objects with a functorial action of
the morphisms (`Fam`), a term is a type with an invariant section (`Sec`), and context extension
is the category of elements (`total`). This is the part of the groupoid model of M. Hofmann and
T. Streicher (*The groupoid interpretation of type theory*, 1998) in which the types are families
of sets.

Why groupoids and not preorders: over a preorder (or a category) a type is a functor to sets, and
its `Π` at `x` quantifies over the `y` above `x`, which substitution along a monotone map does not
preserve. Over a groupoid `Π` is computed at `x` alone, the action being conjugation. A groupoid
with at most one morphism between two objects is an equivalence relation, a symmetric preorder.

The formers are in `Cwf/Instances/GroupoidFormers.lean`. Nothing here uses `Classical.choice`.
-/

namespace Cwf

universe u

/-- **A small groupoid**, with composition in diagrammatic order. -/
structure Gpd : Type (u + 1) where
  /-- The objects. -/
  Obj : Type u
  /-- The morphisms. -/
  Hom : Obj → Obj → Type u
  /-- The identity. -/
  id : (x : Obj) → Hom x x
  /-- Composition: `f`, then `g`. -/
  comp : {x y z : Obj} → Hom x y → Hom y z → Hom x z
  /-- The inverse. -/
  inv : {x y : Obj} → Hom x y → Hom y x
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id y) = f
  assoc : ∀ {w x y z : Obj} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id y
  comp_inv : ∀ {x y : Obj} (f : Hom x y), comp f (inv f) = id x

namespace Gpd

/-- A functor between groupoids. -/
structure Fun (G H : Gpd.{u}) : Type u where
  /-- The map of objects. -/
  obj : G.Obj → H.Obj
  /-- The map of morphisms. -/
  map : {x y : G.Obj} → G.Hom x y → H.Hom (obj x) (obj y)
  map_id : ∀ x : G.Obj, map (G.id x) = H.id (obj x)
  map_comp : ∀ {x y z : G.Obj} (f : G.Hom x y) (g : G.Hom y z),
    map (G.comp f g) = H.comp (map f) (map g)

theorem Fun.ext {G H : Gpd.{u}} {F F' : Fun G H} (h : ∀ x, F.obj x = F'.obj x)
    (h' : ∀ {x y : G.Obj} (f : G.Hom x y), HEq (F.map f) (F'.map f)) : F = F' := by
  obtain ⟨o, m, i, c⟩ := F
  obtain ⟨o', m', i', c'⟩ := F'
  obtain rfl : o = o' := funext h
  obtain rfl : @m = @m' := funext fun x => funext fun y => funext fun f => eq_of_heq (h' f)
  rfl

theorem Fun.map_heq {G H : Gpd.{u}} {F F' : Fun G H} (h : F = F') {x y : G.Obj}
    (f : G.Hom x y) : HEq (F.map f) (F'.map f) := by
  subst h
  rfl

end Gpd

/-- **The category of small groupoids.** -/
@[reducible] def gpdCat : Cat.{u + 1, u} where
  Obj := Gpd.{u}
  Hom := Gpd.Fun
  id _ := ⟨fun x => x, fun f => f, fun _ => rfl, fun _ _ => rfl⟩
  comp F F' := ⟨fun x => F'.obj (F.obj x), fun f => F'.map (F.map f),
    fun x => by rw [F.map_id, F'.map_id], fun f g => by rw [F.map_comp, F'.map_comp]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace GpdCwF

open Code

/-! ## Families and sections -/

/-- **A family of types of level `ℓ`** over a groupoid. -/
structure Fam (ℓ : Nat) (G : Gpd.{u}) : Type (u + 1) where
  /-- The type at an object. -/
  obj : G.Obj → U.{u} ℓ
  /-- The action of a morphism. -/
  act : {x y : G.Obj} → G.Hom x y → El (obj x) → El (obj y)
  act_id : ∀ (x : G.Obj) (a : El (obj x)), act (G.id x) a = a
  act_comp : ∀ {x y z : G.Obj} (f : G.Hom x y) (g : G.Hom y z) (a : El (obj x)),
    act (G.comp f g) a = act g (act f a)

namespace Fam

variable {ℓ : Nat} {G H : Gpd.{u}}

/-- Two families with the same types and pointwise equal actions are equal. -/
theorem mk_congr {obj : G.Obj → U.{u} ℓ}
    {act act' : {x y : G.Obj} → G.Hom x y → El (obj x) → El (obj y)} {i c i' c'}
    (h : ∀ {x y : G.Obj} (f : G.Hom x y) (a : El (obj x)), act f a = act' f a) :
    (⟨obj, act, i, c⟩ : Fam ℓ G) = ⟨obj, act', i', c'⟩ := by
  obtain rfl : @act = @act' :=
    funext fun _ => funext fun _ => funext fun f => funext fun a => h f a
  rfl

/-- Families of propositions with the same propositions are equal. -/
theorem ext_prop {P Q : Fam.{u} 0 G} (h : ∀ x, P.obj x = Q.obj x) : P = Q := by
  obtain ⟨o, m, i, c⟩ := P
  obtain ⟨o', m', i', c'⟩ := Q
  obtain rfl : o = o' := funext h
  exact mk_congr fun _ _ => el_prop _ _

/-- Substitution along a functor. -/
@[reducible] def sub (σ : Gpd.Fun H G) (A : Fam.{u} ℓ G) : Fam.{u} ℓ H where
  obj x := A.obj (σ.obj x)
  act f a := A.act (σ.map f) a
  act_id x a := by rw [σ.map_id, A.act_id]
  act_comp f g a := by rw [σ.map_comp, A.act_comp]

theorem act_inv_act (A : Fam.{u} ℓ G) {x y : G.Obj} (f : G.Hom x y) (a : El (A.obj x)) :
    A.act (G.inv f) (A.act f a) = a := by
  rw [← A.act_comp, G.comp_inv, A.act_id]

theorem act_act_inv (A : Fam.{u} ℓ G) {x y : G.Obj} (f : G.Hom x y) (a : El (A.obj y)) :
    A.act f (A.act (G.inv f) a) = a := by
  rw [← A.act_comp, G.inv_comp, A.act_id]

theorem act_injective (A : Fam.{u} ℓ G) {x y : G.Obj} (f : G.Hom x y) {a b : El (A.obj x)}
    (h : A.act f a = A.act f b) : a = b := by
  rw [← A.act_inv_act f a, h, A.act_inv_act]

end Fam

/-- **An invariant section** of a family. -/
structure Sec {ℓ : Nat} {G : Gpd.{u}} (A : Fam.{u} ℓ G) : Type u where
  /-- The element at an object. -/
  el : (x : G.Obj) → El (A.obj x)
  nat : ∀ {x y : G.Obj} (f : G.Hom x y), A.act f (el x) = el y

/-- The terms: a family with an invariant section. -/
abbrev Term (ℓ : Nat) (G : Gpd.{u}) : Type (u + 1) := Σ A : Fam.{u} ℓ G, Sec A

section

variable {ℓ : Nat} {G H : Gpd.{u}}

/-- Substitution in sections. -/
@[reducible] def Sec.sub (σ : Gpd.Fun H G) {A : Fam.{u} ℓ G} (s : Sec A) : Sec (A.sub σ) where
  el x := s.el (σ.obj x)
  nat f := s.nat (σ.map f)

/-- A section along an equation of families. -/
@[reducible] def Sec.cast {A B : Fam.{u} ℓ G} (h : A = B) (s : Sec A) : Sec B where
  el x := castEl (congrArg (fun C : Fam ℓ G => C.obj x) h) (s.el x)
  nat f := by
    subst h
    exact s.nat f

theorem Term.ext {s t : Term.{u} ℓ G} (h : s.1 = t.1) (h' : ∀ x, HEq (s.2.el x) (t.2.el x)) :
    s = t := by
  obtain ⟨A, e, n⟩ := s
  obtain ⟨B, e', n'⟩ := t
  dsimp only at h
  subst h
  obtain rfl : e = e' := funext fun x => eq_of_heq (h' x)
  rfl

theorem Term.el_heq {s t : Term.{u} ℓ G} (h : s = t) (x : G.Obj) :
    HEq (s.2.el x) (t.2.el x) := by
  subst h
  rfl

theorem Sec.cast_el_heq {A B : Fam.{u} ℓ G} (h : A = B) (s : Sec A) (x : G.Obj) :
    HEq ((s.cast h).el x) (s.el x) :=
  castEl_heq (congrArg (fun C : Fam ℓ G => C.obj x) h) _

/-! ## The category of elements -/

/-- **The category of elements** of a family, a groupoid over `G`. -/
@[reducible] def total (G : Gpd.{u}) (A : Fam.{u} ℓ G) : Gpd.{u} where
  Obj := Σ x : G.Obj, El (A.obj x)
  Hom X Y := { f : G.Hom X.1 Y.1 // A.act f X.2 = Y.2 }
  id X := ⟨G.id X.1, A.act_id X.1 X.2⟩
  comp f g := ⟨G.comp f.1 g.1, by rw [A.act_comp, f.2, g.2]⟩
  inv {X _} f := ⟨G.inv f.1, (congrArg (A.act (G.inv f.1)) f.2.symm).trans (A.act_inv_act f.1 X.2)⟩
  id_comp f := Subtype.ext (G.id_comp f.1)
  comp_id f := Subtype.ext (G.comp_id f.1)
  assoc f g h := Subtype.ext (G.assoc f.1 g.1 h.1)
  inv_comp f := Subtype.ext (G.inv_comp f.1)
  comp_inv f := Subtype.ext (G.comp_inv f.1)

theorem total_hom_heq {A : Fam.{u} ℓ G} {X X' Y Y' : (total G A).Obj} (hX : X = X') (hY : Y = Y')
    {f : (total G A).Hom X Y} {f' : (total G A).Hom X' Y'} (h : HEq f.1 f'.1) : HEq f f' := by
  subst hX hY
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

end

/-! ## The natural model -/

/-- The groupoid with one object and one morphism. -/
@[reducible] def point : Gpd.{u} where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- **The natural model of families of types over groupoids.** -/
@[reducible] def cwf : CwF.{u + 1, u, u + 1} gpdCat.{u} where
  one := point
  bang _ := ⟨fun _ => PUnit.unit, fun _ => PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩
  bang_unique _ := rfl
  Ty ℓ G := Fam ℓ G
  subTy σ A := A.sub σ
  subTy_id _ := rfl
  subTy_comp _ _ _ := rfl
  Tm ℓ G := Term ℓ G
  subTm σ t := ⟨t.1.sub σ, t.2.sub σ⟩
  subTm_id _ := rfl
  subTm_comp _ _ _ := rfl
  tp t := t.1
  tp_subTm _ _ := rfl
  ext G A := total G A
  p _ := ⟨fun X => X.1, fun f => f.1, fun _ => rfl, fun _ _ => rfl⟩
  q A := ⟨A.sub ⟨fun X => X.1, fun f => f.1, fun _ => rfl, fun _ _ => rfl⟩,
    ⟨fun X => X.2, fun f => f.2⟩⟩
  tp_q _ := rfl
  pair σ a h :=
    { obj := fun x => ⟨σ.obj x, (a.2.cast h).el x⟩
      map := fun f => ⟨σ.map f, (a.2.cast h).nat f⟩
      map_id := fun x => Subtype.ext (σ.map_id x)
      map_comp := fun f g => Subtype.ext (σ.map_comp f g) }
  p_pair _ _ _ := rfl
  q_pair _ a h := Term.ext h.symm fun x => a.2.cast_el_heq h x
  hom_ext τ τ' h1 h2 := by
    have ho : ∀ x, τ.obj x = τ'.obj x := fun x =>
      Sigma.ext (congrArg (fun F : Gpd.Fun _ _ => F.obj x) h1) (Term.el_heq h2 x)
    exact Gpd.Fun.ext ho fun f => total_hom_heq (ho _) (ho _) (Gpd.Fun.map_heq h1 f)

end GpdCwF

end Cwf
