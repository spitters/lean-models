/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/


/-!
# Categories, without Mathlib's category theory

`Cwf.Cat` is a category given by its data and laws, with composition in diagrammatic order
(`comp f g` is "first `f`, then `g`", Mathlib's `f ≫ g`). It is the category of contexts of the
models `Cwf.CwF`. Instances: `setCat` (the category of types of a fixed universe and
functions) and `prodCat` (the product of two categories, with its projections `fstFunctor` and
`sndFunctor`).

Functors (`Cat.Functor`) are given with their identity and composition.
-/

namespace Cwf

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

/-- **A category**, with composition in diagrammatic order. -/
structure Cat : Type (max (u + 1) (v + 1)) where
  /-- The objects. -/
  Obj : Type u
  /-- The morphisms. -/
  Hom : Obj → Obj → Type v
  /-- The identity. -/
  id : (X : Obj) → Hom X X
  /-- Composition: `comp f g` is `f` followed by `g`. -/
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

namespace Cat

/-- **The category of types** of universe `w` and functions. -/
@[reducible] def setCat : Cat.{w + 1, w} where
  Obj := Type w
  Hom X Y := X → Y
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- **The product of two categories**: pairs of objects and pairs of morphisms. -/
@[reducible] def prodCat (C : Cat.{u₁, v₁}) (D : Cat.{u₂, v₂}) : Cat.{max u₁ u₂, max v₁ v₂} where
  Obj := C.Obj × D.Obj
  Hom X Y := C.Hom X.1 Y.1 × D.Hom X.2 Y.2
  id X := (C.id X.1, D.id X.2)
  comp f g := (C.comp f.1 g.1, D.comp f.2 g.2)
  id_comp f := by rw [C.id_comp, D.id_comp]
  comp_id f := by rw [C.comp_id, D.comp_id]
  assoc f g h := by rw [C.assoc, D.assoc]

/-- **A functor** between categories. -/
structure Functor (C : Cat.{u₁, v₁}) (D : Cat.{u₂, v₂}) where
  /-- The map of objects. -/
  obj : C.Obj → D.Obj
  /-- The map of morphisms. -/
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- The identity functor. -/
@[reducible] def Functor.id (C : Cat.{u₁, v₁}) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The composite of two functors (`F` first, then `G`). -/
@[reducible] def Functor.comp {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}} {E : Cat.{u₃, v₃}}
    (F : Functor C D) (G : Functor D E) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

/-- The first projection functor. -/
@[reducible] def fstFunctor {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}} : Functor (prodCat C D) C where
  obj X := X.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The second projection functor. -/
@[reducible] def sndFunctor {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}} : Functor (prodCat C D) D where
  obj X := X.2
  map f := f.2
  map_id _ := rfl
  map_comp _ _ := rfl

end Cat

end Cwf
