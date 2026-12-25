/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.IndexedW

/-!
# Maps of the trees of two signatures in two universes

The trees with gluing nodes of a signature (`Sheaf.Glue.Tr`, `Sheaf/Glue/Tree.lean`) and the cast of a tree along a
map of shapes and a map of positions in the other direction (`Sheaf.Glue.castT`) live in one universe. The comparison
of the indexed W-types of two consecutive levels of the sheaf model needs the same map between the trees of two
signatures in two universes. This file has it, with the properties that are proved by induction on the trees.

* `MapTree.mapT`, `MapTree.mapS`: the map of a tree and of a section of trees along a map `φ` of the shapes and a map
  `ψ` of the positions of the image of a shape to the positions of the shape.
* `MapTree.NR_map`, `MapTree.SR_map`: two such maps, for two pairs of signatures, send related trees to related
  trees, when the maps of shapes preserve the relation of shapes and the maps of positions preserve the relation of
  positions.
* `MapTree.elN_map`, `MapTree.elS_map`: the map sends elements to elements.
* `MapTree.WIat_map`, `MapTree.WIS_map`: the map sends well-indexed trees to well-indexed trees, at corresponding
  indices.
* `MapTree.NR_round`, `MapTree.SR_round`: the composite of two maps in opposite directions sends a tree to a tree
  that is related to every tree the first one is related to, when the composites of the maps of shapes and of
  positions are related to their arguments.
-/

set_option autoImplicit false

universe v u₁ u₂

namespace SheafModel

namespace MapTree

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K]

/-! ## The map -/

section Def

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u₁)} {D : ∀ q (h : K.le q p), Sec.{v, u₁} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u₁} L q h), D q h x → ∀ s, K.le s q → Type (max v u₁)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u₁} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u₁} (M q h x d) s k → Prop}
  {L' : ∀ q, K.le q p → Type (max v u₂)} {D' : ∀ q (h : K.le q p), Sec.{v, u₂} L' q h → Prop}
  {M' : ∀ q (h : K.le q p) (x : Sec.{v, u₂} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u₂)}
  {E' : ∀ q (h : K.le q p) (x : Sec.{v, u₂} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u₂} (M' q h x d) s k → Prop}
  (φ : ∀ s (hs : K.le s p) (x : Sec.{v, u₁} L s hs), D s hs x → Sec.{v, u₂} L' s hs)
  (φD : ∀ s hs x d, D' s hs (φ s hs x d))
  (ψ : ∀ s (hs : K.le s p) (x : Sec.{v, u₁} L s hs) (d : D s hs x) u (k : K.le u s)
    (y' : Sec.{v, u₂} (M' s hs (φ s hs x d) (φD s hs x d)) u k),
    E' s hs (φ s hs x d) (φD s hs x d) u k y' → Sec.{v, u₁} (M s hs x d) u k)
  (ψE : ∀ s hs x d u k y' e', E s hs x d u k (ψ s hs x d u k y' e'))

/-- The map of a tree along a map `φ` of the shapes and a map `ψ` of the positions of the image of a shape to the
positions of the shape: a node goes to the node of the image shape whose subtree at a position is the image of the
subtree at the image of the position; a gluing goes to the gluing of the images. -/
def mapT : {s : K.P} → {hs : K.le s p} → Tr L D M E s hs → Tr L' D' M' E' s hs
  | s, hs, .sup x d f => .sup (φ s hs x d) (φD s hs x d) (fun u k y' e' =>
      mapT (f u k (ψ s hs x d u k y' e') (ψE s hs x d u k y' e')))
  | _, _, .gn C c => .gn C (fun u k m => mapT (c u k m))

/-- The map of a section of trees. -/
def mapS {q : K.P} {h : K.le q p} (z : Sec.{v, u₁} (Tr L D M E) q h) : Sec.{v, u₂} (Tr L' D' M' E') q h :=
  fun s k => mapT φ φD ψ ψE (z s k)

end Def

/-! ## Related trees -/

section Rel

variable {p p₂ : K.P} {L : ∀ q, K.le q p → Type (max v u₁)} {D : ∀ q (h : K.le q p), Sec.{v, u₁} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u₁} L q h), D q h x → ∀ s, K.le s q → Type (max v u₁)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u₁} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u₁} (M q h x d) s k → Prop}
  {L' : ∀ q, K.le q p → Type (max v u₂)} {D' : ∀ q (h : K.le q p), Sec.{v, u₂} L' q h → Prop}
  {M' : ∀ q (h : K.le q p) (x : Sec.{v, u₂} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u₂)}
  {E' : ∀ q (h : K.le q p) (x : Sec.{v, u₂} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u₂} (M' q h x d) s k → Prop}
  {φ : ∀ s (hs : K.le s p) (x : Sec.{v, u₁} L s hs), D s hs x → Sec.{v, u₂} L' s hs}
  {φD : ∀ s hs x d, D' s hs (φ s hs x d)}
  {ψ : ∀ s (hs : K.le s p) (x : Sec.{v, u₁} L s hs) (d : D s hs x) u (k : K.le u s)
    (y' : Sec.{v, u₂} (M' s hs (φ s hs x d) (φD s hs x d)) u k),
    E' s hs (φ s hs x d) (φD s hs x d) u k y' → Sec.{v, u₁} (M s hs x d) u k}
  {ψE : ∀ s hs x d u k y' e', E s hs x d u k (ψ s hs x d u k y' e')}
  {L₂ : ∀ q, K.le q p₂ → Type (max v u₁)} {D₂ : ∀ q (h : K.le q p₂), Sec.{v, u₁} L₂ q h → Prop}
  {M₂ : ∀ q (h : K.le q p₂) (x : Sec.{v, u₁} L₂ q h), D₂ q h x → ∀ s, K.le s q → Type (max v u₁)}
  {E₂ : ∀ q (h : K.le q p₂) (x : Sec.{v, u₁} L₂ q h) (d : D₂ q h x) s (k : K.le s q),
    Sec.{v, u₁} (M₂ q h x d) s k → Prop}
  {L₂' : ∀ q, K.le q p₂ → Type (max v u₂)} {D₂' : ∀ q (h : K.le q p₂), Sec.{v, u₂} L₂' q h → Prop}
  {M₂' : ∀ q (h : K.le q p₂) (x : Sec.{v, u₂} L₂' q h), D₂' q h x → ∀ s, K.le s q → Type (max v u₂)}
  {E₂' : ∀ q (h : K.le q p₂) (x : Sec.{v, u₂} L₂' q h) (d : D₂' q h x) s (k : K.le s q),
    Sec.{v, u₂} (M₂' q h x d) s k → Prop}
  {φ₂ : ∀ s (hs : K.le s p₂) (x : Sec.{v, u₁} L₂ s hs), D₂ s hs x → Sec.{v, u₂} L₂' s hs}
  {φD₂ : ∀ s hs x d, D₂' s hs (φ₂ s hs x d)}
  {ψ₂ : ∀ s (hs : K.le s p₂) (x : Sec.{v, u₁} L₂ s hs) (d : D₂ s hs x) u (k : K.le u s)
    (y' : Sec.{v, u₂} (M₂' s hs (φ₂ s hs x d) (φD₂ s hs x d)) u k),
    E₂' s hs (φ₂ s hs x d) (φD₂ s hs x d) u k y' → Sec.{v, u₁} (M₂ s hs x d) u k}
  {ψE₂ : ∀ s hs x d u k y' e', E₂ s hs x d u k (ψ₂ s hs x d u k y' e')}
  {RA : ShapeRel.{v, u₁} L L₂} {RB : PosRel.{v, u₁} M M₂} {RA' : ShapeRel.{v, u₂} L' L₂'}
  {RB' : PosRel.{v, u₂} M' M₂'}
  (hφ : ∀ s (hs : K.le s p) x d s₂ (hs₂ : K.le s₂ p₂) x₂ d₂ u (ku : K.le u s) (ku₂ : K.le u s₂),
    RA u (K.trans ku hs) (K.trans ku₂ hs₂) (rs x ku) (rs x₂ ku₂) →
    RA' u (K.trans ku hs) (K.trans ku₂ hs₂) (rs (φ s hs x d) ku) (rs (φ₂ s₂ hs₂ x₂ d₂) ku₂))
  (hψ : ∀ s (hs : K.le s p) x d s₂ (hs₂ : K.le s₂ p₂) x₂ d₂ u (ku : K.le u s) u₂ (ku₂ : K.le u₂ s₂) w
    (kw : K.le w u) (kw₂ : K.le w u₂) y' e' y₂' e₂',
    RA w (K.trans (K.trans kw ku) hs) (K.trans (K.trans kw₂ ku₂) hs₂) (rs x (K.trans kw ku))
      (rs x₂ (K.trans kw₂ ku₂)) →
    RB' s hs (φ s hs x d) (φD s hs x d) s₂ hs₂ (φ₂ s₂ hs₂ x₂ d₂) (φD₂ s₂ hs₂ x₂ d₂) w (K.trans kw ku)
      (K.trans kw₂ ku₂) (rs y' kw) (rs y₂' kw₂) →
    RB s hs x d s₂ hs₂ x₂ d₂ w (K.trans kw ku) (K.trans kw₂ ku₂) (rs (ψ s hs x d u ku y' e') kw)
      (rs (ψ₂ s₂ hs₂ x₂ d₂ u₂ ku₂ y₂' e₂') kw₂))

include hφ hψ

/-- **The images of two related trees are related**, when the maps of shapes preserve the relation of shapes
(`hφ`) and the maps of positions preserve the relation of positions at related shapes (`hψ`). -/
theorem NR_map : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) {s₂ : K.P} {hs₂ : K.le s₂ p₂}
    (τ₂ : Tr L₂ D₂ M₂ E₂ s₂ hs₂) (t : K.P) (kt : K.le t s) (kt₂ : K.le t s₂), NR RA RB τ τ₂ t kt kt₂ →
    NR RA' RB' (mapT φ φD ψ ψE τ) (mapT φ₂ φD₂ ψ₂ ψE₂ τ₂) t kt kt₂ := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f ih =>
    intro s₂ hs₂ τ₂
    induction τ₂ with
    | @sup s₂ hs₂ x₂ d₂ f₂ _ =>
      intro t kt kt₂ H
      refine Loc.mono (fun u ku G => ⟨hφ s hs x d s₂ hs₂ x₂ d₂ u _ _ (G u (K.refl u)).1, fun w kw =>
        ⟨fun y' y₂' e' e₂' r => ?_, fun y' y₂' e' e₂' r => ?_⟩⟩) (Loc.her H)
      · exact ih _ _ _ _ _ _ _ _ (((G u (K.refl u)).2 w kw).1 _ _ _ _
          (hψ s hs x d s₂ hs₂ x₂ d₂ u (K.trans ku kt) w (K.trans kw (K.trans ku kt₂)) w kw (K.refl w) y' e' y₂'
            e₂' (G w kw).1 r))
      · exact ih _ _ _ _ _ _ _ _ (((G u (K.refl u)).2 w kw).2 _ _ _ _
          (hψ s hs x d s₂ hs₂ x₂ d₂ w (K.trans kw (K.trans ku kt)) u (K.trans ku kt₂) w (K.refl w) kw y' e' y₂'
            e₂' (G w kw).1 r))
    | @gn s₂ hs₂ C₂ c₂ ih₂ =>
      exact fun t kt kt₂ H => Loc.mono (fun u ku G m₂ => ih₂ u _ m₂ u _ _ (G m₂)) H
  | @gn s hs C c ih =>
    intro s₂ hs₂ τ₂ t kt kt₂ H
    cases τ₂ with
    | sup x₂ d₂ f₂ => exact Loc.mono (fun u ku G m => ih u _ m (.sup x₂ d₂ f₂) u _ _ (G m)) H
    | gn C₂ c₂ =>
      exact Loc.mono (fun u ku G w kw =>
        ⟨fun m m₂ => ih _ _ m _ _ _ _ ((G w kw).1 m m₂), fun m m₂ => ih _ _ m _ _ _ _ ((G w kw).2 m m₂)⟩) H

/-- **The images of two related sections of trees are related.** -/
theorem SR_map {q : K.P} {h : K.le q p} {h₂ : K.le q p₂} {z : Sec.{v, u₁} (Tr L D M E) q h}
    {z₂ : Sec.{v, u₁} (Tr L₂ D₂ M₂ E₂) q h₂} (H : SR RA RB q h h₂ z z₂) :
    SR RA' RB' q h h₂ (mapS φ φD ψ ψE z) (mapS φ₂ φD₂ ψ₂ ψE₂ z₂) :=
  Loc.mono (fun _ _ G t kt => ⟨NR_map hφ hψ _ _ t _ _ (G t kt).1, NR_map hφ hψ _ _ t _ _ (G t kt).2⟩) H

end Rel

/-! ## Elements -/

section El

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u₁)} {D : ∀ q (h : K.le q p), Sec.{v, u₁} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u₁} L q h), D q h x → ∀ s, K.le s q → Type (max v u₁)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u₁} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u₁} (M q h x d) s k → Prop}
  {L' : ∀ q, K.le q p → Type (max v u₂)} {D' : ∀ q (h : K.le q p), Sec.{v, u₂} L' q h → Prop}
  {M' : ∀ q (h : K.le q p) (x : Sec.{v, u₂} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u₂)}
  {E' : ∀ q (h : K.le q p) (x : Sec.{v, u₂} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u₂} (M' q h x d) s k → Prop}
  {φ : ∀ s (hs : K.le s p) (x : Sec.{v, u₁} L s hs), D s hs x → Sec.{v, u₂} L' s hs}
  {φD : ∀ s hs x d, D' s hs (φ s hs x d)}
  {ψ : ∀ s (hs : K.le s p) (x : Sec.{v, u₁} L s hs) (d : D s hs x) u (k : K.le u s)
    (y' : Sec.{v, u₂} (M' s hs (φ s hs x d) (φD s hs x d)) u k),
    E' s hs (φ s hs x d) (φD s hs x d) u k y' → Sec.{v, u₁} (M s hs x d) u k}
  {ψE : ∀ s hs x d u k y' e', E s hs x d u k (ψ s hs x d u k y' e')}
  {RA : ShapeRel.{v, u₁} L L} {RB : PosRel.{v, u₁} M M} {RA' : ShapeRel.{v, u₂} L' L'}
  {RB' : PosRel.{v, u₂} M' M'}
  (hφ : ∀ s (hs : K.le s p) x d s₂ (hs₂ : K.le s₂ p) x₂ d₂ u (ku : K.le u s) (ku₂ : K.le u s₂),
    RA u (K.trans ku hs) (K.trans ku₂ hs₂) (rs x ku) (rs x₂ ku₂) →
    RA' u (K.trans ku hs) (K.trans ku₂ hs₂) (rs (φ s hs x d) ku) (rs (φ s₂ hs₂ x₂ d₂) ku₂))
  (hψ : ∀ s (hs : K.le s p) x d s₂ (hs₂ : K.le s₂ p) x₂ d₂ u (ku : K.le u s) u₂ (ku₂ : K.le u₂ s₂) w
    (kw : K.le w u) (kw₂ : K.le w u₂) y' e' y₂' e₂',
    RA w (K.trans (K.trans kw ku) hs) (K.trans (K.trans kw₂ ku₂) hs₂) (rs x (K.trans kw ku))
      (rs x₂ (K.trans kw₂ ku₂)) →
    RB' s hs (φ s hs x d) (φD s hs x d) s₂ hs₂ (φ s₂ hs₂ x₂ d₂) (φD s₂ hs₂ x₂ d₂) w (K.trans kw ku)
      (K.trans kw₂ ku₂) (rs y' kw) (rs y₂' kw₂) →
    RB s hs x d s₂ hs₂ x₂ d₂ w (K.trans kw ku) (K.trans kw₂ ku₂) (rs (ψ s hs x d u ku y' e') kw)
      (rs (ψ s₂ hs₂ x₂ d₂ u₂ ku₂ y₂' e₂') kw₂))
  (hr : ∀ s (hs : K.le s p) x (_ : D s hs x) w (kw : K.le w s),
    RA w (K.trans kw hs) (K.trans kw hs) (rs x kw) (rs x kw))

include hφ hψ hr

/-- **The image of an element among the trees is an element**, when moreover the restrictions of a shape of the
domain are related to themselves (`hr`). -/
theorem elN_map : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs), elN RA RB τ →
    elN RA' RB' (mapT φ φD ψ ψE τ) := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f ih =>
    intro hτ
    exact ⟨fun u k y' e' => ih u k _ _ (hτ.1 u k _ _), fun u ku w kw y' y'' e' e'' r =>
      NR_map hφ hψ _ _ w kw (K.refl w) (hτ.2 u ku w kw _ _ _ _
        (hψ s hs x d s hs x d u ku w (K.trans kw ku) w kw (K.refl w) y' e' y'' e''
          (hr s hs x d w (K.trans kw ku)) r))⟩
  | @gn s hs C c ih =>
    intro hτ
    exact ⟨fun u k m => ih u k m (hτ.1 u k m), fun u ku w kw m m' =>
      NR_map hφ hψ _ _ w kw (K.refl w) (hτ.2 u ku w kw m m')⟩

/-- **The image of an element among the sections of trees is an element.** -/
theorem elS_map {q : K.P} {h : K.le q p} {z : Sec.{v, u₁} (Tr L D M E) q h} (hz : elS RA RB q h z) :
    elS RA' RB' q h (mapS φ φD ψ ψE z) :=
  fun s k => ⟨elN_map hφ hψ hr _ (hz s k).1, fun t kt => NR_map hφ hψ _ _ t kt (K.refl t) ((hz s k).2 t kt)⟩

end El

/-! ## Well-indexed trees -/

section Idx

open Cd

variable {Bs : Base.{v, u₁} K} [Base.Strict Bs] {Bs' : Base.{v, u₂} K} [Base.Strict Bs']
  {p : K.P} {L : ∀ q, K.le q p → Type (max v u₁)} {D : ∀ q (h : K.le q p), Sec.{v, u₁} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u₁} L q h), D q h x → ∀ s, K.le s q → Type (max v u₁)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u₁} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u₁} (M q h x d) s k → Prop}
  {L' : ∀ q, K.le q p → Type (max v u₂)} {D' : ∀ q (h : K.le q p), Sec.{v, u₂} L' q h → Prop}
  {M' : ∀ q (h : K.le q p) (x : Sec.{v, u₂} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u₂)}
  {E' : ∀ q (h : K.le q p) (x : Sec.{v, u₂} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u₂} (M' q h x d) s k → Prop}
  {φ : ∀ s (hs : K.le s p) (x : Sec.{v, u₁} L s hs), D s hs x → Sec.{v, u₂} L' s hs}
  {φD : ∀ s hs x d, D' s hs (φ s hs x d)}
  {ψ : ∀ s (hs : K.le s p) (x : Sec.{v, u₁} L s hs) (d : D s hs x) u (k : K.le u s)
    (y' : Sec.{v, u₂} (M' s hs (φ s hs x d) (φD s hs x d)) u k),
    E' s hs (φ s hs x d) (φD s hs x d) u k y' → Sec.{v, u₁} (M s hs x d) u k}
  {ψE : ∀ s hs x d u k y' e', E s hs x d u k (ψ s hs x d u k y' e')}
  {LI : ∀ q, K.le q p → Type (max v u₁)} {LI' : ∀ q, K.le q p → Type (max v u₂)}
  {ι : Cd Bs p LI} {a : Cd Bs p L}
  {b : ∀ q (h : K.le q p) (x : Sec.{v, u₁} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  {ι' : Cd Bs' p LI'} {a' : Cd Bs' p L'}
  {b' : ∀ q (h : K.le q p) (x : Sec.{v, u₂} L' q h) (d : D' q h x), Cd Bs' q (M' q h x d)}
  {X : WIdx ι a b E} {X' : WIdx ι' a' b' E'}
  {J : ∀ t (k : K.le t p), Sec.{v, u₁} LI t k → Sec.{v, u₂} LI' t k → Prop}
  (Jm : ∀ t (k : K.le t p) j j', J t k j j' → ∀ u (ku : K.le u t), J u (K.trans ku k) (rs j ku) (rs j' ku))
  (hout : ∀ s (hs : K.le s p) x d u (ku : K.le u s) j j',
    rel ι ι u (K.trans ku hs) (K.trans ku hs) (rs (X.out s hs x d) ku) j → J u (K.trans ku hs) j j' →
    rel ι' ι' u (K.trans ku hs) (K.trans ku hs) (rs (X'.out s hs (φ s hs x d) (φD s hs x d)) ku) j')
  (hinp : ∀ s (hs : K.le s p) x d u (ku : K.le u s) y' e',
    J u (K.trans ku hs) (X.inp s hs x d u ku (ψ s hs x d u ku y' e') (ψE s hs x d u ku y' e'))
      (X'.inp s hs (φ s hs x d) (φD s hs x d) u ku y' e'))

include Jm hout hinp

/-- **The image of a well-indexed tree is well-indexed at every corresponding index**, for a correspondence `J` of
the indices that is stable under restriction (`Jm`), at which the output indices of the image of a shape are those
of the shape (`hout`), and which holds at the input indices of a position and of its image (`hinp`). -/
theorem WIat_map : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) (t : K.P) (kt : K.le t s)
    (j : Sec.{v, u₁} LI t (K.trans kt hs)) (j' : Sec.{v, u₂} LI' t (K.trans kt hs)), J t (K.trans kt hs) j j' →
    WIat X τ t kt j → WIat X' (mapT φ φD ψ ψE τ) t kt j' := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f ih =>
    intro t kt j j' Jj H
    exact Loc.mono (fun u ku G => ⟨hout s hs x d u (K.trans ku kt) (rs j ku) (rs j' ku) G.1 (Jm t _ j j' Jj u ku),
      fun y' e' => ih u _ _ _ u (K.refl u) _ _ (hinp s hs x d u (K.trans ku kt) y' e') (G.2 _ _)⟩) H
  | @gn s hs C c ih =>
    intro t kt j j' Jj H
    exact Loc.mono (fun u ku G m => ih u _ m u (K.refl u) (rs j ku) (rs j' ku) (Jm t _ j j' Jj u ku) (G m)) H

/-- **The image of a well-indexed section of trees is well-indexed at every corresponding index.** -/
theorem WIS_map {q : K.P} {h : K.le q p} {z : Sec.{v, u₁} (Tr L D M E) q h} {j : Sec.{v, u₁} LI q h}
    {j' : Sec.{v, u₂} LI' q h} (Jj : J q h j j') (H : WIS X z j) : WIS X' (mapS φ φD ψ ψE z) j' :=
  fun s k => WIat_map Jm hout hinp (z s k) s (K.refl s) (rs j k) (rs j' k) (Jm q h j j' Jj s k) (H s k)

end Idx

/-! ## The composite of two maps in opposite directions -/

section Round

variable {p p₂ : K.P} {L : ∀ q, K.le q p → Type (max v u₁)} {D : ∀ q (h : K.le q p), Sec.{v, u₁} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u₁} L q h), D q h x → ∀ s, K.le s q → Type (max v u₁)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u₁} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u₁} (M q h x d) s k → Prop}
  {L' : ∀ q, K.le q p → Type (max v u₂)} {D' : ∀ q (h : K.le q p), Sec.{v, u₂} L' q h → Prop}
  {M' : ∀ q (h : K.le q p) (x : Sec.{v, u₂} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u₂)}
  {E' : ∀ q (h : K.le q p) (x : Sec.{v, u₂} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u₂} (M' q h x d) s k → Prop}
  {φ : ∀ s (hs : K.le s p) (x : Sec.{v, u₁} L s hs), D s hs x → Sec.{v, u₂} L' s hs}
  {φD : ∀ s hs x d, D' s hs (φ s hs x d)}
  {ψ : ∀ s (hs : K.le s p) (x : Sec.{v, u₁} L s hs) (d : D s hs x) u (k : K.le u s)
    (y' : Sec.{v, u₂} (M' s hs (φ s hs x d) (φD s hs x d)) u k),
    E' s hs (φ s hs x d) (φD s hs x d) u k y' → Sec.{v, u₁} (M s hs x d) u k}
  {ψE : ∀ s hs x d u k y' e', E s hs x d u k (ψ s hs x d u k y' e')}
  {χ : ∀ s (hs : K.le s p) (x' : Sec.{v, u₂} L' s hs), D' s hs x' → Sec.{v, u₁} L s hs}
  {χD : ∀ s hs x' d', D s hs (χ s hs x' d')}
  {ω : ∀ s (hs : K.le s p) (x' : Sec.{v, u₂} L' s hs) (d' : D' s hs x') u (k : K.le u s)
    (y : Sec.{v, u₁} (M s hs (χ s hs x' d') (χD s hs x' d')) u k),
    E s hs (χ s hs x' d') (χD s hs x' d') u k y → Sec.{v, u₂} (M' s hs x' d') u k}
  {ωE : ∀ s hs x' d' u k y e, E' s hs x' d' u k (ω s hs x' d' u k y e)}
  {L₂ : ∀ q, K.le q p₂ → Type (max v u₁)} {D₂ : ∀ q (h : K.le q p₂), Sec.{v, u₁} L₂ q h → Prop}
  {M₂ : ∀ q (h : K.le q p₂) (x : Sec.{v, u₁} L₂ q h), D₂ q h x → ∀ s, K.le s q → Type (max v u₁)}
  {E₂ : ∀ q (h : K.le q p₂) (x : Sec.{v, u₁} L₂ q h) (d : D₂ q h x) s (k : K.le s q),
    Sec.{v, u₁} (M₂ q h x d) s k → Prop}
  {RA : ShapeRel.{v, u₁} L L₂} {RB : PosRel.{v, u₁} M M₂}
  (hA : ∀ s (hs : K.le s p) x d s₂ (hs₂ : K.le s₂ p₂) (x₂ : Sec.{v, u₁} L₂ s₂ hs₂) u (ku : K.le u s)
    (ku₂ : K.le u s₂), RA u (K.trans ku hs) (K.trans ku₂ hs₂) (rs x ku) (rs x₂ ku₂) →
    RA u (K.trans ku hs) (K.trans ku₂ hs₂) (rs (χ s hs (φ s hs x d) (φD s hs x d)) ku) (rs x₂ ku₂))
  (hB : ∀ s (hs : K.le s p) x d s₂ (hs₂ : K.le s₂ p₂) x₂ d₂ u (ku : K.le u s) u₂ (ku₂ : K.le u₂ s₂) w
    (kw : K.le w u) (kw₂ : K.le w u₂) y e (y₂ : Sec.{v, u₁} (M₂ s₂ hs₂ x₂ d₂) u₂ ku₂),
    RA w (K.trans (K.trans kw ku) hs) (K.trans (K.trans kw₂ ku₂) hs₂) (rs x (K.trans kw ku))
      (rs x₂ (K.trans kw₂ ku₂)) →
    RB s hs (χ s hs (φ s hs x d) (φD s hs x d)) (χD s hs (φ s hs x d) (φD s hs x d)) s₂ hs₂ x₂ d₂ w
      (K.trans kw ku) (K.trans kw₂ ku₂) (rs y kw) (rs y₂ kw₂) →
    RB s hs x d s₂ hs₂ x₂ d₂ w (K.trans kw ku) (K.trans kw₂ ku₂)
      (rs (ψ s hs x d u ku (ω s hs (φ s hs x d) (φD s hs x d) u ku y e)
        (ωE s hs (φ s hs x d) (φD s hs x d) u ku y e)) kw) (rs y₂ kw₂))

include hA hB

/-- **The image of the image of a tree is related to every tree the tree is related to**, when the composite of
the maps of shapes is related to every shape its argument is related to (`hA`), and likewise the composite of the
maps of positions (`hB`). -/
theorem NR_round : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) {s₂ : K.P} {hs₂ : K.le s₂ p₂}
    (τ₂ : Tr L₂ D₂ M₂ E₂ s₂ hs₂) (t : K.P) (kt : K.le t s) (kt₂ : K.le t s₂), NR RA RB τ τ₂ t kt kt₂ →
    NR RA RB (mapT χ χD ω ωE (mapT φ φD ψ ψE τ)) τ₂ t kt kt₂ := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f ih =>
    intro s₂ hs₂ τ₂
    induction τ₂ with
    | @sup s₂ hs₂ x₂ d₂ f₂ _ =>
      intro t kt kt₂ H
      refine Loc.mono (fun u ku G => ⟨hA s hs x d s₂ hs₂ x₂ u _ _ (G u (K.refl u)).1, fun w kw =>
        ⟨fun y y₂ e e₂ r => ?_, fun y y₂ e e₂ r => ?_⟩⟩) (Loc.her H)
      · exact ih _ _ _ _ _ _ _ _ (((G u (K.refl u)).2 w kw).1 _ _ _ _
          (hB s hs x d s₂ hs₂ x₂ d₂ u (K.trans ku kt) w (K.trans kw (K.trans ku kt₂)) w kw (K.refl w) y e y₂
            (G w kw).1 r))
      · exact ih _ _ _ _ _ _ _ _ (((G u (K.refl u)).2 w kw).2 _ _ _ _
          (hB s hs x d s₂ hs₂ x₂ d₂ w (K.trans kw (K.trans ku kt)) u (K.trans ku kt₂) w (K.refl w) kw y e y₂
            (G w kw).1 r))
    | @gn s₂ hs₂ C₂ c₂ ih₂ =>
      exact fun t kt kt₂ H => Loc.mono (fun u ku G m₂ => ih₂ u _ m₂ u _ _ (G m₂)) H
  | @gn s hs C c ih =>
    intro s₂ hs₂ τ₂ t kt kt₂ H
    cases τ₂ with
    | sup x₂ d₂ f₂ => exact Loc.mono (fun u ku G m => ih u _ m (.sup x₂ d₂ f₂) u _ _ (G m)) H
    | gn C₂ c₂ =>
      exact Loc.mono (fun u ku G w kw =>
        ⟨fun m m₂ => ih _ _ m _ _ _ _ ((G w kw).1 m m₂), fun m m₂ => ih _ _ m _ _ _ _ ((G w kw).2 m m₂)⟩) H

/-- **The image of the image of a section of trees is related to every section the section is related to.** -/
theorem SR_round {q : K.P} {h : K.le q p} {h₂ : K.le q p₂} {z : Sec.{v, u₁} (Tr L D M E) q h}
    {z₂ : Sec.{v, u₁} (Tr L₂ D₂ M₂ E₂) q h₂} (H : SR RA RB q h h₂ z z₂) :
    SR RA RB q h h₂ (mapS χ χD ω ωE (mapS φ φD ψ ψE z)) z₂ :=
  Loc.mono (fun _ _ G t kt => ⟨NR_round hA hB _ _ t _ _ (G t kt).1, NR_round hA hB _ _ t _ _ (G t kt).2⟩) H

end Round

end MapTree

end SheafModel
