/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Basic

/-!
# Local elements: the free algebra for gluing

Let `K` be a preorder with a topology and `L` a family of local values over a stage `p`, with a relation `Q` of raw
elements. A quotient, a constant family, a binary sum formed stagewise are not sheaves: a family of elements over a
cover that is compatible only up to `Q` has no amalgamation in `L`. The remedy is the free algebra for gluing: a
local element is a raw element, or the gluing of local elements over a cover that is part of the data. No cover is
chosen from a proof.

* `LE L q h`: the local elements at the stage `q`, trees with raw elements at the leaves and covers at the nodes.
* `NR Q τ τ' t kt kt'`: the relation of two trees at a stage `t` below the stages of both, by recursion on the
  first tree and then on the second. Every clause is a property that holds on a cover, so the relation is stable
  under restriction and has local character (`NR_mono`, `NR_loc`); it is symmetric by the form of the clauses
  (`NR_symm`) and it composes (`NR_trans`), for all trees and an arbitrary `Q`.
* `SR Q z z' q`: the relation of two sections of trees: on a cover, the trees at a stage and at a later stage are
  related, in both directions (`SR_mono`, `SR_loc`, `SR_symm`, `SR_trans`).
* `elN`, `elS`: the elements, hereditarily compatible trees and sections; `LE.pure`: the unit.
* `glS`: the amalgamation of a compatible family of elements over a cover; it needs no amalgamation in `L`
  (`glS_el`, `glS_spec`).
* `LE.map`, `LE.mapEl`: the action of a map of raw elements, and of a map defined on the elements only.
* `Target`, `ElimMap`, `foldN`, `foldS`: the elimination into a sheaf, given by an amalgamation
  (`foldS_el`, `foldS_resp`, `foldS_pure`, `foldS_res`).
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-- A property that holds on a cover of `q`, for every witness of a given cover, holds on a cover of `q`. -/
theorem Loc.of_cover_all {q : K.P} {G : ∀ s, K.le s q → Prop} (C : Cover K q)
    (X : Loc q (fun u ku => C.C u ku → G u ku)) : Loc q G :=
  Loc.of_cover C fun s k m => Loc.mono (fun t kt g => g (C.mono s t k kt m)) (Loc.res X s k)

/-! ## Local elements -/

/-- Local elements: a raw element, or the gluing of local elements over a cover. -/
inductive LE {p : K.P} (L : ∀ q, K.le q p → Type (max v u)) : (q : K.P) → K.le q p → Type (max v u) where
  /-- A raw element. -/
  | ret {q : K.P} {h : K.le q p} (x : Sec.{v, u} L q h) : LE L q h
  /-- The gluing of a family of local elements over a cover. -/
  | gn {q : K.P} {h : K.le q p} (C : Cover K q) (c : ∀ s (k : K.le s q), C.C s k → LE L s (K.trans k h)) :
      LE L q h

namespace LE

/-! ## The relation of local elements -/

section Rel

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}

/-- The relation of a raw element with a tree: with a raw element, the relation `Q` on a cover; with a gluing, the
relation with every component, on a cover. -/
def NRret (Q : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L t k → Sec.{v, u} L' t k' → Prop)
    {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) :
    {s' : K.P} → {hs' : K.le s' p'} → LE.{v, u} L' s' hs' → (t : K.P) → K.le t s → K.le t s' → Prop
  | _, _, .ret x', t, kt, kt' =>
      Loc t (fun u ku => Q u _ _ (rs x (K.trans ku kt)) (rs x' (K.trans ku kt')))
  | _, _, .gn C' c', t, kt, kt' => Loc t (fun u ku => ∀ m' : C'.C u (K.trans ku kt'),
      NRret Q x (c' u (K.trans ku kt') m') u (K.trans ku kt) (K.refl u))

/-- The relation of a gluing with a tree, from the relations of its components. With a raw element, every component
is related to it. With a gluing, the components at a stage and at a later stage are related, in both directions. -/
def NRgn {s : K.P} (C : Cover K s)
    (rc : ∀ u (k : K.le u s), C.C u k → {s' : K.P} → {hs' : K.le s' p'} → LE.{v, u} L' s' hs' → (t : K.P) →
      K.le t u → K.le t s' → Prop) :
    {s' : K.P} → {hs' : K.le s' p'} → LE.{v, u} L' s' hs' → (t : K.P) → K.le t s → K.le t s' → Prop
  | _, _, .ret x', t, kt, kt' => Loc t (fun u ku => ∀ m : C.C u (K.trans ku kt),
      rc u (K.trans ku kt) m (.ret x') u (K.refl u) (K.trans ku kt'))
  | _, _, .gn C' c', t, kt, kt' => Loc t (fun u ku => ∀ w (kw : K.le w u),
      (∀ (m : C.C u (K.trans ku kt)) (m' : C'.C w (K.trans kw (K.trans ku kt'))),
        rc u (K.trans ku kt) m (c' w _ m') w kw (K.refl w)) ∧
      (∀ (m : C.C w (K.trans kw (K.trans ku kt))) (m' : C'.C u (K.trans ku kt')),
        rc w (K.trans kw (K.trans ku kt)) m (c' u _ m') w (K.refl w) kw))

/-- The relation of two trees at a stage `t` below the stages of both, by recursion on the first tree and then on
the second. -/
def NR (Q : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L t k → Sec.{v, u} L' t k' → Prop) :
    {s : K.P} → {hs : K.le s p} → LE.{v, u} L s hs → {s' : K.P} → {hs' : K.le s' p'} → LE.{v, u} L' s' hs' →
    (t : K.P) → K.le t s → K.le t s' → Prop
  | _, _, .ret x => NRret Q x
  | _, _, .gn C c => NRgn C (fun u k m {_ _} τ' => NR Q (c u k m) τ')

/-- The relation of two sections of trees: on a cover, the trees at a stage and at a later stage are related, in
both directions. -/
def SR (Q : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L t k → Sec.{v, u} L' t k' → Prop)
    {q : K.P} {h : K.le q p} {h' : K.le q p'} (z : Sec.{v, u} (LE.{v, u} L) q h)
    (z' : Sec.{v, u} (LE.{v, u} L') q h') : Prop :=
  Loc q (fun s k => ∀ t (kt : K.le t s),
    NR Q (z s k) (z' t (K.trans kt k)) t kt (K.refl t) ∧ NR Q (z t (K.trans kt k)) (z' s k) t (K.refl t) kt)

variable {Q : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L t k → Sec.{v, u} L' t k' → Prop}

/-- The relation of trees is stable under restriction. -/
theorem NR_mono {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) {s' : K.P} {hs' : K.le s' p'}
    (τ' : LE.{v, u} L' s' hs') {t : K.P} {kt : K.le t s} {kt' : K.le t s'} (H : NR Q τ τ' t kt kt')
    (u : K.P) (ku : K.le u t) : NR Q τ τ' u (K.trans ku kt) (K.trans ku kt') := by
  cases τ with
  | ret x =>
    cases τ' with
    | ret x' => exact Loc.res H u ku
    | gn C' c' => exact Loc.res H u ku
  | gn C c =>
    cases τ' with
    | ret x' => exact Loc.res H u ku
    | gn C' c' => exact Loc.res H u ku

/-- The relation of trees has local character. -/
theorem NR_loc {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) {s' : K.P} {hs' : K.le s' p'}
    (τ' : LE.{v, u} L' s' hs') {t : K.P} {kt : K.le t s} {kt' : K.le t s'}
    (H : Loc t (fun u ku => NR Q τ τ' u (K.trans ku kt) (K.trans ku kt'))) : NR Q τ τ' t kt kt' := by
  cases τ with
  | ret x =>
    cases τ' with
    | ret x' => exact Loc.join H
    | gn C' c' => exact Loc.join H
  | gn C c =>
    cases τ' with
    | ret x' => exact Loc.join H
    | gn C' c' => exact Loc.join H

/-- The relation of sections is stable under restriction. -/
theorem SR_mono {q : K.P} {h : K.le q p} {h' : K.le q p'} {z : Sec.{v, u} (LE.{v, u} L) q h}
    {z' : Sec.{v, u} (LE.{v, u} L') q h'} (H : SR Q z z') (s : K.P) (k : K.le s q) :
    SR Q (rs z k) (rs z' k) :=
  Loc.res H s k

/-- The relation of sections has local character. -/
theorem SR_loc {q : K.P} {h : K.le q p} {h' : K.le q p'} {z : Sec.{v, u} (LE.{v, u} L) q h}
    {z' : Sec.{v, u} (LE.{v, u} L') q h'} (H : Loc q (fun _ k => SR Q (rs z k) (rs z' k))) : SR Q z z' :=
  Loc.join H

/-- The relation of trees for a larger relation of raw elements. -/
theorem NR_mono_rel {Q' : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L t k → Sec.{v, u} L' t k' → Prop}
    (HQ : ∀ t k k' x y, Q t k k' x y → Q' t k k' x y) {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) :
    ∀ {s' : K.P} {hs' : K.le s' p'} (τ' : LE.{v, u} L' s' hs') (t : K.P) (kt : K.le t s) (kt' : K.le t s'),
      NR Q τ τ' t kt kt' → NR Q' τ τ' t kt kt' := by
  induction τ with
  | ret x =>
    intro s' hs' τ'
    induction τ' with
    | ret x' => exact fun t kt kt' H => Loc.mono (fun u ku G => HQ _ _ _ _ _ G) H
    | gn C' c' ih => exact fun t kt kt' H => Loc.mono (fun u ku G m' => ih u _ m' u _ _ (G m')) H
  | gn C c ih =>
    intro s' hs' τ'
    cases τ' with
    | ret x' => exact fun t kt kt' H => Loc.mono (fun u ku G m => ih u _ m (.ret x') u _ _ (G m)) H
    | gn C' c' =>
      exact fun t kt kt' H => Loc.mono (fun u ku G w kw =>
        ⟨fun m m' => ih _ _ m _ _ _ _ ((G w kw).1 m m'), fun m m' => ih _ _ m _ _ _ _ ((G w kw).2 m m')⟩) H

/-- Symmetry of the relation of trees, one direction. -/
theorem NR_symm_mp {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) :
    ∀ {s' : K.P} {hs' : K.le s' p'} (τ' : LE.{v, u} L' s' hs') (t : K.P) (kt : K.le t s) (kt' : K.le t s'),
      NR Q τ τ' t kt kt' → NR (fun t k' k y x => Q t k k' x y) τ' τ t kt' kt := by
  induction τ with
  | ret x =>
    intro s' hs' τ'
    induction τ' with
    | ret x' => exact fun t kt kt' H => H
    | gn C' c' ih => exact fun t kt kt' H => Loc.mono (fun u ku G m' => ih u _ m' u _ _ (G m')) H
  | gn C c ih =>
    intro s' hs' τ'
    cases τ' with
    | ret x' => exact fun t kt kt' H => Loc.mono (fun u ku G m => ih u _ m (.ret x') u _ _ (G m)) H
    | gn C' c' =>
      exact fun t kt kt' H => Loc.mono (fun u ku G w kw =>
        ⟨fun m' m => ih _ _ m _ _ _ _ ((G w kw).2 m m'), fun m' m => ih _ _ m _ _ _ _ ((G w kw).1 m m')⟩) H

end Rel

section Symm

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {Q : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L t k → Sec.{v, u} L' t k' → Prop}

/-- The relation of trees is symmetric, by the form of its clauses. -/
theorem NR_symm {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) {s' : K.P} {hs' : K.le s' p'}
    (τ' : LE.{v, u} L' s' hs') (t : K.P) (kt : K.le t s) (kt' : K.le t s') :
    NR Q τ τ' t kt kt' ↔ NR (fun t k' k y x => Q t k k' x y) τ' τ t kt' kt :=
  ⟨NR_symm_mp τ τ' t kt kt', NR_symm_mp (Q := fun t k' k y x => Q t k k' x y) τ' τ t kt' kt⟩

/-- The relation of sections is symmetric. -/
theorem SR_symm {q : K.P} {h : K.le q p} {h' : K.le q p'} (z : Sec.{v, u} (LE.{v, u} L) q h)
    (z' : Sec.{v, u} (LE.{v, u} L') q h') : SR Q z z' ↔ SR (fun t k' k y x => Q t k k' x y) z' z :=
  ⟨Loc.mono fun _ _ G t kt => ⟨(NR_symm _ _ _ _ _).1 (G t kt).2, (NR_symm _ _ _ _ _).1 (G t kt).1⟩,
    Loc.mono fun _ _ G t kt => ⟨(NR_symm _ _ _ _ _).2 (G t kt).2, (NR_symm _ _ _ _ _).2 (G t kt).1⟩⟩

end Symm

/-! ## Composition -/

section Trans

variable {p₁ p₂ p₃ : K.P} {L₁ : ∀ q, K.le q p₁ → Type (max v u)} {L₂ : ∀ q, K.le q p₂ → Type (max v u)}
  {L₃ : ∀ q, K.le q p₃ → Type (max v u)}
  {Q₁₂ : ∀ t (k : K.le t p₁) (k' : K.le t p₂), Sec.{v, u} L₁ t k → Sec.{v, u} L₂ t k' → Prop}
  {Q₂₃ : ∀ t (k : K.le t p₂) (k' : K.le t p₃), Sec.{v, u} L₂ t k → Sec.{v, u} L₃ t k' → Prop}
  {Q₁₃ : ∀ t (k : K.le t p₁) (k' : K.le t p₃), Sec.{v, u} L₁ t k → Sec.{v, u} L₃ t k' → Prop}

/-- Composition of the relations of trees, for relations of raw elements that compose under a side condition `E`
of the stage that is stable under restriction. The middle tree may be a gluing: its cover is dense, so the
conclusion holds on a cover, and then by local character. -/
theorem NR_trans_of {E : ∀ t, K.le t p₁ → K.le t p₂ → K.le t p₃ → Prop}
    (hE : ∀ t k k' k'', E t k k' k'' → ∀ u (ku : K.le u t), E u (K.trans ku k) (K.trans ku k') (K.trans ku k''))
    (H : ∀ t k k' k'' x y z, E t k k' k'' → Q₁₂ t k k' x y → Q₂₃ t k' k'' y z → Q₁₃ t k k'' x z)
    {s₂ : K.P} {hs₂ : K.le s₂ p₂} (τ₂ : LE.{v, u} L₂ s₂ hs₂) :
    ∀ {s₁ : K.P} {hs₁ : K.le s₁ p₁} (τ₁ : LE.{v, u} L₁ s₁ hs₁) {s₃ : K.P} {hs₃ : K.le s₃ p₃}
      (τ₃ : LE.{v, u} L₃ s₃ hs₃) (t : K.P) (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃),
      E t (K.trans k₁ hs₁) (K.trans k₂ hs₂) (K.trans k₃ hs₃) →
      NR Q₁₂ τ₁ τ₂ t k₁ k₂ → NR Q₂₃ τ₂ τ₃ t k₂ k₃ → NR Q₁₃ τ₁ τ₃ t k₁ k₃ := by
  induction τ₂ with
  | ret y =>
    intro s₁ hs₁ τ₁
    induction τ₁ with
    | ret x =>
      intro s₃ hs₃ τ₃
      induction τ₃ with
      | ret z =>
        exact fun t k₁ k₂ k₃ e A B =>
          Loc.mono (fun u ku G => H u _ _ _ _ _ _ (hE _ _ _ _ e u ku) G.1 G.2) (Loc.and A B)
      | gn C₃ c₃ ih =>
        exact fun t k₁ k₂ k₃ e A B => Loc.mono (fun u ku G m₃ =>
          ih u _ m₃ u _ _ _ (hE _ _ _ _ e u ku) (NR_mono (.ret _) (.ret _) A u ku) (G m₃)) B
    | gn C₁ c₁ ih₁ =>
      intro s₃ hs₃ τ₃
      cases τ₃ with
      | ret z =>
        exact fun t k₁ k₂ k₃ e A B => Loc.mono (fun u ku G m₁ =>
          ih₁ u _ m₁ (.ret z) u _ _ _ (hE _ _ _ _ e u ku) (G m₁) (NR_mono (.ret _) (.ret _) B u ku)) A
      | gn C₃ c₃ =>
        exact fun t k₁ k₂ k₃ e A B => Loc.mono (fun u ku G w kw =>
          ⟨fun m₁ m₃ => ih₁ u _ m₁ (c₃ w _ m₃) w _ _ _ (hE _ _ _ _ e w (K.trans kw ku))
              (NR_mono _ (.ret _) ((G u (K.refl u)).1 m₁) w kw) ((G w kw).2 m₃),
            fun m₁ m₃ => ih₁ w _ m₁ (c₃ u _ m₃) w _ _ _ (hE _ _ _ _ e w (K.trans kw ku))
              ((G w kw).1 m₁) (NR_mono (.ret _) _ ((G u (K.refl u)).2 m₃) w kw)⟩) (Loc.her (Loc.and A B))
  | gn C₂ c₂ ih =>
    intro s₁ hs₁ τ₁ s₃ hs₃ τ₃
    cases τ₁ with
    | ret x =>
      cases τ₃ with
      | ret z =>
        exact fun t k₁ k₂ k₃ e A B => NR_loc (.ret _) (.ret _) (Loc.of_cover_all (Cover.res k₂ C₂)
          (Loc.mono (fun u ku G m₂ => ih u _ m₂ (.ret x) (.ret z) u _ _ _ (hE _ _ _ _ e u ku) (G.1 m₂) (G.2 m₂))
            (Loc.and A B)))
      | gn C₃ c₃ =>
        exact fun t k₁ k₂ k₃ e A B => Loc.mono (fun u ku G m₃ =>
          NR_loc (.ret _) _ (Loc.of_cover_all (Cover.res (K.trans ku k₂) C₂) (Loc.unit fun w kw m₂ =>
            ih w _ m₂ (.ret x) (c₃ u _ m₃) w _ _ _ (hE _ _ _ _ e w (K.trans kw ku)) ((G w kw).1 m₂)
              ((((G u (K.refl u)).2 w kw).2 m₂ m₃))))) (Loc.her (Loc.and A B))
    | gn C₁ c₁ =>
      cases τ₃ with
      | ret z =>
        exact fun t k₁ k₂ k₃ e A B => Loc.mono (fun u ku G m₁ =>
          NR_loc _ (.ret _) (Loc.of_cover_all (Cover.res (K.trans ku k₂) C₂) (Loc.unit fun w kw m₂ =>
            ih w _ m₂ (c₁ u _ m₁) (.ret z) w _ _ _ (hE _ _ _ _ e w (K.trans kw ku))
              ((((G u (K.refl u)).1 w kw).1 m₁ m₂)) ((G w kw).2 m₂)))) (Loc.her (Loc.and A B))
      | gn C₃ c₃ =>
        exact fun t k₁ k₂ k₃ e A B => Loc.mono (fun u ku G w kw =>
          ⟨fun m₁ m₃ => NR_loc _ _ (Loc.of_cover_all (Cover.res (K.trans kw (K.trans ku k₂)) C₂)
              (Loc.unit fun a ka m₂ => ih a _ m₂ (c₁ u _ m₁) (c₃ w _ m₃) a _ _ _
                (hE _ _ _ _ e a (K.trans ka (K.trans kw ku)))
                ((((G u (K.refl u)).1 a (K.trans ka kw)).1 m₁ m₂)) ((((G w kw).2 a ka).2 m₂ m₃)))),
            fun m₁ m₃ => NR_loc _ _ (Loc.of_cover_all (Cover.res (K.trans kw (K.trans ku k₂)) C₂)
              (Loc.unit fun a ka m₂ => ih a _ m₂ (c₁ w _ m₁) (c₃ u _ m₃) a _ _ _
                (hE _ _ _ _ e a (K.trans ka (K.trans kw ku)))
                ((((G w kw).1 a ka).1 m₁ m₂)) ((((G u (K.refl u)).2 a (K.trans ka kw)).2 m₂ m₃))))⟩)
          (Loc.her (Loc.and A B))

/-- Composition of the relations of trees. -/
theorem NR_trans (H : ∀ t k k' k'' x y z, Q₁₂ t k k' x y → Q₂₃ t k' k'' y z → Q₁₃ t k k'' x z)
    {s₁ : K.P} {hs₁ : K.le s₁ p₁} {τ₁ : LE.{v, u} L₁ s₁ hs₁} {s₂ : K.P} {hs₂ : K.le s₂ p₂}
    {τ₂ : LE.{v, u} L₂ s₂ hs₂} {s₃ : K.P} {hs₃ : K.le s₃ p₃} {τ₃ : LE.{v, u} L₃ s₃ hs₃} {t : K.P}
    {k₁ : K.le t s₁} {k₂ : K.le t s₂} {k₃ : K.le t s₃} (A : NR Q₁₂ τ₁ τ₂ t k₁ k₂) (B : NR Q₂₃ τ₂ τ₃ t k₂ k₃) :
    NR Q₁₃ τ₁ τ₃ t k₁ k₃ :=
  NR_trans_of (E := fun _ _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
    (fun t k k' k'' x y z _ => H t k k' k'' x y z) τ₂ τ₁ τ₃ t k₁ k₂ k₃ trivial A B

/-- The Euclidean form of the composition of the relations of trees. -/
theorem NR_eucl (H : ∀ t k k' k'' x y z, Q₁₂ t k k' x y → Q₁₃ t k k'' x z → Q₂₃ t k' k'' y z)
    {s₁ : K.P} {hs₁ : K.le s₁ p₁} {τ₁ : LE.{v, u} L₁ s₁ hs₁} {s₂ : K.P} {hs₂ : K.le s₂ p₂}
    {τ₂ : LE.{v, u} L₂ s₂ hs₂} {s₃ : K.P} {hs₃ : K.le s₃ p₃} {τ₃ : LE.{v, u} L₃ s₃ hs₃} {t : K.P}
    {k₁ : K.le t s₁} {k₂ : K.le t s₂} {k₃ : K.le t s₃} (A : NR Q₁₂ τ₁ τ₂ t k₁ k₂) (B : NR Q₁₃ τ₁ τ₃ t k₁ k₃) :
    NR Q₂₃ τ₂ τ₃ t k₂ k₃ :=
  NR_trans (Q₁₂ := fun t k' k y x => Q₁₂ t k k' x y) (fun t k' k k'' y x z a b => H t k k' k'' x y z a b)
    ((NR_symm τ₁ τ₂ t k₁ k₂).1 A) B

/-- Composition of the relations of sections, under a side condition of the stage. -/
theorem SR_trans_of {E : ∀ t, K.le t p₁ → K.le t p₂ → K.le t p₃ → Prop}
    (hE : ∀ t k k' k'', E t k k' k'' → ∀ u (ku : K.le u t), E u (K.trans ku k) (K.trans ku k') (K.trans ku k''))
    (H : ∀ t k k' k'' x y z, E t k k' k'' → Q₁₂ t k k' x y → Q₂₃ t k' k'' y z → Q₁₃ t k k'' x z)
    {q : K.P} {h₁ : K.le q p₁} {h₂ : K.le q p₂} {h₃ : K.le q p₃} {z₁ : Sec.{v, u} (LE.{v, u} L₁) q h₁}
    {z₂ : Sec.{v, u} (LE.{v, u} L₂) q h₂} {z₃ : Sec.{v, u} (LE.{v, u} L₃) q h₃} (e : E q h₁ h₂ h₃)
    (A : SR Q₁₂ z₁ z₂) (B : SR Q₂₃ z₂ z₃) : SR Q₁₃ z₁ z₃ :=
  Loc.mono (fun s k G t kt =>
    ⟨NR_trans_of hE H _ _ _ t _ _ _ (hE _ _ _ _ e t (K.trans kt k)) ((G s (K.refl s)).1 t kt).1
        ((G t kt).2 t (K.refl t)).1,
      NR_trans_of hE H _ _ _ t _ _ _ (hE _ _ _ _ e t (K.trans kt k)) ((G t kt).1 t (K.refl t)).1
        ((G s (K.refl s)).2 t kt).2⟩) (Loc.her (Loc.and A B))

/-- Composition of the relations of sections. -/
theorem SR_trans (H : ∀ t k k' k'' x y z, Q₁₂ t k k' x y → Q₂₃ t k' k'' y z → Q₁₃ t k k'' x z)
    {q : K.P} {h₁ : K.le q p₁} {h₂ : K.le q p₂} {h₃ : K.le q p₃} {z₁ : Sec.{v, u} (LE.{v, u} L₁) q h₁}
    {z₂ : Sec.{v, u} (LE.{v, u} L₂) q h₂} {z₃ : Sec.{v, u} (LE.{v, u} L₃) q h₃}
    (A : SR Q₁₂ z₁ z₂) (B : SR Q₂₃ z₂ z₃) : SR Q₁₃ z₁ z₃ :=
  SR_trans_of (E := fun _ _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
    (fun t k k' k'' x y z _ => H t k k' k'' x y z) trivial A B

end Trans

/-! ## Elements -/

section El

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)}

/-- A relation of raw elements that is symmetric and transitive. -/
structure QPer (Q : ∀ t (k k' : K.le t p), Sec.{v, u} L t k → Sec.{v, u} L t k' → Prop) : Prop where
  symm : ∀ t k k' x y, Q t k k' x y → Q t k' k y x
  trans : ∀ t k k' k'' x y z, Q t k k' x y → Q t k' k'' y z → Q t k k'' x z

variable {E : ∀ t (k : K.le t p), Sec.{v, u} L t k → Prop}
  {Q : ∀ t (k k' : K.le t p), Sec.{v, u} L t k → Sec.{v, u} L t k' → Prop}

/-- For a symmetric relation of raw elements the relation of trees is symmetric. -/
theorem QPer.nr_symm (hQ : QPer Q) {s : K.P} {hs : K.le s p} {τ : LE.{v, u} L s hs} {s' : K.P}
    {hs' : K.le s' p} {τ' : LE.{v, u} L s' hs'} {t : K.P} {kt : K.le t s} {kt' : K.le t s'}
    (A : NR Q τ τ' t kt kt') : NR Q τ' τ t kt' kt :=
  NR_mono_rel (fun t k k' x y a => hQ.symm t k' k y x a) τ' τ t kt' kt (NR_symm_mp τ τ' t kt kt' A)

/-- For a transitive relation of raw elements the relation of trees is transitive. -/
theorem QPer.nr_trans (hQ : QPer Q) {s₁ : K.P} {hs₁ : K.le s₁ p} {τ₁ : LE.{v, u} L s₁ hs₁} {s₂ : K.P}
    {hs₂ : K.le s₂ p} {τ₂ : LE.{v, u} L s₂ hs₂} {s₃ : K.P} {hs₃ : K.le s₃ p} {τ₃ : LE.{v, u} L s₃ hs₃}
    {t : K.P} {k₁ : K.le t s₁} {k₂ : K.le t s₂} {k₃ : K.le t s₃} (A : NR Q τ₁ τ₂ t k₁ k₂)
    (B : NR Q τ₂ τ₃ t k₂ k₃) : NR Q τ₁ τ₃ t k₁ k₃ :=
  NR_trans hQ.trans A B

/-- The elements among the trees, hereditarily: a raw element that is an element; a gluing whose components are
elements and are compatible. -/
def elN (E : ∀ t (k : K.le t p), Sec.{v, u} L t k → Prop)
    (Q : ∀ t (k k' : K.le t p), Sec.{v, u} L t k → Sec.{v, u} L t k' → Prop) :
    {s : K.P} → {hs : K.le s p} → LE.{v, u} L s hs → Prop
  | s, hs, .ret x => E s hs x
  | _, _, .gn C c => (∀ u k (m : C.C u k), elN E Q (c u k m)) ∧
      ∀ u k (m : C.C u k) w (kw : K.le w u) (m' : C.C w (K.trans kw k)),
        NR Q (c u k m) (c w (K.trans kw k) m') w kw (K.refl w)

/-- The elements among the sections of trees: every tree is an element and the tree at a stage is related to the
tree at every later stage. -/
def elS (E : ∀ t (k : K.le t p), Sec.{v, u} L t k → Prop)
    (Q : ∀ t (k k' : K.le t p), Sec.{v, u} L t k → Sec.{v, u} L t k' → Prop) {q : K.P} {h : K.le q p}
    (z : Sec.{v, u} (LE.{v, u} L) q h) : Prop :=
  ∀ s (k : K.le s q), elN E Q (z s k) ∧
    ∀ t (kt : K.le t s), NR Q (z s k) (z t (K.trans kt k)) t kt (K.refl t)

/-- The elements are stable under restriction. -/
theorem elS_mono {q : K.P} {h : K.le q p} {z : Sec.{v, u} (LE.{v, u} L) q h} (H : elS E Q z) {s : K.P}
    (k : K.le s q) : elS E Q (rs z k) :=
  fun t kt => ⟨(H t (K.trans kt k)).1, fun w kw => (H t (K.trans kt k)).2 w kw⟩

/-- An element is related to itself, for a symmetric relation of raw elements. -/
theorem elS_SR (hQ : ∀ t k k' x y, Q t k k' x y → Q t k' k y x) {q : K.P} {h : K.le q p}
    {z : Sec.{v, u} (LE.{v, u} L) q h} (H : elS E Q z) : SR Q z z :=
  Loc.unit fun s k t kt => ⟨(H s k).2 t kt,
    NR_mono_rel (fun t k k' x y a => hQ t k' k y x a) _ _ t _ _ (NR_symm_mp _ _ t _ _ ((H s k).2 t kt))⟩

/-- The unit: a raw element as a section of trees. -/
def pure {q : K.P} {h : K.le q p} (x : Sec.{v, u} L q h) : Sec.{v, u} (LE.{v, u} L) q h :=
  fun _ k => .ret (rs x k)

/-- The relation of two units is the relation of the raw elements on a cover. No hypothesis on the relation of raw
elements is needed. -/
theorem SR_pure {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)}
    {Q : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L t k → Sec.{v, u} L' t k' → Prop} {q : K.P}
    {h : K.le q p} {h' : K.le q p'} (x : Sec.{v, u} L q h) (x' : Sec.{v, u} L' q h') :
    SR Q (LE.pure x) (LE.pure x') ↔ Loc q (fun s k => Q s _ _ (rs x k) (rs x' k)) :=
  ⟨fun H => Loc.join (Loc.mono (fun s _ G => (G s (K.refl s)).1) H),
    fun H => Loc.mono (fun _ _ G _ kt =>
      ⟨Loc.unit fun u ku => G u (K.trans ku kt), Loc.unit fun u ku => G u (K.trans ku kt)⟩) (Loc.her H)⟩

/-- The unit of an element is an element, when the elements are stable under restriction and the relation is
reflexive on them. -/
theorem elS_pure (hE : ∀ t k x, E t k x → ∀ u (ku : K.le u t), E u (K.trans ku k) (rs x ku))
    (hr : ∀ t k x, E t k x → Q t k k x x) {q : K.P} {h : K.le q p} {x : Sec.{v, u} L q h} (e : E q h x) :
    elS E Q (LE.pure x) :=
  fun s k => ⟨hE q h x e s k, fun _ kt => Loc.unit fun u ku => hr u _ _ (hE q h x e u (K.trans ku (K.trans kt k)))⟩

/-! ## Amalgamation -/

/-- A tree that is an element and is related to every component of a family over a cover is related to the gluing
of the family. -/
theorem NR_gn_right (hQ : QPer Q) {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) :
    elN E Q τ → ∀ {s' : K.P} {hs' : K.le s' p} (C' : Cover K s')
      (c' : ∀ u (k : K.le u s'), C'.C u k → LE.{v, u} L u (K.trans k hs')) (t : K.P) (kt : K.le t s)
      (kt' : K.le t s'),
      (∀ u (ku : K.le u t) (m' : C'.C u (K.trans ku kt')), NR Q τ (c' u _ m') u (K.trans ku kt) (K.refl u)) →
      NR Q τ (.gn C' c' : LE.{v, u} L s' hs') t kt kt' := by
  induction τ with
  | ret x => exact fun _ s' hs' C' c' t kt kt' P => Loc.unit fun u ku m' => P u ku m'
  | @gn s₀ h₀ C c ih =>
    intro e s' hs' C' c' t kt kt' P
    have elim : ∀ {s'' : K.P} {hs'' : K.le s'' p} (τ' : LE.{v, u} L s'' hs'') (w : K.P) (k1 : K.le w s₀)
        (k2 : K.le w s''), NR Q (.gn C c : LE.{v, u} L s₀ h₀) τ' w k1 k2 →
        Loc w (fun a ka => ∀ m : C.C a (K.trans ka k1), NR Q (c a _ m) τ' a (K.refl a) (K.trans ka k2)) := by
      intro s'' hs'' τ'
      cases τ' with
      | ret x' => exact fun w k1 k2 A => A
      | gn C'' c'' =>
        exact fun w k1 k2 A => Loc.mono (fun a ka G m =>
          ih a _ m (e.1 a _ m) C'' c'' a _ _ (fun b kb m'' => ((G b kb).1 m m''))) A
    refine Loc.unit fun u ku w kw => ⟨fun m m' => ?_, fun m m' => ?_⟩
    · exact NR_loc _ _ (Loc.mono (fun a ka G =>
        hQ.nr_trans (e.2 u _ m a (K.trans ka kw) (C.mono u a _ (K.trans ka kw) m))
          (G (C.mono u a _ (K.trans ka kw) m))) (elim _ w _ _ (P w (K.trans kw ku) m')))
    · exact NR_loc _ _ (Loc.mono (fun a ka G =>
        hQ.nr_trans (e.2 w _ m a ka (C.mono w a _ ka m)) (G (C.mono w a _ ka m)))
        (Loc.res (elim _ u _ _ (P u ku m')) w kw))

variable {q : K.P} {h : K.le q p}

/-- The amalgamation of a family of sections of trees over a cover: at every stage, the gluing over the cover of
the trees of the family. -/
def glS (V : Cover K q) (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (LE.{v, u} L) s (K.trans k h)) :
    Sec.{v, u} (LE.{v, u} L) q h :=
  fun _ k => .gn (Cover.res k V) (fun u ku m => g u (K.trans ku k) m u (K.refl u))

variable {V : Cover K q} {g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (LE.{v, u} L) s (K.trans k h)}

/-- In a compatible family of elements, a tree of a member is related to the trees of the later members. -/
theorem glS_aux (hQ : QPer Q) (hel : ∀ s k m, elS E Q (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      SR Q (rs (g s k m) kt) (g t (K.trans kt k) m'))
    (s : K.P) (k : K.le s q) (m : V.C s k) (b : K.P) (kb : K.le b s) (u : K.P) (ku : K.le u b)
    (m' : V.C u (K.trans (K.trans ku kb) k)) :
    NR Q (g s k m b kb) (g u _ m' u (K.refl u)) u ku (K.refl u) :=
  NR_loc _ _ (Loc.mono (fun a ka G =>
    hQ.nr_trans (hQ.nr_trans ((hel s k m b kb).2 a (K.trans ka ku)) (G a (K.refl a)).1)
      (hQ.nr_symm ((hel u _ m' u (K.refl u)).2 a ka))) (hc s k m u (K.trans ku kb) m'))

/-- The amalgamation of a compatible family of elements is an element. It needs no amalgamation of raw
elements. -/
theorem glS_el (hQ : QPer Q) (hel : ∀ s k m, elS E Q (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      SR Q (rs (g s k m) kt) (g t (K.trans kt k) m')) : elS E Q (glS (h := h) V g) :=
  fun _ _ => ⟨(⟨fun u _ m => (hel u _ m u (K.refl u)).1,
      fun u _ m w kw m' => glS_aux (h := h) hQ hel hc u _ m u (K.refl u) w kw m'⟩ : _ ∧ _),
    fun _ _ => Loc.unit fun u _ w kw =>
      ⟨fun m m' => glS_aux (h := h) hQ hel hc u _ m u (K.refl u) w kw m',
        fun m m' => hQ.nr_symm (glS_aux (h := h) hQ hel hc u _ m' u (K.refl u) w kw m)⟩⟩

/-- Every member of a compatible family of elements is related to the restriction of the amalgamation. -/
theorem glS_spec (hQ : QPer Q) (hel : ∀ s k m, elS E Q (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      SR Q (rs (g s k m) kt) (g t (K.trans kt k) m'))
    (s : K.P) (k : K.le s q) (m : V.C s k) : SR Q (g s k m) (rs (glS (h := h) V g) k) :=
  Loc.unit fun a ka b kb =>
    ⟨NR_gn_right hQ _ (hel s k m a ka).1 _ _ b kb (K.refl b)
        (fun u ku m' => glS_aux (h := h) hQ hel hc s k m a ka u (K.trans ku kb) m'),
      NR_gn_right hQ _ (hel s k m b (K.trans kb ka)).1 _ _ b (K.refl b) kb
        (fun u ku m' => glS_aux (h := h) hQ hel hc s k m b (K.trans kb ka) u ku m')⟩

end El

/-! ## Maps -/

section Map

variable {p p' : K.P} {L₁ M₁ : ∀ q, K.le q p → Type (max v u)} {L₂ M₂ : ∀ q, K.le q p' → Type (max v u)}

/-- The map of raw elements given by a map of local values at every stage. It commutes with restriction
strictly. -/
@[reducible] def secMap (φ : ∀ s (k : K.le s p), Sec.{v, u} L₁ s k → M₁ s k) {q : K.P} {h : K.le q p}
    (x : Sec.{v, u} L₁ q h) : Sec.{v, u} M₁ q h :=
  fun s k => φ s (K.trans k h) (rs x k)

/-- The action of a map of raw elements on the trees. -/
def map (φ : ∀ s (k : K.le s p), Sec.{v, u} L₁ s k → M₁ s k) :
    {s : K.P} → {hs : K.le s p} → LE.{v, u} L₁ s hs → LE.{v, u} M₁ s hs
  | _, _, .ret x => .ret (secMap φ x)
  | _, _, .gn C c => .gn C (fun u k m => LE.map φ (c u k m))

/-- The action of a map of raw elements on the sections of trees. -/
def mapS (φ : ∀ s (k : K.le s p), Sec.{v, u} L₁ s k → M₁ s k) {q : K.P} {h : K.le q p}
    (z : Sec.{v, u} (LE.{v, u} L₁) q h) : Sec.{v, u} (LE.{v, u} M₁) q h :=
  fun s k => LE.map φ (z s k)

variable {φ₁ : ∀ s (k : K.le s p), Sec.{v, u} L₁ s k → M₁ s k}
  {φ₂ : ∀ s (k : K.le s p'), Sec.{v, u} L₂ s k → M₂ s k}
  {Q : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L₁ t k → Sec.{v, u} L₂ t k' → Prop}
  {Q' : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} M₁ t k → Sec.{v, u} M₂ t k' → Prop}

/-- Maps of raw elements that send `Q` to `Q'` send the relation of trees for `Q` to the relation for `Q'`. -/
theorem NR_map (HQ : ∀ t k k' x y, Q t k k' x y → Q' t k k' (secMap φ₁ x) (secMap φ₂ y)) {s : K.P}
    {hs : K.le s p} (τ : LE.{v, u} L₁ s hs) :
    ∀ {s' : K.P} {hs' : K.le s' p'} (τ' : LE.{v, u} L₂ s' hs') (t : K.P) (kt : K.le t s) (kt' : K.le t s'),
      NR Q τ τ' t kt kt' → NR Q' (LE.map φ₁ τ) (LE.map φ₂ τ') t kt kt' := by
  induction τ with
  | ret x =>
    intro s' hs' τ'
    induction τ' with
    | ret x' => exact fun t kt kt' H => Loc.mono (fun u ku G => HQ _ _ _ _ _ G) H
    | gn C' c' ih => exact fun t kt kt' H => Loc.mono (fun u ku G m' => ih u _ m' u _ _ (G m')) H
  | gn C c ih =>
    intro s' hs' τ'
    cases τ' with
    | ret x' => exact fun t kt kt' H => Loc.mono (fun u ku G m => ih u _ m (.ret x') u _ _ (G m)) H
    | gn C' c' =>
      exact fun t kt kt' H => Loc.mono (fun u ku G w kw =>
        ⟨fun m m' => ih _ _ m _ _ _ _ ((G w kw).1 m m'), fun m m' => ih _ _ m _ _ _ _ ((G w kw).2 m m')⟩) H

/-- The action on sections respects the relation of sections. -/
theorem SR_mapS (HQ : ∀ t k k' x y, Q t k k' x y → Q' t k k' (secMap φ₁ x) (secMap φ₂ y)) {q : K.P}
    {h : K.le q p} {h' : K.le q p'} {z : Sec.{v, u} (LE.{v, u} L₁) q h} {z' : Sec.{v, u} (LE.{v, u} L₂) q h'}
    (H : SR Q z z') : SR Q' (LE.mapS φ₁ z) (LE.mapS φ₂ z') :=
  Loc.mono (fun _ _ G t kt => ⟨NR_map HQ _ _ t _ _ (G t kt).1, NR_map HQ _ _ t _ _ (G t kt).2⟩) H

/-- The action on sections commutes with the unit. -/
theorem mapS_pure {q : K.P} {h : K.le q p} (x : Sec.{v, u} L₁ q h) :
    LE.mapS φ₁ (LE.pure x) = LE.pure (secMap φ₁ x) :=
  rfl

end Map

section MapEl

variable {p : K.P} {L M : ∀ q, K.le q p → Type (max v u)}
  {E : ∀ t (k : K.le t p), Sec.{v, u} L t k → Prop}
  {Q : ∀ t (k k' : K.le t p), Sec.{v, u} L t k → Sec.{v, u} L t k' → Prop}
  {E' : ∀ t (k : K.le t p), Sec.{v, u} M t k → Prop}
  {Q' : ∀ t (k k' : K.le t p), Sec.{v, u} M t k → Sec.{v, u} M t k' → Prop}
  {φ : ∀ s (k : K.le s p), Sec.{v, u} L s k → M s k}

/-- A map of raw elements that sends elements to elements and `Q` to `Q'` sends the trees that are elements to
elements. -/
theorem elN_map (hE : ∀ t k x, E t k x → E' t k (secMap φ x))
    (HQ : ∀ t k k' x y, Q t k k' x y → Q' t k k' (secMap φ x) (secMap φ y)) {s : K.P} {hs : K.le s p}
    (τ : LE.{v, u} L s hs) : elN E Q τ → elN E' Q' (LE.map φ τ) := by
  induction τ with
  | ret x => exact fun e => hE _ _ x e
  | gn C c ih =>
    exact fun e => ⟨fun u k m => ih u k m (e.1 u k m),
      fun u k m w kw m' => NR_map HQ _ _ w _ _ (e.2 u k m w kw m')⟩

/-- A map of raw elements that sends elements to elements and `Q` to `Q'` sends the sections that are elements to
elements. -/
theorem elS_mapS (hE : ∀ t k x, E t k x → E' t k (secMap φ x))
    (HQ : ∀ t k k' x y, Q t k k' x y → Q' t k k' (secMap φ x) (secMap φ y)) {q : K.P} {h : K.le q p}
    {z : Sec.{v, u} (LE.{v, u} L) q h} (H : elS E Q z) : elS E' Q' (LE.mapS φ z) :=
  fun s k => ⟨elN_map hE HQ _ (H s k).1, fun t kt => NR_map HQ _ _ t _ _ ((H s k).2 t kt)⟩

/-- The action on the trees that are elements of a map defined on the elements only. -/
def mapEl (f : ∀ t (k : K.le t p) (x : Sec.{v, u} L t k), E t k x → Sec.{v, u} M t k) :
    {s : K.P} → {hs : K.le s p} → (τ : LE.{v, u} L s hs) → elN E Q τ → LE.{v, u} M s hs
  | s, hs, .ret x, e => .ret (f s hs x e)
  | _, _, .gn C c, e => .gn C (fun u k m => LE.mapEl f (c u k m) (e.1 u k m))

/-- The action on the sections that are elements of a map defined on the elements only. -/
def mapElS (f : ∀ t (k : K.le t p) (x : Sec.{v, u} L t k), E t k x → Sec.{v, u} M t k) {q : K.P}
    {h : K.le q p} (z : Sec.{v, u} (LE.{v, u} L) q h) (hz : elS E Q z) : Sec.{v, u} (LE.{v, u} M) q h :=
  fun s k => LE.mapEl f (z s k) (hz s k).1

end MapEl

section MapElRel

variable {p p' : K.P} {L₁ M₁ : ∀ q, K.le q p → Type (max v u)} {L₂ M₂ : ∀ q, K.le q p' → Type (max v u)}
  {E₁ : ∀ t (k : K.le t p), Sec.{v, u} L₁ t k → Prop}
  {Q₁ : ∀ t (k k' : K.le t p), Sec.{v, u} L₁ t k → Sec.{v, u} L₁ t k' → Prop}
  {E₂ : ∀ t (k : K.le t p'), Sec.{v, u} L₂ t k → Prop}
  {Q₂ : ∀ t (k k' : K.le t p'), Sec.{v, u} L₂ t k → Sec.{v, u} L₂ t k' → Prop}
  {f₁ : ∀ t (k : K.le t p) (x : Sec.{v, u} L₁ t k), E₁ t k x → Sec.{v, u} M₁ t k}
  {f₂ : ∀ t (k : K.le t p') (x : Sec.{v, u} L₂ t k), E₂ t k x → Sec.{v, u} M₂ t k}
  {Q : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L₁ t k → Sec.{v, u} L₂ t k' → Prop}

/-- Maps defined on the elements that send `Q` to `Q'`, at every restriction, send the relation of trees for `Q` to
the relation for `Q'`. -/
theorem NR_mapEl {Q' : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} M₁ t k → Sec.{v, u} M₂ t k' → Prop}
    (hf : ∀ {s : K.P} {hs : K.le s p} {s' : K.P} {hs' : K.le s' p'} (x : Sec.{v, u} L₁ s hs)
      (x' : Sec.{v, u} L₂ s' hs') e e' t (kt : K.le t s) (kt' : K.le t s'),
      Q t _ _ (rs x kt) (rs x' kt') → Q' t _ _ (rs (f₁ s hs x e) kt) (rs (f₂ s' hs' x' e') kt'))
    {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L₁ s hs) :
    ∀ (e : elN E₁ Q₁ τ) {s' : K.P} {hs' : K.le s' p'} (τ' : LE.{v, u} L₂ s' hs') (e' : elN E₂ Q₂ τ') (t : K.P)
      (kt : K.le t s) (kt' : K.le t s'),
      NR Q τ τ' t kt kt' → NR Q' (LE.mapEl f₁ τ e) (LE.mapEl f₂ τ' e') t kt kt' := by
  induction τ with
  | ret x =>
    intro e s' hs' τ'
    induction τ' with
    | ret x' => exact fun e' t kt kt' H => Loc.mono (fun u ku G => hf x x' e e' u _ _ G) H
    | gn C' c' ih =>
      exact fun e' t kt kt' H => Loc.mono (fun u ku G m' => ih u _ m' (e'.1 u _ m') u _ _ (G m')) H
  | gn C c ih =>
    intro e s' hs' τ'
    cases τ' with
    | ret x' =>
      exact fun e' t kt kt' H => Loc.mono (fun u ku G m => ih u _ m (e.1 u _ m) (.ret x') e' u _ _ (G m)) H
    | gn C' c' =>
      exact fun e' t kt kt' H => Loc.mono (fun u ku G w kw =>
        ⟨fun m m' => ih _ _ m (e.1 _ _ m) _ (e'.1 _ _ m') _ _ _ ((G w kw).1 m m'),
          fun m m' => ih _ _ m (e.1 _ _ m) _ (e'.1 _ _ m') _ _ _ ((G w kw).2 m m')⟩) H

/-- A map defined on the elements of the second family that sends `Q` to `Q'`, at every restriction, sends the
relation of trees for `Q` to the relation for `Q'`. The first tree is arbitrary. -/
theorem NR_mapEl_right {Q' : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L₁ t k → Sec.{v, u} M₂ t k' → Prop}
    (hf : ∀ {s : K.P} {hs : K.le s p} {s' : K.P} {hs' : K.le s' p'} (x : Sec.{v, u} L₁ s hs)
      (x' : Sec.{v, u} L₂ s' hs') e' t (kt : K.le t s) (kt' : K.le t s'),
      Q t _ _ (rs x kt) (rs x' kt') → Q' t _ _ (rs x kt) (rs (f₂ s' hs' x' e') kt'))
    {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L₁ s hs) :
    ∀ {s' : K.P} {hs' : K.le s' p'} (τ' : LE.{v, u} L₂ s' hs') (e' : elN E₂ Q₂ τ') (t : K.P)
      (kt : K.le t s) (kt' : K.le t s'),
      NR Q τ τ' t kt kt' → NR Q' τ (LE.mapEl f₂ τ' e') t kt kt' := by
  induction τ with
  | ret x =>
    intro s' hs' τ'
    induction τ' with
    | ret x' => exact fun e' t kt kt' H => Loc.mono (fun u ku G => hf x x' e' u _ _ G) H
    | gn C' c' ih =>
      exact fun e' t kt kt' H => Loc.mono (fun u ku G m' => ih u _ m' (e'.1 u _ m') u _ _ (G m')) H
  | gn C c ih =>
    intro s' hs' τ'
    cases τ' with
    | ret x' =>
      exact fun e' t kt kt' H => Loc.mono (fun u ku G m => ih u _ m (.ret x') e' u _ _ (G m)) H
    | gn C' c' =>
      exact fun e' t kt kt' H => Loc.mono (fun u ku G w kw =>
        ⟨fun m m' => ih _ _ m _ (e'.1 _ _ m') _ _ _ ((G w kw).1 m m'),
          fun m m' => ih _ _ m _ (e'.1 _ _ m') _ _ _ ((G w kw).2 m m')⟩) H

/-- Maps defined on the elements that send `Q` to `Q'`, at every restriction, send the relation of sections for
`Q` to the relation for `Q'`. -/
theorem SR_mapElS {Q' : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} M₁ t k → Sec.{v, u} M₂ t k' → Prop}
    (hf : ∀ {s : K.P} {hs : K.le s p} {s' : K.P} {hs' : K.le s' p'} (x : Sec.{v, u} L₁ s hs)
      (x' : Sec.{v, u} L₂ s' hs') e e' t (kt : K.le t s) (kt' : K.le t s'),
      Q t _ _ (rs x kt) (rs x' kt') → Q' t _ _ (rs (f₁ s hs x e) kt) (rs (f₂ s' hs' x' e') kt'))
    {q : K.P} {h : K.le q p} {h' : K.le q p'} {z : Sec.{v, u} (LE.{v, u} L₁) q h}
    {z' : Sec.{v, u} (LE.{v, u} L₂) q h'} (hz : elS E₁ Q₁ z) (hz' : elS E₂ Q₂ z') (H : SR Q z z') :
    SR Q' (LE.mapElS f₁ z hz) (LE.mapElS f₂ z' hz') :=
  Loc.mono (fun _ _ G t kt =>
    ⟨NR_mapEl hf _ _ _ _ t _ _ (G t kt).1, NR_mapEl hf _ _ _ _ t _ _ (G t kt).2⟩) H

end MapElRel

section MapElEl

variable {p : K.P} {L M : ∀ q, K.le q p → Type (max v u)}
  {E : ∀ t (k : K.le t p), Sec.{v, u} L t k → Prop}
  {Q : ∀ t (k k' : K.le t p), Sec.{v, u} L t k → Sec.{v, u} L t k' → Prop}
  {E' : ∀ t (k : K.le t p), Sec.{v, u} M t k → Prop}
  {Q' : ∀ t (k k' : K.le t p), Sec.{v, u} M t k → Sec.{v, u} M t k' → Prop}
  {f : ∀ t (k : K.le t p) (x : Sec.{v, u} L t k), E t k x → Sec.{v, u} M t k}

/-- A map defined on the elements that sends elements to elements and `Q` to `Q'`, at every restriction, sends the
trees that are elements to elements. -/
theorem elN_mapEl (hE : ∀ t k x e, E' t k (f t k x e))
    (hf : ∀ {s : K.P} {hs : K.le s p} {s' : K.P} {hs' : K.le s' p} (x : Sec.{v, u} L s hs)
      (x' : Sec.{v, u} L s' hs') e e' t (kt : K.le t s) (kt' : K.le t s'),
      Q t _ _ (rs x kt) (rs x' kt') → Q' t _ _ (rs (f s hs x e) kt) (rs (f s' hs' x' e') kt'))
    {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) :
    ∀ e : elN E Q τ, elN E' Q' (LE.mapEl f τ e) := by
  induction τ with
  | ret x => exact fun e => hE _ _ x e
  | gn C c ih =>
    exact fun e => ⟨fun u k m => ih u k m (e.1 u k m),
      fun u k m w kw m' => NR_mapEl hf _ _ _ _ w _ _ (e.2 u k m w kw m')⟩

/-- A map defined on the elements that sends elements to elements and `Q` to `Q'`, at every restriction, sends the
sections that are elements to elements. -/
theorem elS_mapElS (hE : ∀ t k x e, E' t k (f t k x e))
    (hf : ∀ {s : K.P} {hs : K.le s p} {s' : K.P} {hs' : K.le s' p} (x : Sec.{v, u} L s hs)
      (x' : Sec.{v, u} L s' hs') e e' t (kt : K.le t s) (kt' : K.le t s'),
      Q t _ _ (rs x kt) (rs x' kt') → Q' t _ _ (rs (f s hs x e) kt) (rs (f s' hs' x' e') kt'))
    {q : K.P} {h : K.le q p} {z : Sec.{v, u} (LE.{v, u} L) q h} (hz : elS E Q z) :
    elS E' Q' (LE.mapElS f z hz) :=
  fun s k => ⟨elN_mapEl hE hf _ (hz s k).1, fun t kt => NR_mapEl hf _ _ _ _ t _ _ ((hz s k).2 t kt)⟩

end MapElEl

/-! ## Elimination into a sheaf -/

section Fold

variable {p : K.P}

/-- A target of the elimination: a family with a predicate of elements, a relation of raw elements that is stable
under restriction, local, symmetric and transitive, and an amalgamation of the compatible families of elements
over a cover. -/
structure Target (M : ∀ q, K.le q p → Type (max v u)) where
  /-- The elements. -/
  el : ∀ t (k : K.le t p), Sec.{v, u} M t k → Prop
  /-- The relation of raw elements. -/
  r : ∀ t (k : K.le t p), Sec.{v, u} M t k → Sec.{v, u} M t k → Prop
  r_mono : ∀ {t k x y}, r t k x y → ∀ u (ku : K.le u t), r u (K.trans ku k) (rs x ku) (rs y ku)
  r_loc : ∀ {t k x y}, Loc t (fun u ku => r u (K.trans ku k) (rs x ku) (rs y ku)) → r t k x y
  r_symm : ∀ {t k x y}, r t k x y → r t k y x
  r_trans : ∀ {t k x y z}, r t k x y → r t k y z → r t k x z
  /-- The amalgamation of a compatible family of elements over a cover. -/
  gl : ∀ (q : K.P) (h : K.le q p) (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} M s (K.trans k h)),
    (∀ s k m, el s (K.trans k h) (g s k m)) →
    (∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      r t (K.trans kt (K.trans k h)) (rs (g s k m) kt) (g t (K.trans kt k) m')) →
    Sec.{v, u} M q h
  gl_el : ∀ q h V g he hc, el q h (gl q h V g he hc)
  gl_spec : ∀ q h V g he hc s (k : K.le s q) (m : V.C s k),
    r s (K.trans k h) (g s k m) (rs (gl q h V g he hc) k)

variable {L M : ∀ q, K.le q p → Type (max v u)}

/-- A map into a target, defined on the elements: it sends elements to elements and related elements to related
elements, and it commutes with restriction up to the relation of the target. -/
structure ElimMap (T : Target.{v, u} M) (E : ∀ t (k : K.le t p), Sec.{v, u} L t k → Prop)
    (Q : ∀ t (k k' : K.le t p), Sec.{v, u} L t k → Sec.{v, u} L t k' → Prop) where
  /-- The map. -/
  f : ∀ t (k : K.le t p) (x : Sec.{v, u} L t k), E t k x → Sec.{v, u} M t k
  el_mono : ∀ t k x, E t k x → ∀ u (ku : K.le u t), E u (K.trans ku k) (rs x ku)
  f_el : ∀ t k x e, T.el t k (f t k x e)
  f_rel : ∀ t k k' x x' e e', Q t k k' x x' → T.r t k (f t k x e) (f t k' x' e')
  f_res : ∀ t k x e u (ku : K.le u t) e', T.r u (K.trans ku k) (f u (K.trans ku k) (rs x ku) e') (rs (f t k x e) ku)

variable {T : Target.{v, u} M} {E : ∀ t (k : K.le t p), Sec.{v, u} L t k → Prop}
  {Q : ∀ t (k k' : K.le t p), Sec.{v, u} L t k → Sec.{v, u} L t k' → Prop}

/-- The relation of a raw element with a raw element of the target: the first is an element and its image is
related to the second. -/
def ElimMap.img (F : ElimMap T E Q) : ∀ t (k k' : K.le t p), Sec.{v, u} L t k → Sec.{v, u} M t k' → Prop :=
  fun t k k' x y => ∃ e : E t k x, T.r t k' (F.f t k x e) y

/-- The relation of the target, as a relation of raw elements at a stage. -/
def Target.rel (T : Target.{v, u} M) : ∀ t (k k' : K.le t p), Sec.{v, u} M t k → Sec.{v, u} M t k' → Prop :=
  fun t k _ x y => T.r t k x y

/-- A tree whose image is related to a raw element of the target has its image related to every raw element
related to that one. -/
theorem ElimMap.img_trans (F : ElimMap T E Q) {s : K.P} {hs : K.le s p} {τ : LE.{v, u} L s hs} {s₁ : K.P}
    {hs₁ : K.le s₁ p} {y : Sec.{v, u} M s₁ hs₁} {s₂ : K.P} {hs₂ : K.le s₂ p} {y' : Sec.{v, u} M s₂ hs₂}
    {t : K.P} {kt : K.le t s} {k₁ : K.le t s₁} {k₂ : K.le t s₂}
    (A : NR F.img τ (.ret y) t kt k₁) (B : T.r t (K.trans k₁ hs₁) (rs y k₁) (rs y' k₂)) :
    NR F.img τ (.ret y') t kt k₂ :=
  NR_trans (Q₂₃ := T.rel) (fun _ _ _ _ _ _ _ a b => a.elim fun e r1 => ⟨e, T.r_trans r1 b⟩) A
    (show NR T.rel (.ret y) (.ret y') t k₁ k₂ from Loc.unit fun u ku => T.r_mono B u ku)

/-- Two raw elements of the target that are related to the images of two related trees are related. -/
theorem ElimMap.resp (F : ElimMap T E Q) {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) {s' : K.P}
    {hs' : K.le s' p} (τ' : LE.{v, u} L s' hs') (y : Sec.{v, u} M s hs) (y' : Sec.{v, u} M s' hs') {t : K.P}
    (kt : K.le t s) (kt' : K.le t s') (A : NR Q τ τ' t kt kt')
    (B : NR F.img τ (.ret y) s (K.refl s) (K.refl s)) (B' : NR F.img τ' (.ret y') s' (K.refl s') (K.refl s')) :
    T.r t (K.trans kt hs) (rs y kt) (rs y' kt') := by
  have B1 := NR_symm_mp _ _ _ _ _ (NR_mono _ _ B t kt)
  have B2 := NR_mono _ _ B' t kt'
  have X := NR_trans (Q₁₃ := fun t (k k' : K.le t p) (y : Sec.{v, u} M t k) (x' : Sec.{v, u} L t k') =>
      ∃ (x : Sec.{v, u} L t k) (e : E t k x), T.r t k (F.f t k x e) y ∧ Q t k k' x x')
    (fun _ _ _ _ _ x _ a b => a.elim fun e r1 => ⟨x, e, r1, b⟩) B1 A
  have Y : NR T.rel (.ret y) (.ret y') t kt kt' := NR_trans (Q₁₃ := T.rel)
    (fun _ _ _ _ _ _ _ a b => a.elim fun _ a => a.elim fun e a => b.elim fun e' r2 =>
      T.r_trans (T.r_symm a.1) (T.r_trans (F.f_rel _ _ _ _ _ e e' a.2) r2)) X B2
  exact T.r_loc Y

/-- The image of a gluing is related to the amalgamation in the target of raw elements related to the images of
the components. -/
theorem ElimMap.img_gl (F : ElimMap T E Q) {s : K.P} {hs : K.le s p} (C : Cover K s)
    (c : ∀ u (k : K.le u s), C.C u k → LE.{v, u} L u (K.trans k hs))
    (ys : ∀ u (k : K.le u s), C.C u k → Sec.{v, u} M u (K.trans k hs)) he hc
    (hy : ∀ u k m, NR F.img (c u k m) (.ret (ys u k m)) u (K.refl u) (K.refl u)) :
    NR F.img (.gn C c : LE.{v, u} L s hs) (.ret (T.gl s hs C ys he hc)) s (K.refl s) (K.refl s) :=
  Loc.unit fun u _ m => F.img_trans (hy u _ m) (T.gl_spec s hs C ys he hc u _ m)

/-- The elimination on the trees that are elements: a raw element goes to its image, a gluing to the amalgamation
in the target of the images of its components. The result is an element of the target that is related to the
image of the tree. -/
def foldN (F : ElimMap T E Q) : {s : K.P} → {hs : K.le s p} → (τ : LE.{v, u} L s hs) → elN E Q τ →
    {y : Sec.{v, u} M s hs // T.el s hs y ∧ NR F.img τ (.ret y) s (K.refl s) (K.refl s)}
  | s, hs, .ret x, e => ⟨F.f s hs x e, F.f_el s hs x e,
      Loc.unit fun u _ => ⟨F.el_mono s hs x e u _, F.f_res s hs x e u _ _⟩⟩
  | s, hs, .gn C c, e =>
    ⟨T.gl s hs C (fun u k m => (foldN F (c u k m) (e.1 u k m)).1)
        (fun u k m => (foldN F (c u k m) (e.1 u k m)).2.1)
        (fun u k m w kw m' => F.resp _ _ _ _ kw (K.refl w) (e.2 u k m w kw m')
          (foldN F (c u k m) (e.1 u k m)).2.2 (foldN F (c w _ m') (e.1 w _ m')).2.2),
      T.gl_el _ _ _ _ _ _,
      F.img_gl C c _ _ _ fun u k m => (foldN F (c u k m) (e.1 u k m)).2.2⟩

/-- The elimination on the sections that are elements: the amalgamation over the maximal cover of the eliminations
of the trees. -/
def foldS (F : ElimMap T E Q) {q : K.P} {h : K.le q p} (z : Sec.{v, u} (LE.{v, u} L) q h) (hz : elS E Q z) :
    Sec.{v, u} M q h :=
  T.gl q h (Cover.top q) (fun s k _ => (foldN F (z s k) (hz s k).1).1)
    (fun s k _ => (foldN F (z s k) (hz s k).1).2.1)
    (fun s k _ t kt _ => F.resp _ _ _ _ kt (K.refl t) ((hz s k).2 t kt)
      (foldN F (z s k) (hz s k).1).2.2 (foldN F (z t _) (hz t _).1).2.2)

variable (F : ElimMap T E Q) {q : K.P} {h : K.le q p}

/-- The elimination of an element is an element of the target. -/
theorem foldS_el {z : Sec.{v, u} (LE.{v, u} L) q h} (hz : elS E Q z) : T.el q h (foldS F z hz) :=
  T.gl_el _ _ _ _ _ _

/-- The restriction of the elimination of a section is related to the elimination of its tree at that stage. -/
theorem foldS_spec {z : Sec.{v, u} (LE.{v, u} L) q h} (hz : elS E Q z) (s : K.P) (k : K.le s q) :
    T.r s (K.trans k h) (foldN F (z s k) (hz s k).1).1 (rs (foldS F z hz) k) :=
  T.gl_spec q h (Cover.top q) (fun s k _ => (foldN F (z s k) (hz s k).1).1) _ _ s k ⟨.leaf, trivial⟩

/-- Related elements go to related elements of the target. -/
theorem foldS_resp {z z' : Sec.{v, u} (LE.{v, u} L) q h} (hz : elS E Q z) (hz' : elS E Q z') (H : SR Q z z') :
    T.r q h (foldS F z hz) (foldS F z' hz') :=
  T.r_loc (Loc.mono (fun s k G => T.r_trans (T.r_symm (foldS_spec F hz s k))
    (T.r_trans (F.resp _ _ _ _ (K.refl s) (K.refl s) (G s (K.refl s)).1 (foldN F (z s k) (hz s k).1).2.2
      (foldN F (z' s k) (hz' s k).1).2.2) (foldS_spec F hz' s k))) H)

/-- The elimination of the unit of an element is related to its image. -/
theorem foldS_pure {x : Sec.{v, u} L q h} (e : E q h x) (hz : elS E Q (LE.pure x)) :
    T.r q h (foldS F (LE.pure x) hz) (F.f q h x e) :=
  T.r_symm (foldS_spec F hz q (K.refl q))

/-- The elimination commutes with restriction, up to the relation of the target. -/
theorem foldS_res {z : Sec.{v, u} (LE.{v, u} L) q h} (hz : elS E Q z) (s : K.P) (k : K.le s q) :
    T.r s (K.trans k h) (rs (foldS F z hz) k) (foldS F (rs z k) (elS_mono hz k)) :=
  T.r_trans (T.r_symm (foldS_spec F hz s k)) (foldS_spec F (elS_mono hz k) s (K.refl s))

/-- The elimination sends the amalgamation of a compatible family of elements to a raw element whose restrictions
are related to the eliminations of the members: the elimination is a morphism for the gluing. -/
theorem foldS_glS (hQ : QPer Q) {V : Cover K q}
    {g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (LE.{v, u} L) s (K.trans k h)}
    (hel : ∀ s k m, elS E Q (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      SR Q (rs (g s k m) kt) (g t (K.trans kt k) m'))
    (s : K.P) (k : K.le s q) (m : V.C s k) :
    T.r s (K.trans k h) (foldS F (g s k m) (hel s k m))
      (rs (foldS F (glS (h := h) V g) (glS_el hQ hel hc)) k) :=
  T.r_trans (foldS_resp F (hel s k m) (elS_mono (glS_el hQ hel hc) k) (glS_spec hQ hel hc s k m))
    (T.r_symm (foldS_res F (glS_el hQ hel hc) s k))

end Fold

end LE

end Sheaf.Glue
