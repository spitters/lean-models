/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.PresheafProposition
import Sheaf.CodeUniverse

/-!
# The universe of the presheaf model

The universe of M. Hofmann and T. Streicher, *Lifting Grothendieck universes*, 1997, with codes of setoids in the place of
small sets. An element of `Ty.U Γ` at a stage `p` (`CodePresheaf K p`) is a presheaf of codes on the stages below `p`: a code
for each `q ≤ p`, and restriction functions `ρ` between their carriers that respect the relations of the codes and are
functorial up to them. Two presheaves of codes are related when their codes are equal at every common later stage and their
restriction functions commute with the relation between the codes.

The decoding `ElCode T` of a term `T` of the universe has at `(p, γ)` the elements of the code of `T` at `p`. Its restriction
along an edge is the restriction function of the presheaf of codes, followed by the cast along the equality of codes that the
naturality of `T` gives.

* `CodePresheaf.Rel_refl`, `CodePresheaf.Rel_symm`, `CodePresheaf.Rel_trans`, `CodePresheaf.Rel_res`,
  `CodePresheaf.Rel_func`: the universe is a presheaf of setoids.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid CodedSetoid CodedSetoid.carrier CodedSetoid.code)
open Sheaf.Code

/-- The heterogeneous relation of two codes. -/
abbrev CodeRel (a b : CodedSetoid.{u}) : a.carrier → b.carrier → Prop := a.code.rel b.code

/-- Code equality. -/
abbrev CodeEq (a b : CodedSetoid.{u}) : Prop := a.code.eq b.code

variable {K : BasePreorder.{u + 1}}

/-- A presheaf of codes over the stages below `p`. -/
structure CodePresheaf (K : BasePreorder.{u + 1}) (p : K.P) : Type (u + 1) where
  /-- The code at each later stage. -/
  c : ∀ q, K.le q p → CodedSetoid.{u}
  /-- The restriction functions. -/
  ρ : ∀ q s (h : K.le q p) (h' : K.le s q), (c q h).carrier → (c s (K.trans h' h)).carrier
  /-- Restriction respects the relations. -/
  ρ_rel : ∀ q s (h : K.le q p) (h' : K.le s q) {x y}, CodeRel (c q h) (c q h) x y →
    CodeRel (c s (K.trans h' h)) (c s (K.trans h' h)) (ρ q s h h' x) (ρ q s h h' y)
  /-- Restriction along the identity is the identity up to the relation. -/
  ρ_refl : ∀ q (h : K.le q p) {x}, CodeRel (c q h) (c q h) x x →
    CodeRel (c q h) (c q h) (ρ q q h (K.refl q) x) x
  /-- Restriction along a composite is the composite up to the relation. -/
  ρ_trans : ∀ q s t (h : K.le q p) (h' : K.le s q) (h'' : K.le t s) {x},
    CodeRel (c q h) (c q h) x x →
    CodeRel (c t (K.trans h'' (K.trans h' h))) (c t (K.trans h'' (K.trans h' h)))
      (ρ s t (K.trans h' h) h'' (ρ q s h h' x)) (ρ q t h (K.trans h'' h') x)

namespace CodePresheaf

/-- Two presheaves of codes related along `h : q ≤ p`: equal codes at every common later stage,
and restriction functions that commute with the relations. -/
def Rel {p q : K.P} (h : K.le q p) (F : CodePresheaf K p) (G : CodePresheaf K q) : Prop :=
  (∀ s (h' : K.le s q), CodeEq (F.c s (K.trans h' h)) (G.c s h')) ∧
  (∀ s t (h' : K.le s q) (h'' : K.le t s) x y, CodeRel (F.c s (K.trans h' h)) (G.c s h') x y →
    CodeRel (F.c t (K.trans h'' (K.trans h' h))) (G.c t (K.trans h'' h'))
      (F.ρ s t (K.trans h' h) h'' x) (G.ρ s t h' h'' y))

/-- The Yoneda-style restriction of a presheaf of codes. -/
def res {p q : K.P} (h : K.le q p) (F : CodePresheaf K p) : CodePresheaf K q where
  c := fun s h' => F.c s (K.trans h' h)
  ρ := fun s t h' h'' => F.ρ s t (K.trans h' h) h''
  ρ_rel := fun s t h' h'' => F.ρ_rel s t (K.trans h' h) h''
  ρ_refl := fun s h' => F.ρ_refl s (K.trans h' h)
  ρ_trans := fun s t w h' h'' h''' => F.ρ_trans s t w (K.trans h' h) h'' h'''

theorem Rel_refl {p : K.P} (F : CodePresheaf K p) : Rel (K.refl p) F F :=
  ⟨fun s h' => (F.c s h').2.2, fun s t h' h'' _ _ r => F.ρ_rel s t h' h'' r⟩

theorem Rel_symm {p : K.P} {F G : CodePresheaf K p} (H : Rel (K.refl p) F G) :
    Rel (K.refl p) G F :=
  ⟨fun s h' => eq_symm (H.1 s h'), fun s t h' h'' x y r =>
    rel_symm (H.1 t (K.trans h'' h'))
      (H.2 s t h' h'' y x (rel_symm (eq_symm (H.1 s h')) r))⟩

theorem Rel_trans {p q s : K.P} {h : K.le q p} {h' : K.le s q} {F : CodePresheaf K p}
    {G : CodePresheaf K q} {J : CodePresheaf K s} (H₁ : Rel h F G) (H₂ : Rel h' G J) :
    Rel (K.trans h' h) F J := by
  refine ⟨fun t k => eq_trans (H₁.1 t (K.trans k h')) (H₂.1 t k), ?_⟩
  intro t w k k' x z r
  have e₁ := H₁.1 t (K.trans k h')
  have e₂ := H₂.1 t k
  have hx : CodeRel _ _ x x := rel_left (eq_trans e₁ e₂) r
  have r₁ : CodeRel _ _ x (coe _ _ e₁ x) := coe_rel _ _ e₁ hx
  have r₂ : CodeRel _ _ (coe _ _ e₁ x) z :=
    rel_trans (eq_symm e₁) (eq_trans e₁ e₂) (rel_symm e₁ r₁) r
  exact rel_trans (H₁.1 w (K.trans k' (K.trans k h'))) (H₂.1 w (K.trans k' k))
    (H₁.2 t w (K.trans k h') k' x _ r₁) (H₂.2 t w k k' _ z r₂)

theorem Rel_res {p q : K.P} (h : K.le q p) (F : CodePresheaf K p) : Rel h F (res h F) :=
  ⟨fun s h' => (F.c s (K.trans h' h)).2.2,
    fun s t h' h'' _ _ r => F.ρ_rel s t (K.trans h' h) h'' r⟩

theorem Rel_func {p q : K.P} {h : K.le q p} {F : CodePresheaf K p} {G₁ G₂ : CodePresheaf K q}
    (H₁ : Rel h F G₁) (H₂ : Rel h F G₂) : Rel (K.refl q) G₁ G₂ := by
  refine ⟨fun s h' => eq_trans (eq_symm (H₁.1 s h')) (H₂.1 s h'), ?_⟩
  intro s t h' h'' y₁ y₂ r
  have e₁ := H₁.1 s h'
  have e₂ := H₂.1 s h'
  have e₁₂ : CodeEq (G₁.c s h') (G₂.c s h') := eq_trans (eq_symm e₁) e₂
  have hy : CodeRel _ _ y₁ y₁ := rel_left e₁₂ r
  have r₁ : CodeRel _ _ (coeBack _ _ e₁ y₁) y₁ := coeBack_rel _ _ e₁ hy
  have r₂ : CodeRel _ _ (coeBack _ _ e₁ y₁) y₂ := rel_trans e₁ e₁₂ r₁ r
  have f₁ := H₁.1 t (K.trans h'' h')
  have f₂ := H₂.1 t (K.trans h'' h')
  exact rel_trans (eq_symm f₁) f₂ (rel_symm f₁ (H₁.2 s t h' h'' _ y₁ r₁))
    (H₂.2 s t h' h'' _ y₂ r₂)

end CodePresheaf

section Universe

variable {Γ Δ : Ctx K}

/-- The universe: presheaves of codes. -/
def Ty.U (Γ : Ctx K) : Ty Γ where
  V := fun p _ => CodePresheaf K p
  R := fun {_ _ h _ _} _ F G => CodePresheaf.Rel h F G
  R_refl := fun _ _ F => CodePresheaf.Rel_refl F
  R_symm := fun H => CodePresheaf.Rel_symm H
  R_trans := fun H₁ H₂ => CodePresheaf.Rel_trans H₁ H₂
  res := fun {_ _ h _ _} _ F => CodePresheaf.res h F
  res_R := fun {_ _ h _ _} _ F => CodePresheaf.Rel_res h F
  R_func := fun H₁ H₂ => CodePresheaf.Rel_func H₁ H₂

/-- The code of a term of the universe at its own stage. -/
abbrev Tm.cd (T : Tm Γ (Ty.U Γ)) (p : K.P) (γ : Γ.V p) : CodedSetoid.{u} :=
  (T.V p γ).c p (K.refl p)

/-- The restriction function of a term of the universe from `p` to a later stage. -/
abbrev Tm.rho (T : Tm Γ (Ty.U Γ)) {p q : K.P} (h : K.le q p) (γ : Γ.V p) :
    (T.cd p γ).carrier → ((T.V p γ).c q h).carrier :=
  (T.V p γ).ρ p q (K.refl p) h

/-- The code equality that the naturality of a term of the universe gives along an edge. -/
theorem Tm.cd_eq (T : Tm Γ (Ty.U Γ)) {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q}
    (r : Γ.R h γ γ') : CodeEq ((T.V p γ).c q h) (T.cd q γ') :=
  (T.R r).1 q (K.refl q)

/-- The decoding of a term of the universe: the elements of its code at each stage; `y` is a
restriction of `x` when it is related to the restriction of `x` by the presheaf of codes. -/
noncomputable def ElCode (T : Tm Γ (Ty.U Γ)) : Ty Γ where
  V := fun p γ => ULift.{u + 1} {x : (T.cd p γ).carrier // CodeRel (T.cd p γ) (T.cd p γ) x x}
  R := fun {p q h γ γ'} _ x y => CodeRel ((T.V p γ).c q h) (T.cd q γ') (T.rho h γ x.down.1) y.down.1
  R_refl := fun p γ x => (T.V p γ).ρ_refl p (K.refl p) x.down.2
  R_symm := fun {p γ γ' r x y} H => by
    have e := T.cd_eq r
    have hx := (T.V p γ).ρ_refl p (K.refl p) x.down.2
    have r₁ : CodeRel _ _ x.down.1 y.down.1 :=
      rel_trans (T.cd p γ).2.2 e (rel_symm (T.cd p γ).2.2 hx) H
    exact rel_trans (T.cd p γ').2.2 (eq_symm e) ((T.V p γ').ρ_refl p (K.refl p) y.down.2)
      (rel_symm e r₁)
  R_trans := fun {p q s h h' γ₁ γ₂ γ₃ r₁ r₂ x y z} H₁ H₂ => by
    have n := (T.R r₁).2 q s (K.refl q) h' _ _ H₁
    have t := (T.V p γ₁).ρ_trans p q s (K.refl p) h h' x.down.2
    exact rel_trans ((T.V p γ₁).c s (K.trans h' h)).2.2
      (eq_trans ((T.R r₁).1 s h') (T.cd_eq r₂)) (rel_symm ((T.V p γ₁).c s _).2.2 t)
      (rel_trans ((T.R r₁).1 s h') (T.cd_eq r₂) n H₂)
  res := fun {p q h γ γ'} r x =>
    ⟨⟨coe _ _ (T.cd_eq r) (T.rho h γ x.down.1),
      rel_right (T.cd_eq r) (coe_rel _ _ (T.cd_eq r)
        ((T.V p γ).ρ_rel p q (K.refl p) h x.down.2))⟩⟩
  res_R := fun {p q h γ γ'} r x =>
    coe_rel _ _ (T.cd_eq r) ((T.V p γ).ρ_rel p q (K.refl p) h x.down.2)
  R_func := fun {p q h γ γ₁ γ₂ r₁ r₂ x y₁ y₂} H₁ H₂ => by
    have e₁ := T.cd_eq r₁
    have e₂ := T.cd_eq r₂
    have r₃ : CodeRel _ _ y₁.down.1 y₂.down.1 :=
      rel_trans (eq_symm e₁) e₂ (rel_symm e₁ H₁) H₂
    exact rel_trans (T.cd q γ₁).2.2 (eq_trans (eq_symm e₁) e₂)
      ((T.V q γ₁).ρ_refl q (K.refl q) y₁.down.2) r₃

end Universe

end Sheaf
