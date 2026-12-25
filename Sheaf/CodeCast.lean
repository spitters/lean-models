/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Code

/-!
# The cast along an equality of codes

`Code.castSpec a b h` gives the casts between the carriers of two equal codes in both directions, by recursion on the codes,
together with their coherence: an element of `a` is related to its cast (`Code.coe_rel`), and an element of `b` to its
backward cast (`Code.coeBack_rel`). On a product the cast conjugates by the casts of the domain and of the codomains; on a
sum of pairs it casts the components; on a binary sum it goes by cases; on an indexed W-type it is the map of trees along
the casts of the shapes, forward, and of the positions, backward (`Code.castIW`).

* `Code.coe_refl`: the cast along an equality of a code with itself is related to the identity.
* `Code.coe_trans`: casts compose, up to the relation.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid

namespace Code

/-- A cast between the carriers of two codes in both directions, coherent with the
heterogeneous relation. -/
abbrev CastSpec {A B : Type u} (a : Code A) (b : Code B) : Type u :=
  {p : (A → B) × (B → A) // (∀ x, a.rel a x x → a.rel b x (p.1 x)) ∧
    ∀ y, b.rel b y y → a.rel b (p.2 y) y}

/-- The cast on `unit`. -/
def castUnit : CastSpec Code.unit Code.unit :=
  ⟨(fun x => x, fun x => x), fun _ h => h, fun _ h => h⟩

/-- The cast on `prop`. -/
def castProp : CastSpec Code.prop Code.prop :=
  ⟨(fun x => x, fun x => x), fun _ h => h, fun _ h => h⟩

/-- The cast on embedded setoids: the cast along their equality. -/
def castEmbed {X Y : SmallSetoid.{u}} (h : X = Y) : CastSpec (Code.embed X) (Code.embed Y) :=
  ⟨(_root_.cast (congrArg SmallSetoid.carrier h), _root_.cast (congrArg SmallSetoid.carrier h.symm)),
    fun _ _ => ⟨h, Y.eqv_refl _⟩,
    fun y _ => by subst h; exact ⟨rfl, X.eqv_refl y⟩⟩

section Dep

variable {A A' : Type u} {D : A → Prop} {B : (x : A) → D x → Type u} {S : Code A}
  {T : (x : A) → (d : D x) → Code (B x d)} {D' : A' → Prop} {B' : (x : A') → D' x → Type u}
  {S' : Code A'} {T' : (x : A') → (d : D' x) → Code (B' x d)}

/-- The cast on products: conjugation by the casts of the domain and of the codomains. -/
noncomputable def castPi (cS : S.eq S' → CastSpec S S')
    (cT : ∀ x d x' d', (T x d).eq (T' x' d') → CastSpec (T x d) (T' x' d'))
    (h : (Code.pi D S T).eq (Code.pi D' S' T')) : CastSpec (Code.pi D S T) (Code.pi D' S' T') :=
  have e : S.eq S' := h.1
  have hD : ∀ x, D x ↔ S.rel S x x := h.2.1
  have hD' : ∀ x', D' x' ↔ S'.rel S' x' x' := h.2.2.1
  have hf : ∀ x x' d d', S.rel S' x x' → (T x d).eq (T' x' d') := h.2.2.2.1
  have gx : ∀ x', D' x' → S.rel S' ((cS e).1.2 x') x' :=
    fun x' d' => (cS e).2.2 x' ((hD' x').mp d')
  have dg : ∀ x', D' x' → D ((cS e).1.2 x') := fun x' d' => (hD _).mpr (rel_left e (gx x' d'))
  have fx : ∀ x, D x → S.rel S' x ((cS e).1.1 x) := fun x d => (cS e).2.1 x ((hD x).mp d)
  have df : ∀ x, D x → D' ((cS e).1.1 x) := fun x d => (hD' _).mpr (rel_right e (fx x d))
  ⟨(fun f x' d' => (cT _ (dg x' d') x' d' (hf _ _ _ _ (gx x' d'))).1.1 (f _ (dg x' d')),
    fun g x d => (cT x d _ (df x d) (hf _ _ _ _ (fx x d))).1.2 (g _ (df x d))),
   fun _f hfg x x' d d' r =>
    have ry := gx x' d'
    have rxy : S.rel S _ _ := rel_trans e (eq_symm e) r (rel_symm e ry)
    have e₁ := hf x x' d d' r
    have e₂ := hf _ x' (dg x' d') d' ry
    rel_trans (eq_trans e₁ (eq_symm e₂)) e₂ (hfg x _ d (dg x' d') rxy)
      ((cT _ (dg x' d') x' d' e₂).2.1 _ (hfg _ _ (dg x' d') (dg x' d') (rel_left e ry))),
   fun _g hg x x' d d' r =>
    have rz := fx x d
    have e₁ := hf x _ d (df x d) rz
    have e₂ := hf x x' d d' r
    rel_trans e₁ (eq_trans (eq_symm e₁) e₂)
      ((cT x d _ (df x d) e₁).2.2 _ (hg _ _ (df x d) (df x d) (rel_right e rz)))
      (hg _ x' (df x d) d' (rel_trans (eq_symm e) e (rel_symm e rz) r))⟩

/-- The cast on sums of pairs: componentwise. -/
noncomputable def castSigma (cS : S.eq S' → CastSpec S S')
    (cT : ∀ x d x' d', (T x d).eq (T' x' d') → CastSpec (T x d) (T' x' d'))
    (h : (Code.sigma D S T).eq (Code.sigma D' S' T')) :
    CastSpec (Code.sigma D S T) (Code.sigma D' S' T') :=
  have e : S.eq S' := h.1
  have hD : ∀ x, D x ↔ S.rel S x x := h.2.1
  have hD' : ∀ x', D' x' ↔ S'.rel S' x' x' := h.2.2.1
  have hf : ∀ x x' d d', S.rel S' x x' → (T x d).eq (T' x' d') := h.2.2.2.1
  have gx : ∀ x', D' x' → S.rel S' ((cS e).1.2 x') x' :=
    fun x' d' => (cS e).2.2 x' ((hD' x').mp d')
  have dg : ∀ x', D' x' → D ((cS e).1.2 x') := fun x' d' => (hD _).mpr (rel_left e (gx x' d'))
  have fx : ∀ x, D x → S.rel S' x ((cS e).1.1 x) := fun x d => (cS e).2.1 x ((hD x).mp d)
  have df : ∀ x, D x → D' ((cS e).1.1 x) := fun x d => (hD' _).mpr (rel_right e (fx x d))
  ⟨(fun p => ⟨_, ⟨df p.1 p.2.1.down⟩,
      (cT p.1 p.2.1.down _ (df p.1 p.2.1.down) (hf _ _ _ _ (fx p.1 p.2.1.down))).1.1 p.2.2⟩,
    fun q => ⟨_, ⟨dg q.1 q.2.1.down⟩,
      (cT _ (dg q.1 q.2.1.down) q.1 q.2.1.down (hf _ _ _ _ (gx q.1 q.2.1.down))).1.2 q.2.2⟩),
   fun p hp => ⟨fx p.1 p.2.1.down, (cT _ _ _ _ _).2.1 _ hp.2⟩,
   fun q hq => ⟨gx q.1 q.2.1.down, (cT _ _ _ _ _).2.2 _ hq.2⟩⟩

end Dep

/-- The cast on binary sums: by cases. -/
def castSum {A B A' B' : Type u} {S : Code A} {R : Code B} {S' : Code A'} {R' : Code B'}
    (cS : S.eq S' → CastSpec S S') (cR : R.eq R' → CastSpec R R')
    (h : (Code.sum S R).eq (Code.sum S' R')) : CastSpec (Code.sum S R) (Code.sum S' R') :=
  ⟨(Sum.map (cS h.1).1.1 (cR h.2).1.1, Sum.map (cS h.1).1.2 (cR h.2).1.2),
   fun s hs => by
    cases s with
    | inl x => exact (cS h.1).2.1 x hs
    | inr y => exact (cR h.2).2.1 y hs,
   fun s hs => by
    cases s with
    | inl x => exact (cS h.1).2.2 x hs
    | inr y => exact (cR h.2).2.2 y hs⟩

/-- The cast on identity types: the identity of `PUnit`. -/
def castId {A A' : Type u} {S : Code A} {x y : A} {S' : Code A'} {x' y' : A'}
    (h : (Code.id S x y).eq (Code.id S' x' y')) : CastSpec (Code.id S x y) (Code.id S' x' y') :=
  ⟨(fun u => u, fun u => u), fun _ hu => hu, fun _ hv =>
    rel_trans h.1 (eq_symm h.1) (rel_trans h.1 (eq_right h.1) h.2.1 hv) (rel_symm h.1 h.2.2)⟩

/-- The cast on quotients: the cast of the underlying codes. -/
def castQuot {A A' : Type u} {S : Code A} {R : A → A → Prop} {S' : Code A'} {R' : A' → A' → Prop}
    (cS : S.eq S' → CastSpec S S') (h : (Code.quot S R).eq (Code.quot S' R')) :
    CastSpec (Code.quot S R) (Code.quot S' R') :=
  ⟨((cS h.1).1.1, (cS h.1).1.2),
    fun x hx => ⟨hx.1, x, .refl x, (cS h.1).2.1 x hx.1⟩,
    fun y hy => ⟨rel_left h.1 ((cS h.1).2.2 y hy.1), _, .refl _, (cS h.1).2.2 y hy.1⟩⟩

section IW

variable {S S' : Type u} {sc : Code S} {sc' : Code S'} {A : S → Type u} {A' : S' → Type u}
  {D : ∀ s, A s → Prop} {D' : ∀ s, A' s → Prop} {B : ∀ s (x : A s), D s x → Type u}
  {B' : ∀ s (x : A' s), D' s x → Type u} {a : ∀ s, Code (A s)} {a' : ∀ s, Code (A' s)}
  {b : ∀ s x (d : D s x), Code (B s x d)} {b' : ∀ s x (d : D' s x), Code (B' s x d)}
  {E : ∀ s x (d : D s x), B s x d → Prop} {E' : ∀ s x (d : D' s x), B' s x d → Prop}
  {nxt : ∀ s x (d : D s x), B s x d → S} {nxt' : ∀ s x (d : D' s x), B' s x d → S'}
  {ρA : ∀ s₁ s₂, A s₁ → A s₂ → Prop} {ρA' : ∀ s₁ s₂, A' s₁ → A' s₂ → Prop}
  {ρB : ∀ s₁ (x₁ : A s₁) (d₁ : D s₁ x₁) s₂ (x₂ : A s₂) (d₂ : D s₂ x₂), B s₁ x₁ d₁ → B s₂ x₂ d₂ → Prop}
  {ρB' : ∀ s₁ (x₁ : A' s₁) (d₁ : D' s₁ x₁) s₂ (x₂ : A' s₂) (d₂ : D' s₂ x₂),
    B' s₁ x₁ d₁ → B' s₂ x₂ d₂ → Prop}
  {s₀ : S} {s₀' : S'}

/-- The cast on indexed W-types: the map of trees along the casts of the shapes, forward, and of the positions,
backward. The cast of a natural tree is natural, since equal codes have the same relations of restriction on
related shapes and positions. -/
noncomputable def castIW (kA : ∀ s s', (a s).eq (a' s') → CastSpec (a s) (a' s'))
    (kB : ∀ s x d s' x' d', (b s x d).eq (b' s' x' d') → CastSpec (b s x d) (b' s' x' d'))
    (h : (Code.iw sc D a b E nxt ρA ρB s₀).eq (Code.iw sc' D' a' b' E' nxt' ρA' ρB' s₀')) :
    CastSpec (Code.iw sc D a b E nxt ρA ρB s₀) (Code.iw sc' D' a' b' E' nxt' ρA' ρB' s₀') :=
  have e : sc.eq sc' := h.eS
  have eA : ∀ s s', sc.rel sc' s s' → (a s).eq (a' s') :=
    fun s s' r => h.eA s s' (rel_left e r) (rel_right e r) r
  have eB : ∀ s s' x x' d d', sc.rel sc' s s' → (a s).rel (a' s') x x' → (b s x d).eq (b' s' x' d') :=
    fun s s' x x' d d' r rx => h.eB s s' x x' d d' (rel_left e r) (rel_right e r) r rx
  -- forward
  have fAr : ∀ s s' (r : sc.rel sc' s s') x, D s x → (a s).rel (a' s') x ((kA s s' (eA s s' r)).1.1 x) :=
    fun s s' r x d => (kA s s' (eA s s' r)).2.1 x ((h.dA s x).mp d)
  have fD : ∀ s s' (r : sc.rel sc' s s') x, D s x → D' s' ((kA s s' (eA s s' r)).1.1 x) :=
    fun s s' r x d => (h.dA' _ _).mpr (rel_right (eA s s' r) (fAr s s' r x d))
  have fBr : ∀ s s' (r : sc.rel sc' s s') x (d : D s x) y', E' s' _ (fD s s' r x d) y' →
      (b s x d).rel (b' s' _ (fD s s' r x d))
        ((kB s x d s' _ (fD s s' r x d) (eB _ _ _ _ _ _ r (fAr s s' r x d))).1.2 y') y' :=
    fun s s' r x d y' e' => (kB s x d s' _ (fD s s' r x d) (eB _ _ _ _ _ _ r (fAr s s' r x d))).2.2 y'
      ((h.dB' _ _ _ _).mp e')
  have fE : ∀ s s' (r : sc.rel sc' s s') x (d : D s x) y', E' s' _ (fD s s' r x d) y' →
      E s x d ((kB s x d s' _ (fD s s' r x d) (eB _ _ _ _ _ _ r (fAr s s' r x d))).1.2 y') :=
    fun s s' r x d y' e' => (h.dB _ _ _ _).mpr
      (rel_left (eB _ _ _ _ _ _ r (fAr s s' r x d)) (fBr s s' r x d y' e'))
  have fN : ∀ s s' (r : sc.rel sc' s s') x (d : D s x) y', E' s' _ (fD s s' r x d) y' →
      sc.rel sc' (nxt s x d ((kB s x d s' _ (fD s s' r x d) (eB _ _ _ _ _ _ r (fAr s s' r x d))).1.2 y'))
        (nxt' s' _ (fD s s' r x d) y') :=
    fun s s' r x d y' e' => h.nx s s' x _ d _ _ _ (rel_left e r) (rel_right e r) r (fAr s s' r x d)
      (fE s s' r x d y' e') e' (fBr s s' r x d y' e')
  -- backward
  have gAr : ∀ s' s (r : sc.rel sc' s s') x', D' s' x' →
      (a s).rel (a' s') ((kA s s' (eA s s' r)).1.2 x') x' :=
    fun s' s r x' d' => (kA s s' (eA s s' r)).2.2 x' ((h.dA' s' x').mp d')
  have gD : ∀ s' s (r : sc.rel sc' s s') x', D' s' x' → D s ((kA s s' (eA s s' r)).1.2 x') :=
    fun s' s r x' d' => (h.dA _ _).mpr (rel_left (eA s s' r) (gAr s' s r x' d'))
  have gBr : ∀ s' s (r : sc.rel sc' s s') x' (d' : D' s' x') y, E s _ (gD s' s r x' d') y →
      (b s _ (gD s' s r x' d')).rel (b' s' x' d') y
        ((kB s _ (gD s' s r x' d') s' x' d' (eB _ _ _ _ _ _ r (gAr s' s r x' d'))).1.1 y) :=
    fun s' s r x' d' y ey => (kB s _ (gD s' s r x' d') s' x' d' (eB _ _ _ _ _ _ r (gAr s' s r x' d'))).2.1 y
      ((h.dB _ _ _ _).mp ey)
  have gE : ∀ s' s (r : sc.rel sc' s s') x' (d' : D' s' x') y, E s _ (gD s' s r x' d') y →
      E' s' x' d' ((kB s _ (gD s' s r x' d') s' x' d' (eB _ _ _ _ _ _ r (gAr s' s r x' d'))).1.1 y) :=
    fun s' s r x' d' y ey => (h.dB' _ _ _ _).mpr
      (rel_right (eB _ _ _ _ _ _ r (gAr s' s r x' d')) (gBr s' s r x' d' y ey))
  have gN : ∀ s' s (r : sc.rel sc' s s') x' (d' : D' s' x') y, E s _ (gD s' s r x' d') y →
      sc.rel sc' (nxt s _ (gD s' s r x' d') y)
        (nxt' s' x' d' ((kB s _ (gD s' s r x' d') s' x' d' (eB _ _ _ _ _ _ r (gAr s' s r x' d'))).1.1 y)) :=
    fun s' s r x' d' y ey => h.nx s s' _ x' _ d' _ _ (rel_left e r) (rel_right e r) r (gAr s' s r x' d')
      ey (gE s' s r x' d' y ey) (gBr s' s r x' d' y ey)
  ⟨(WT.map (sc.rel sc') (fun s s' r => (kA s s' (eA s s' r)).1.1) fD
      (fun s s' r x d => (kB s x d s' _ (fD s s' r x d) (eB _ _ _ _ _ _ r (fAr s s' r x d))).1.2) fE fN h.ix,
    WT.map (fun s' s => sc.rel sc' s s') (fun s' s r => (kA s s' (eA s s' r)).1.2) gD
      (fun s' s r x' d' => (kB s _ (gD s' s r x' d') s' x' d' (eB _ _ _ _ _ _ r (gAr s' s r x' d'))).1.1)
      gE gN h.ix),
   fun T hT => ⟨IWRel.map_right (rs₀ := sc.rel sc) (ra₀ := fun s s' => (a s).rel (a s'))
      (rb₀ := fun s x d s' x' d' => (b s x d).rel (b s' x' d')) (rs₁ := sc.rel sc')
      (ra := fun s s' => (a s).rel (a' s')) (rb := fun s x d s' x' d' => (b s x d).rel (b' s' x' d'))
      (fun _ _ _ k r => rel_trans (eq_trans e (eq_symm e)) e k r)
      (fun s₁ s s' r _ x d k₁ k₂ =>
        have r₁ : sc.rel sc' s₁ s' := rel_trans (eq_trans e (eq_symm e)) e k₁ r
        rel_trans (eq_trans (eA s₁ s' r₁) (eq_symm (eA s s' r))) (eA s s' r) k₂ (fAr s s' r x d))
      (fun s₁ s s' r x₀ d₀ x d _ y' k₁ k₂ _ e' hy =>
        have r₁ : sc.rel sc' s₁ s' := rel_trans (eq_trans e (eq_symm e)) e k₁ r
        have rx : (a s₁).rel (a' s') x₀ _ :=
          rel_trans (eq_trans (eA s₁ s' r₁) (eq_symm (eA s s' r))) (eA s s' r) k₂ (fAr s s' r x d)
        have E₂ := eB _ _ _ _ d (fD s s' r x d) r (fAr s s' r x d)
        rel_trans (eB _ _ _ _ d₀ (fD s s' r x d) r₁ rx) (eq_symm E₂) hy
          (rel_symm E₂ (fBr s s' r x d y' e')))
      T T h.ix hT.1, hT.2.1,
     IWRel.map_map
      (fun s₁ s₂ s₁' s₂' r₁ r₂ x₁ x₂ d₁ d₂ ρ =>
        (h.rA s₁ s₂ s₁' s₂' x₁ x₂ _ _ (rel_left e r₁) (rel_left e r₂) (rel_right e r₁) (rel_right e r₂)
          r₁ r₂ d₁ d₂ (fD _ _ r₁ x₁ d₁) (fD _ _ r₂ x₂ d₂) (fAr _ _ r₁ x₁ d₁) (fAr _ _ r₂ x₂ d₂)).mp ρ)
      (fun s₁ s₂ s₁' s₂' r₁ r₂ x₁ x₂ d₁ d₂ y₁' y₂' e₁' e₂' hy =>
        (h.rB s₁ s₂ s₁' s₂' x₁ x₂ _ _ d₁ d₂ (fD _ _ r₁ x₁ d₁) (fD _ _ r₂ x₂ d₂) _ _ y₁' y₂'
          (rel_left e r₁) (rel_left e r₂) (rel_right e r₁) (rel_right e r₂) r₁ r₂
          (fAr _ _ r₁ x₁ d₁) (fAr _ _ r₂ x₂ d₂) (fE _ _ r₁ x₁ d₁ y₁' e₁') (fE _ _ r₂ x₂ d₂ y₂' e₂') e₁' e₂'
          (fBr _ _ r₁ x₁ d₁ y₁' e₁') (fBr _ _ r₂ x₂ d₂ y₂' e₂')).mpr hy)
      T T h.ix h.ix hT.2.1⟩,
   fun T' hT' => ⟨IWRel.symm (rs := fun s' s => sc.rel sc' s s')
      (ra := fun s' s x' x => (a s).rel (a' s') x x')
      (rb := fun s' x' d' s x d y' y => (b s x d).rel (b' s' x' d') y y')
      (fun _ _ r => r) (fun _ _ _ _ _ r => r) (fun _ _ _ _ _ _ _ _ _ _ r => r)
      (IWRel.map_right (rs₀ := sc'.rel sc') (ra₀ := fun s s' => (a' s).rel (a' s'))
        (rb₀ := fun s x d s' x' d' => (b' s x d).rel (b' s' x' d'))
        (rs := fun s' s => sc.rel sc' s s') (rs₁ := fun s' s => sc.rel sc' s s')
        (ra := fun s' s x' x => (a s).rel (a' s') x x')
        (rb := fun s' x' d' s x d y' y => (b s x d).rel (b' s' x' d') y y')
        (cA := fun s' s r => (kA s s' (eA s s' r)).1.2) (cD := gD)
        (cB := fun s' s r x' d' =>
          (kB s _ (gD s' s r x' d') s' x' d' (eB _ _ _ _ _ _ r (gAr s' s r x' d'))).1.1)
        (fun _ _ _ k r => rel_trans e (eq_right e) r (rel_symm (eq_right e) k))
        (fun s₁' s' s r _ x' d' k₁ k₂ =>
          have r₁ : sc.rel sc' s s₁' := rel_trans e (eq_right e) r (rel_symm (eq_right e) k₁)
          have ee := eq_trans (eq_symm (eA s s₁' r₁)) (eA s s' r)
          rel_trans (eA s s' r) (eq_symm ee) (gAr s' s r x' d') (rel_symm ee k₂))
        (fun s₁' s' s r x₀' d₀' x' d' _ y k₁ k₂ _ ey hy =>
          have r₁ : sc.rel sc' s s₁' := rel_trans e (eq_right e) r (rel_symm (eq_right e) k₁)
          have ee := eq_trans (eq_symm (eA s s₁' r₁)) (eA s s' r)
          have rx : (a s).rel (a' s₁') _ x₀' :=
            rel_trans (eA s s' r) (eq_symm ee) (gAr s' s r x' d') (rel_symm ee k₂)
          have E₁ := eB _ _ _ _ (gD s' s r x' d') d₀' r₁ rx
          rel_trans (eq_symm E₁) (eB _ _ _ _ (gD s' s r x' d') d' r (gAr s' s r x' d'))
            (rel_symm E₁ hy) (gBr s' s r x' d' y ey))
        T' T' h.ix hT'.1),
     IWRel.map_map
      (fun s₁' s₂' s₁ s₂ r₁ r₂ x₁' x₂' d₁' d₂' ρ =>
        (h.rA s₁ s₂ s₁' s₂' _ _ x₁' x₂' (rel_left e r₁) (rel_left e r₂) (rel_right e r₁) (rel_right e r₂)
          r₁ r₂ (gD _ _ r₁ x₁' d₁') (gD _ _ r₂ x₂' d₂') d₁' d₂' (gAr _ _ r₁ x₁' d₁')
          (gAr _ _ r₂ x₂' d₂')).mpr ρ)
      (fun s₁' s₂' s₁ s₂ r₁ r₂ x₁' x₂' d₁' d₂' y₁ y₂ e₁ e₂ hy =>
        (h.rB s₁ s₂ s₁' s₂' _ _ x₁' x₂' (gD _ _ r₁ x₁' d₁') (gD _ _ r₂ x₂' d₂') d₁' d₂' y₁ y₂ _ _
          (rel_left e r₁) (rel_left e r₂) (rel_right e r₁) (rel_right e r₂) r₁ r₂
          (gAr _ _ r₁ x₁' d₁') (gAr _ _ r₂ x₂' d₂') e₁ e₂ (gE _ _ r₁ x₁' d₁' y₁ e₁) (gE _ _ r₂ x₂' d₂' y₂ e₂)
          (gBr _ _ r₁ x₁' d₁' y₁ e₁) (gBr _ _ r₂ x₂' d₂' y₂ e₂)).mp hy)
      T' T' h.ix h.ix hT'.2.1, hT'.2.1⟩⟩

end IW

/-- The cast between two equal codes, by recursion on the first and cases on the second. -/
noncomputable def castSpec {A : Type u} (a : Code A) : {B : Type u} → (b : Code B) → a.eq b →
    CastSpec a b :=
  Code.rec (motive := fun _ a => {B : Type u} → (b : Code B) → a.eq b → CastSpec a b)
    (fun {_} b =>
      Code.casesOn (motive := fun _ b => (Code.unit).eq b → CastSpec (Code.unit) b) b
        (fun _ => castUnit)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ h => False.elim h))
    (fun {_} b =>
      Code.casesOn (motive := fun _ b => (Code.prop).eq b → CastSpec (Code.prop) b) b
        (fun h => False.elim h)
        (fun _ => castProp)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ h => False.elim h))
    (fun X {_} b =>
      Code.casesOn (motive := fun _ b => (Code.embed X).eq b → CastSpec (Code.embed X) b) b
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => castEmbed h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ h => False.elim h))
    (fun {_} D {_} S T cS cT {_} b =>
      Code.casesOn (motive := fun _ b => (Code.pi D S T).eq b → CastSpec (Code.pi D S T) b) b
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} S' T' h => castPi (cS S') (fun x d x' d' => cT x d (T' x' d')) h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ h => False.elim h))
    (fun {_} D {_} S T cS cT {_} b =>
      Code.casesOn (motive := fun _ b => (Code.sigma D S T).eq b → CastSpec (Code.sigma D S T) b) b
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} S' T' h => castSigma (cS S') (fun x d x' d' => cT x d (T' x' d')) h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ h => False.elim h))
    (fun {_} {_} S R cS cR {_} b =>
      Code.casesOn (motive := fun _ b => (Code.sum S R).eq b → CastSpec (Code.sum S R) b) b
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} S' R' h => castSum (cS S') (cR R') h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ h => False.elim h))
    (fun {_} S x y _ {_} b =>
      Code.casesOn (motive := fun _ b => (Code.id S x y).eq b → CastSpec (Code.id S x y) b) b
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => castId h)
        (fun {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ h => False.elim h))
    (fun {_} S R cS {_} b =>
      Code.casesOn (motive := fun _ b => (Code.quot S R).eq b → CastSpec (Code.quot S R) b) b
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} S' _ h => castQuot (cS S') h)
        (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ h => False.elim h))
    (fun {_} sc {_} D {_} a b E nxt ρA ρB s₀ _ cA cB {_} c =>
      Code.casesOn (motive := fun _ c => (Code.iw sc D a b E nxt ρA ρB s₀).eq c →
        CastSpec (Code.iw sc D a b E nxt ρA ρB s₀) c) c
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ {_} a' b' _ _ _ _ _ h =>
          castIW (fun s s' => cA s (a' s')) (fun s x d s' x' d' => cB s x d (b' s' x' d')) h))
    a

/-- The cast along a code equality. -/
noncomputable def coe {A B : Type u} (a : Code A) (b : Code B) (h : a.eq b) : A → B :=
  (castSpec a b h).1.1

/-- The backward cast along a code equality. -/
noncomputable def coeBack {A B : Type u} (a : Code A) (b : Code B) (h : a.eq b) : B → A :=
  (castSpec a b h).1.2

/-- Coherence: an element is related to its cast. -/
theorem coe_rel {A B : Type u} (a : Code A) (b : Code B) (h : a.eq b) {x : A}
    (hx : a.rel a x x) : a.rel b x (coe a b h x) :=
  (castSpec a b h).2.1 x hx

/-- Coherence of the backward cast. -/
theorem coeBack_rel {A B : Type u} (a : Code A) (b : Code B) (h : a.eq b) {y : B}
    (hy : b.rel b y y) : a.rel b (coeBack a b h y) y :=
  (castSpec a b h).2.2 y hy

section Laws

variable {A B C : Type u} {a : Code A} {b : Code B} {c : Code C}

/-- The cast along a code equality of a code with itself is the identity up to the relation. -/
theorem coe_refl (h : a.eq a) {x : A} (hx : a.rel a x x) : a.rel a (coe a a h x) x :=
  rel_symm h (coe_rel a a h hx)

/-- Casts compose up to the relation. -/
theorem coe_trans (h₁ : a.eq b) (h₂ : b.eq c) (h₃ : a.eq c) {x : A} (hx : a.rel a x x) :
    c.rel c (coe b c h₂ (coe a b h₁ x)) (coe a c h₃ x) :=
  have r₁ := coe_rel a b h₁ hx
  have r₂ := coe_rel b c h₂ (rel_right h₁ r₁)
  rel_trans (eq_symm h₃) h₃ (rel_symm h₃ (rel_trans h₁ h₂ r₁ r₂)) (coe_rel a c h₃ hx)

end Laws

end Code

end Sheaf
