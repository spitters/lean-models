/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.UniverseLaws

/-!
# The universe of sheaves with gluing: the operations of the sum on elements

Let `sigma D a b` be a sum of the universe (`Sheaf/Glue/Cast.lean`). A raw element at a stage `q` has, at every
stage `s` below `q`, a first component (a raw element of `a` at `s`), a proof that it is in the domain, and a second
component (a raw element at `s` of the code of the family at the first component). This file has the pairing and
the two projections on elements, with their laws up to the relation of elements `Cd.rel`.

* `Cd.rel_trans_self`, `Cd.coh_trans`: transitivity of the relation of a code of the universe, and of the
  heterogeneous relations between the codes of a coherent family at related arguments.
* `Cd.spair`: the pair of an element `x` of `a` at `q` and an element `y` of `b q h x _` at `q`. Its value at a
  later stage `s` has the restriction of `x` and the cast of the restriction of `y` along the coherence of the
  family. `Cd.spair_el`: it is an element; `Cd.spair_snd`: its second components are related to the restrictions
  of `y`.
* `Cd.sfst`, `Cd.ssnd`: the projections, the components at the stage itself, with `Cd.sfst_el`, `Cd.ssnd_el`,
  the relations `Cd.sfst_rel`, `Cd.ssnd_rel` and the restrictions `Cd.sfst_res`, `Cd.ssnd_res`;
  `Cd.sfst_rel_res`, `Cd.ssnd_rel_res`: the projections of two elements at two stages whose restrictions to a
  common later stage are related are related there.
* `Cd.srel_intro`: extensionality, two elements whose projections are related are related.
* `Cd.spair_rel`: the pairing respects the relations. `Cd.sfst_spair`, `Cd.ssnd_spair`: the computation rules.
  `Cd.spair_eta`: an element is related to the pair of its projections. `Cd.spair_res`: the restriction of a pair
  is related to the pair of the restriction and the cast.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K] {Bs : Base.{v, u} K} [Base.Strict Bs]

namespace Cd

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}

/-! ## Transitivity in a code and in a coherent family -/

/-- The relation of a code of the universe with itself is transitive. -/
theorem rel_trans_self (oa : Ok a) {q : K.P} {h : K.le q p} {x y z : Sec.{v, u} L q h} (r : rel a a q h h x y)
    (r' : rel a a q h h y z) : rel a a q h h x z :=
  rel_trans a a a (ok_refl a oa q h) (ok_refl a oa q h) r r'

/-- Transitivity of the heterogeneous relations between the codes of a coherent family: the codes at three
arguments, at three stages, whose restrictions to a common later stage are related. -/
theorem coh_trans (hD : ∀ q h x, D q h x ↔ el a q h x) (hc : Coh a b)
    {s₁ : K.P} {h₁ : K.le s₁ p} {x₁ : Sec.{v, u} L s₁ h₁} {d₁ : D s₁ h₁ x₁}
    {s₂ : K.P} {h₂ : K.le s₂ p} {x₂ : Sec.{v, u} L s₂ h₂} {d₂ : D s₂ h₂ x₂}
    {s₃ : K.P} {h₃ : K.le s₃ p} {x₃ : Sec.{v, u} L s₃ h₃} {d₃ : D s₃ h₃ x₃}
    {t : K.P} {k₁ : K.le t s₁} {k₂ : K.le t s₂} {k₃ : K.le t s₃}
    {y₁ : Sec.{v, u} (M s₁ h₁ x₁ d₁) t k₁} {y₂ : Sec.{v, u} (M s₂ h₂ x₂ d₂) t k₂}
    {y₃ : Sec.{v, u} (M s₃ h₃ x₃ d₃) t k₃}
    (R : rel (b s₁ h₁ x₁ d₁) (b s₂ h₂ x₂ d₂) t k₁ k₂ y₁ y₂)
    (R' : rel (b s₂ h₂ x₂ d₂) (b s₃ h₃ x₃ d₃) t k₂ k₃ y₂ y₃)
    (r : rel a a t (K.trans k₁ h₁) (K.trans k₂ h₂) (rs x₁ k₁) (rs x₂ k₂))
    (r' : rel a a t (K.trans k₂ h₂) (K.trans k₃ h₃) (rs x₂ k₂) (rs x₃ k₃)) :
    rel (b s₁ h₁ x₁ d₁) (b s₃ h₃ x₃ d₃) t k₁ k₃ y₁ y₃ :=
  rel_trans _ _ _ (coh2 hD hc s₁ h₁ x₁ d₁ s₂ h₂ x₂ d₂ t k₁ k₂ r) (coh2 hD hc s₂ h₂ x₂ d₂ s₃ h₃ x₃ d₃ t k₂ k₃ r')
    R R'

/-! ## The sum -/

/-- The local values of a sum: a first component, a proof that it is in the domain, and a second component. -/
abbrev SgL (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop)
    (M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)) :
    ∀ q, K.le q p → Type (max v u) :=
  fun q h => (x : Sec.{v, u} L q h) × (d : PLift (D q h x)) × Sec.{v, u} (M q h x d.down) q (K.refl q)

section Sigma

variable (S : Base.Amalg Bs) (o : Ok (.sigma D a b))

section Pair

variable {q : K.P} {h : K.le q p}

include o in
/-- An element of the code of first components is in the domain of the sum. -/
theorem sdom {x : Sec.{v, u} L q h} (hx : el a q h x) : D q h x :=
  (o.2.1 q h x).2 hx

/-- The pair on elements. At a later stage `s` the first component is the restriction of `x` and the second is the
cast of the restriction of `y` into the code of the family at the restriction of `x`. -/
def spair (x : Sec.{v, u} L q h) (hx : el a q h x) (y : Sec.{v, u} (M q h x (sdom o hx)) q (K.refl q))
    (hy : el (b q h x (sdom o hx)) q (K.refl q) y) : Sec.{v, u} (SgL D M) q h :=
  fun s k => ⟨rs x k, ⟨sdom o (el_mono a hx s k)⟩,
    coe S (o.2.2.1 q h x (sdom o hx)) (o.2.2.1 s (K.trans k h) (rs x k) (sdom o (el_mono a hx s k)))
      (o.2.2.2 q h x (sdom o hx) s k (rs x k) (sdom o (el_mono a hx s k))
        (rel_mono a a q h h x x (el_rel a hx) s k))
      (rs y k) (el_mono _ hy s k)⟩

variable (x : Sec.{v, u} L q h) (hx : el a q h x) (y : Sec.{v, u} (M q h x (sdom o hx)) q (K.refl q))
  (hy : el (b q h x (sdom o hx)) q (K.refl q) y)

/-- The second component of a pair at a later stage is related to the restriction of the second argument. -/
theorem spair_snd (s : K.P) (k : K.le s q) :
    rel (b q h x (sdom o hx)) (b s (K.trans k h) (rs x k) (sdom o (el_mono a hx s k))) s k (K.refl s) (rs y k)
      (spair S o x hx y hy s k).2.2 :=
  coe_rel S _ _ _ _

/-- The pair of two elements is an element of the sum. -/
theorem spair_el : el (.sigma D a b) q h (spair S o x hx y hy) :=
  fun s k => ⟨coe_el S _ _ _ _, fun t kt =>
    ⟨rel_mono a a q h h x x (el_rel a hx) t (K.trans kt k),
      coh_trans o.2.1 o.2.2.2
        (rel_symm _ _ (rel_mono _ _ s k (K.refl s) _ _ (spair_snd S o x hx y hy s k) t kt))
        (spair_snd S o x hx y hy t (K.trans kt k))
        (rel_mono a a q h h x x (el_rel a hx) t (K.trans kt k))
        (rel_mono a a q h h x x (el_rel a hx) t (K.trans kt k))⟩⟩

/-- The first projection: the first component at the stage itself. -/
def sfst (z : Sec.{v, u} (SgL D M) q h) : Sec.{v, u} L q h :=
  (z q (K.refl q)).1

omit [Topology K] in
/-- The first projection is in the domain. -/
theorem sfst_dom (z : Sec.{v, u} (SgL D M) q h) : D q h (sfst z) :=
  (z q (K.refl q)).2.1.down

/-- The second projection: the second component at the stage itself. -/
def ssnd (z : Sec.{v, u} (SgL D M) q h) : Sec.{v, u} (M q h (sfst z) (sfst_dom z)) q (K.refl q) :=
  (z q (K.refl q)).2.2

include o in
/-- The first projection is an element of the code of first components. -/
theorem sfst_el (z : Sec.{v, u} (SgL D M) q h) : el a q h (sfst z) :=
  (o.2.1 q h _).1 (sfst_dom z)

variable {z z' : Sec.{v, u} (SgL D M) q h}

/-- The second projection of an element is an element of the code of the family at the first projection. -/
theorem ssnd_el (hz : el (.sigma D a b) q h z) : el (b q h (sfst z) (sfst_dom z)) q (K.refl q) (ssnd z) :=
  (hz q (K.refl q)).1

/-- The restriction of the first projection of an element is related to the first projection of the
restriction. -/
theorem sfst_res (hz : el (.sigma D a b) q h z) (s : K.P) (k : K.le s q) :
    rel a a s (K.trans k h) (K.trans k h) (rs (sfst z) k) (sfst (rs z k)) :=
  ((hz q (K.refl q)).2 s k).1

/-- The restriction of the second projection of an element is related to the second projection of the
restriction. -/
theorem ssnd_res (hz : el (.sigma D a b) q h z) (s : K.P) (k : K.le s q) :
    rel (b q h (sfst z) (sfst_dom z)) (b s (K.trans k h) (sfst (rs z k)) (sfst_dom (rs z k))) s k (K.refl s)
      (rs (ssnd z) k) (ssnd (rs z k)) :=
  ((hz q (K.refl q)).2 s k).2

include o in
/-- The first projections of two related elements are related. -/
theorem sfst_rel (hz : el (.sigma D a b) q h z) (hz' : el (.sigma D a b) q h z')
    (R : rel (.sigma D a b) (.sigma D a b) q h h z z') : rel a a q h h (sfst z) (sfst z') :=
  sigma_rel_fst (ok_refl _ o q h) hz hz' R

include o in
/-- The second projections of two related elements are related, between the codes of the family at the first
projections. -/
theorem ssnd_rel (hz : el (.sigma D a b) q h z) (hz' : el (.sigma D a b) q h z')
    (R : rel (.sigma D a b) (.sigma D a b) q h h z z') :
    rel (b q h (sfst z) (sfst_dom z)) (b q h (sfst z') (sfst_dom z')) q (K.refl q) (K.refl q) (ssnd z) (ssnd z') :=
  sigma_rel_snd o o (ok_refl _ o q h) hz hz' R

end Pair

/-! ### Projections across stages -/

section Cross

variable {u : K.P} {hu : K.le u p} {u' : K.P} {hu' : K.le u' p} {z : Sec.{v, u} (SgL D M) u hu}
  {z' : Sec.{v, u} (SgL D M) u' hu'} (hz : el (.sigma D a b) u hu z) (hz' : el (.sigma D a b) u' hu' z')
  {w : K.P} {kw : K.le w u} {kw' : K.le w u'}
  (R : rel (.sigma D a b) (.sigma D a b) w (K.trans kw hu) (K.trans kw' hu') (rs z kw) (rs z' kw'))

include o hz hz' R in
/-- The first projections of two elements at two stages, whose restrictions to a common later stage are related,
are related there. -/
theorem sfst_rel_res :
    rel a a w (K.trans kw hu) (K.trans kw' hu') (rs (sfst z) kw) (rs (sfst z') kw') :=
  rel_trans_self o.1 (sfst_res hz w kw)
    (rel_trans_self o.1 (sfst_rel o (el_mono _ hz w kw) (el_mono _ hz' w kw') R)
      (rel_symm a a (sfst_res hz' w kw')))

include o hz hz' R in
/-- The second projections of two elements at two stages, whose restrictions to a common later stage are related,
are related there. -/
theorem ssnd_rel_res :
    rel (b u hu (sfst z) (sfst_dom z)) (b u' hu' (sfst z') (sfst_dom z')) w kw kw' (rs (ssnd z) kw)
      (rs (ssnd z') kw') :=
  coh_trans o.2.1 o.2.2.2 (ssnd_res hz w kw)
    (coh_trans o.2.1 o.2.2.2 (ssnd_rel o (el_mono _ hz w kw) (el_mono _ hz' w kw') R)
      (rel_symm _ _ (ssnd_res hz' w kw'))
      (sfst_rel o (el_mono _ hz w kw) (el_mono _ hz' w kw') R) (rel_symm a a (sfst_res hz' w kw')))
    (sfst_res hz w kw)
    (rel_trans_self o.1 (sfst_rel o (el_mono _ hz w kw) (el_mono _ hz' w kw') R)
      (rel_symm a a (sfst_res hz' w kw')))

end Cross

/-! ### Extensionality and the laws of the pair -/

section Laws

variable {q : K.P} {h : K.le q p}

include o in
/-- The components of two elements with related projections are related at every two stages, after restriction to
a common later stage. -/
theorem srel_cross {z z' : Sec.{v, u} (SgL D M) q h} (hz : el (.sigma D a b) q h z)
    (hz' : el (.sigma D a b) q h z') (r₁ : rel a a q h h (sfst z) (sfst z'))
    (r₂ : rel (b q h (sfst z) (sfst_dom z)) (b q h (sfst z') (sfst_dom z')) q (K.refl q) (K.refl q) (ssnd z)
      (ssnd z'))
    (s₁ : K.P) (k₁ : K.le s₁ q) (s₂ : K.P) (k₂ : K.le s₂ q) (t : K.P) (j₁ : K.le t s₁) (j₂ : K.le t s₂) :
    rel a a t (K.trans j₁ (K.trans k₁ h)) (K.trans j₂ (K.trans k₂ h)) (rs (z s₁ k₁).1 j₁) (rs (z' s₂ k₂).1 j₂) ∧
    rel (b s₁ (K.trans k₁ h) (z s₁ k₁).1 (z s₁ k₁).2.1.down) (b s₂ (K.trans k₂ h) (z' s₂ k₂).1 (z' s₂ k₂).2.1.down)
      t j₁ j₂ (rs (z s₁ k₁).2.2 j₁) (rs (z' s₂ k₂).2.2 j₂) := by
  have A₁ : rel a a t (K.trans j₁ (K.trans k₁ h)) (K.trans (K.trans j₁ k₁) h) (rs (z s₁ k₁).1 j₁)
      (rs (sfst z) (K.trans j₁ k₁)) :=
    rel_symm a a (rel_mono a a s₁ _ _ _ _ (sfst_res hz s₁ k₁) t j₁)
  have A₂ : rel a a t (K.trans (K.trans j₁ k₁) h) (K.trans (K.trans j₁ k₁) h) (rs (sfst z) (K.trans j₁ k₁))
      (rs (sfst z') (K.trans j₁ k₁)) :=
    rel_mono a a q h h _ _ r₁ t (K.trans j₁ k₁)
  have A₃ : rel a a t (K.trans (K.trans j₁ k₁) h) (K.trans j₂ (K.trans k₂ h)) (rs (sfst z') (K.trans j₁ k₁))
      (rs (z' s₂ k₂).1 j₂) :=
    rel_mono a a s₂ _ _ _ _ (sfst_res hz' s₂ k₂) t j₂
  have B₁ : rel (b s₁ (K.trans k₁ h) (z s₁ k₁).1 (z s₁ k₁).2.1.down) (b q h (sfst z) (sfst_dom z)) t j₁
      (K.trans j₁ k₁) (rs (z s₁ k₁).2.2 j₁) (rs (ssnd z) (K.trans j₁ k₁)) :=
    rel_symm _ _ (rel_mono _ _ s₁ k₁ (K.refl s₁) _ _ (ssnd_res hz s₁ k₁) t j₁)
  have B₂ : rel (b q h (sfst z) (sfst_dom z)) (b q h (sfst z') (sfst_dom z')) t (K.trans j₁ k₁) (K.trans j₁ k₁)
      (rs (ssnd z) (K.trans j₁ k₁)) (rs (ssnd z') (K.trans j₁ k₁)) :=
    rel_mono _ _ q (K.refl q) (K.refl q) _ _ r₂ t (K.trans j₁ k₁)
  have B₃ : rel (b q h (sfst z') (sfst_dom z')) (b s₂ (K.trans k₂ h) (z' s₂ k₂).1 (z' s₂ k₂).2.1.down) t
      (K.trans j₁ k₁) j₂ (rs (ssnd z') (K.trans j₁ k₁)) (rs (z' s₂ k₂).2.2 j₂) :=
    rel_mono _ _ s₂ k₂ (K.refl s₂) _ _ (ssnd_res hz' s₂ k₂) t j₂
  exact ⟨rel_trans_self o.1 A₁ (rel_trans_self o.1 A₂ A₃),
    coh_trans o.2.1 o.2.2.2 B₁ (coh_trans o.2.1 o.2.2.2 B₂ B₃ A₂ A₃) A₁ (rel_trans_self o.1 A₂ A₃)⟩

include o in
/-- Extensionality of the sum: two elements whose first projections are related and whose second projections are
related, between the codes of the family at the first projections, are related. -/
theorem srel_intro {z z' : Sec.{v, u} (SgL D M) q h} (hz : el (.sigma D a b) q h z)
    (hz' : el (.sigma D a b) q h z') (r₁ : rel a a q h h (sfst z) (sfst z'))
    (r₂ : rel (b q h (sfst z) (sfst_dom z)) (b q h (sfst z') (sfst_dom z')) q (K.refl q) (K.refl q) (ssnd z)
      (ssnd z')) : rel (.sigma D a b) (.sigma D a b) q h h z z' :=
  Loc.unit fun s k t kt =>
    ⟨srel_cross o hz hz' r₁ r₂ s k t (K.trans kt k) t kt (K.refl t),
      srel_cross o hz hz' r₁ r₂ t (K.trans kt k) s k t (K.refl t) kt⟩

variable (x : Sec.{v, u} L q h) (hx : el a q h x) (y : Sec.{v, u} (M q h x (sdom o hx)) q (K.refl q))
  (hy : el (b q h x (sdom o hx)) q (K.refl q) y)

/-- The first projection of a pair is related to the first argument. -/
theorem sfst_spair : rel a a q h h (sfst (spair S o x hx y hy)) x :=
  el_rel a hx

/-- The second projection of a pair is related to the second argument. -/
theorem ssnd_spair :
    rel (b q h (sfst (spair S o x hx y hy)) (sfst_dom (spair S o x hx y hy))) (b q h x (sdom o hx)) q (K.refl q)
      (K.refl q) (ssnd (spair S o x hx y hy)) y :=
  rel_symm _ _ (spair_snd S o x hx y hy q (K.refl q))

/-- The pairing respects the relations: two pairs with related first arguments and with second arguments related
between the codes of the family at the first arguments are related. -/
theorem spair_rel (x' : Sec.{v, u} L q h) (hx' : el a q h x')
    (y' : Sec.{v, u} (M q h x' (sdom o hx')) q (K.refl q)) (hy' : el (b q h x' (sdom o hx')) q (K.refl q) y')
    (r : rel a a q h h x x')
    (R : rel (b q h x (sdom o hx)) (b q h x' (sdom o hx')) q (K.refl q) (K.refl q) y y') :
    rel (.sigma D a b) (.sigma D a b) q h h (spair S o x hx y hy) (spair S o x' hx' y' hy') :=
  srel_intro o (spair_el S o x hx y hy) (spair_el S o x' hx' y' hy') r
    (coh_trans o.2.1 o.2.2.2 (ssnd_spair S o x hx y hy)
      (coh_trans o.2.1 o.2.2.2 R (spair_snd S o x' hx' y' hy' q (K.refl q)) r (el_rel a hx'))
      (el_rel a hx) r)

/-- An element of the sum is related to the pair of its projections. -/
theorem spair_eta {z : Sec.{v, u} (SgL D M) q h} (hz : el (.sigma D a b) q h z) :
    rel (.sigma D a b) (.sigma D a b) q h h z (spair S o (sfst z) (sfst_el o z) (ssnd z) (ssnd_el hz)) :=
  srel_intro o hz (spair_el S o _ _ _ _) (el_rel a (sfst_el o z))
    (spair_snd S o (sfst z) (sfst_el o z) (ssnd z) (ssnd_el hz) q (K.refl q))

/-- The restriction of a pair is related to the pair of the restriction of the first argument and the cast of the
restriction of the second argument. -/
theorem spair_res (s : K.P) (k : K.le s q) :
    rel (.sigma D a b) (.sigma D a b) s (K.trans k h) (K.trans k h) (rs (spair S o x hx y hy) k)
      (spair S o (rs x k) (el_mono a hx s k) (spair S o x hx y hy s k).2.2
        (coe_el S (o.2.2.1 q h x (sdom o hx)) (o.2.2.1 s (K.trans k h) (rs x k) (sdom o (el_mono a hx s k)))
          (o.2.2.2 q h x (sdom o hx) s k (rs x k) (sdom o (el_mono a hx s k))
            (rel_mono a a q h h x x (el_rel a hx) s k)) (el_mono _ hy s k))) :=
  srel_intro o (el_mono _ (spair_el S o x hx y hy) s k) (spair_el S o _ _ _ _)
    (el_rel a (el_mono a hx s k))
    (spair_snd S o (rs x k) (el_mono a hx s k) (spair S o x hx y hy s k).2.2 _ s (K.refl s))

end Laws

end Sigma

end Cd

end Sheaf.Glue
