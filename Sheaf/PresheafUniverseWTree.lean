/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.PresheafUniverseW

/-!
# The trees of the code of the indexed W-type and the trees of the model

The tree of the code (`WCar`, a `WT`-tree) has a child for every position at a *chosen* restriction of its shape: a stage
below the stage of the index and an element of `b` at the chosen restriction of the shape to that stage. The tree of the
model (`WV`) has a child for *every* restriction of its shape and every position there. The two are translated into each
other, and the translations match the relations.

* `toWV`: from the code to the model. A tree at an index `s` gives a tree at every element `y` of the context of indices
  that is equal to the element named by `s`. The child at a restriction of the shape and a position there is the child at
  the position moved to the chosen restriction (`mkPos`).
* `ofWV`: from the model to the code. A tree at `x` gives a tree at every index that names an element equal to `x`. The
  child at a position is the child of the Kripke function at the chosen restriction of the shape.
* `toWV_R`, `toWV_nat`: `toWV` takes the relation of restriction `WRst` to the relation `WR` of the model, and a natural
  tree (`WRst T T`) to a natural tree (`WNat`).
* `WRst_of_toWV_R`: conversely, natural trees with related translations are related.
* `ofWV_R`, `ofWV_elt`: `ofWV` takes related natural trees to related trees, and a natural tree to a natural tree.
* `toWV_ofWV_at`, `toWV_ofWV`, `ofWV_toWV`, `ofWV_toWV'`: the translations are inverse to each other up to the
  relations.

No relation between the elements `γ` of the context over which two trees of the code live is assumed: the relations of
restriction compare the elements of the contexts of indices, shapes and positions that the trees name.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid CodedSetoid CodedSetoid.carrier CodedSetoid.code)
open Sheaf.Code

variable {K₀ : BasePreorder.{u}} {Γ : Ctx (BasePreorder.lift K₀)}

/-- The identity edge from a restriction of `γ` to the chosen restriction of `γ` to the same stage. -/
theorem atOf {X : Ctx (BasePreorder.lift K₀)} {p s : (BasePreorder.lift K₀).P} {h : (BasePreorder.lift K₀).le s p}
    {γ : X.V p} {γ' : X.V s} (r : X.R h γ γ') : X.R ((BasePreorder.lift K₀).refl s) γ' (X.at γ (stageOf h)) :=
  X.R_func r (X.res_R h γ)

section Trees

variable (i : Tm Γ (Ty.U Γ)) (a : Tm (ext Γ (ElCode i)) (Ty.U (ext Γ (ElCode i))))
  (b : Tm (ext (ext Γ (ElCode i)) (ElCode a)) (Ty.U (ext (ext Γ (ElCode i)) (ElCode a))))
  (src : Tm (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b))
    ((ElCode i).sub ((wk (ElCode i)).comp ((wk (ElCode a)).comp (wk (ElCode b))))))

variable {q : (BasePreorder.lift K₀).P} {γ : Γ.V q}

/-! ## Positions of the code from positions of the model -/

/-- The position of the code given by a restriction `δ` of a shape and a position of the model at `δ`: the stage of `δ`,
and the position moved to the chosen restriction of the shape. -/
noncomputable def mkPos (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) {q' : (BasePreorder.lift K₀).P}
    {h : (BasePreorder.lift K₀).le q' (up s.1)} {δ : (ext (ext Γ (ElCode i)) (ElCode a)).V q'}
    (r : (ext (ext Γ (ElCode i)) (ElCode a)).R h (shPt i a s x d) δ) (β : (ElCode b).V q' δ) : WPos i a b s x d :=
  ⟨stageOf h, ⟨⟨rfl, rfl⟩⟩, ((ElCode b).res (atOf r) β).down.1, ⟨((ElCode b).res (atOf r) β).down.2⟩, ⟨⟩⟩

theorem mkPos_E (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) {q' : (BasePreorder.lift K₀).P}
    {h : (BasePreorder.lift K₀).le q' (up s.1)} {δ : (ext (ext Γ (ElCode i)) (ElCode a)).V q'}
    (r : (ext (ext Γ (ElCode i)) (ElCode a)).R h (shPt i a s x d) δ) (β : (ElCode b).V q' δ) :
    posE i a b s x d (mkPos i a b s x d r β) :=
  ⟨⟨rfl, rfl⟩, ((ElCode b).res (atOf r) β).down.2, trivial⟩

/-- The edge from a position of the model to the position of the code it gives. -/
theorem mkPos_edge (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) {q' : (BasePreorder.lift K₀).P}
    {h : (BasePreorder.lift K₀).le q' (up s.1)} {δ : (ext (ext Γ (ElCode i)) (ElCode a)).V q'}
    (r : (ext (ext Γ (ElCode i)) (ElCode a)).R h (shPt i a s x d) δ) (β : (ElCode b).V q' δ) :
    (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R ((BasePreorder.lift K₀).refl q') ⟨δ, β⟩
      (posPt i a b s x d (mkPos i a b s x d r β)) :=
  ⟨atOf r, (ElCode b).res_R (atOf r) β⟩

/-- A position of the code is an element of the positions. -/
theorem posE_self (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) (y : WPos i a b s x d) :
    posE i a b s x d y :=
  ⟨⟨rfl, rfl⟩, y.2.2.2.1.down, trivial⟩

/-- The edge from the index of the child of the model at a position of the code to the index of the child of the code. -/
theorem nxt_edge (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) (y : WPos i a b s x d) :
    (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up y.1))
      ⟨(posPt i a b s x d y).1.1.1, src.V (up y.1) (posPt i a b s x d y)⟩ (idxPt i (wNxt i a b src s x d y)) :=
  ⟨nxtEdge s.1 y.1, (ElCode i).res_R (nxtEdge s.1 y.1) (src.V (up y.1) (posPt i a b s x d y))⟩

/-- The edge from the index of the child of the code at the position given by a position of the model to the index of
the child of the model. -/
theorem mkPos_nxt (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) {q' : (BasePreorder.lift K₀).P}
    {h : (BasePreorder.lift K₀).le q' (up s.1)} {δ : (ext (ext Γ (ElCode i)) (ElCode a)).V q'}
    (r : (ext (ext Γ (ElCode i)) (ElCode a)).R h (shPt i a s x d) δ) (β : (ElCode b).V q' δ) :
    (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl q') (idxPt i (wNxt i a b src s x d (mkPos i a b s x d r β)))
      ⟨δ.1.1, src.V q' ⟨δ, β⟩⟩ :=
  (ext Γ (ElCode i)).R_symm ((ext Γ (ElCode i)).R_trans
    ((childIdx (ElCode i) (ElCode a) (ElCode b) src).rel (mkPos_edge i a b s x d r β))
    (nxt_edge i a b src s x d (mkPos i a b s x d r β)))

/-- The edge from the shape of a node of the code to a restriction of the shape moved to an equal index. -/
theorem shEdge (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) {y : (ext Γ (ElCode i)).V (up s.1)}
    (e : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up s.1)) (idxPt i s) y)
    {q' : (BasePreorder.lift K₀).P} {h : (BasePreorder.lift K₀).le q' (up s.1)} {z : (ext Γ (ElCode i)).V q'}
    (r : (ext Γ (ElCode i)).R h y z) {a' : (ElCode a).V q' z} (ra : (ElCode a).R r ((ElCode a).res e ⟨⟨x, d⟩⟩) a') :
    (ext (ext Γ (ElCode i)) (ElCode a)).R h (shPt i a s x d) ⟨z, a'⟩ :=
  (ext (ext Γ (ElCode i)) (ElCode a)).R_trans (h := (BasePreorder.lift K₀).refl (up s.1))
    (y := ⟨y, (ElCode a).res e ⟨⟨x, d⟩⟩⟩) ⟨e, (ElCode a).res_R e ⟨⟨x, d⟩⟩⟩ ⟨r, ra⟩

/-! ## From the code to the model -/

/-- **From the code to the model**: the tree of the model at an element equal to the one named by the index. The child
at a restriction of the shape and a position there is the child at the position of the code it gives. -/
noncomputable def toWV : {s : WIdx i γ} → (T : WCar i a b src γ s) → (y : (ext Γ (ElCode i)).V (up s.1)) →
    (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up s.1)) (idxPt i s) y →
    WV (ElCode i) (ElCode a) (ElCode b) src (up s.1) y
  | s, .sup x d g, _, e => .sup ((ElCode a).res e ⟨⟨x, d⟩⟩) (fun q' _ z r a' ra β =>
      toWV (g (mkPos i a b s x d (shEdge i a s x d e r ra) β) (mkPos_E i a b s x d (shEdge i a s x d e r ra) β))
        ⟨z.1, src.V q' ⟨⟨z, a'⟩, β⟩⟩ (mkPos_nxt i a b src s x d (shEdge i a s x d e r ra) β))

/-! ## From the model to the code -/

/-- The index at `(q, γ)` given by a stage `p ≤ q` and an element of `i` at the chosen restriction of `γ`. -/
abbrev mkIdx {p : (BasePreorder.lift K₀).P} (γ : Γ.V q) (hp : (BasePreorder.lift K₀).le p q)
    (ι : (ElCode i).V p (Γ.at γ (stageOf hp))) : WIdx i γ :=
  ⟨stageOf hp, ⟨⟨rfl, rfl⟩⟩, ι.down.1, ⟨ι.down.2⟩, ⟨⟩⟩

/-- The edge from a shape of the model to the chosen restriction of the shape of the code it gives. -/
theorem ofEdge {p : (BasePreorder.lift K₀).P} {x : (ext Γ (ElCode i)).V p} (α : (ElCode a).V p x)
    (hp : (BasePreorder.lift K₀).le p q) (ι : (ElCode i).V p (Γ.at γ (stageOf hp)))
    (e : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl p) x ⟨Γ.at γ (stageOf hp), ι⟩)
    (t : (below (up (mkIdx i γ hp ι).1)).carrier) :
    (ext (ext Γ (ElCode i)) (ElCode a)).R (upLe t) (⟨x, α⟩ : (ext (ext Γ (ElCode i)) (ElCode a)).V p)
      ((ext (ext Γ (ElCode i)) (ElCode a)).at
        (shPt i a (mkIdx i γ hp ι) ((ElCode a).res e α).down.1 ((ElCode a).res e α).down.2) t) :=
  (ext (ext Γ (ElCode i)) (ElCode a)).R_trans (h := (BasePreorder.lift K₀).refl p)
    (y := shPt i a (mkIdx i γ hp ι) ((ElCode a).res e α).down.1 ((ElCode a).res e α).down.2)
    ⟨e, (ElCode a).res_R e α⟩ ((ext (ext Γ (ElCode i)) (ElCode a)).res_R (upLe t) _)

/-- **From the model to the code**: the tree of the code at an index that names an element equal to the index of the
tree. The child at a position is the child of the Kripke function at the chosen restriction of the shape. -/
noncomputable def ofWV : {p : (BasePreorder.lift K₀).P} → {x : (ext Γ (ElCode i)).V p} →
    WV (ElCode i) (ElCode a) (ElCode b) src p x → {q : (BasePreorder.lift K₀).P} → (γ : Γ.V q) →
    (hp : (BasePreorder.lift K₀).le p q) → (ι : (ElCode i).V p (Γ.at γ (stageOf hp))) →
    (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl p) x ⟨Γ.at γ (stageOf hp), ι⟩ →
    WCar i a b src γ (mkIdx i γ hp ι)
  | _, _, .sup α f, _, γ, hp, ι, e =>
    .sup ((ElCode a).res e α).down.1 ((ElCode a).res e α).down.2 (fun y _ =>
      ofWV (f (up y.1) (upLe y.1) _ (ofEdge i a α hp ι e y.1).fst _ (ofEdge i a α hp ι e y.1).snd
          (posPt i a b (mkIdx i γ hp ι) ((ElCode a).res e α).down.1 ((ElCode a).res e α).down.2 y).2)
        γ (upLe (liftStage hp y.1))
        (wNxtEl i a b src (mkIdx i γ hp ι) ((ElCode a).res e α).down.1 ((ElCode a).res e α).down.2 y)
        (nxt_edge i a b src (mkIdx i γ hp ι) ((ElCode a).res e α).down.1 ((ElCode a).res e α).down.2 y))

/-! ## The translation to the model and the relations -/

/-- Positions of the code given by related positions of the model are related. -/
theorem mkPos_rst {q₁ q₂ : (BasePreorder.lift K₀).P} {γ₁ : Γ.V q₁} {γ₂ : Γ.V q₂}
    (s₁ : WIdx i γ₁) (x₁ : WSh i a s₁) (d₁ : shD i a s₁ x₁) (s₂ : WIdx i γ₂) (x₂ : WSh i a s₂) (d₂ : shD i a s₂ x₂)
    {q₁' : (BasePreorder.lift K₀).P} {h₁ : (BasePreorder.lift K₀).le q₁' (up s₁.1)}
    {δ₁ : (ext (ext Γ (ElCode i)) (ElCode a)).V q₁'}
    (r₁ : (ext (ext Γ (ElCode i)) (ElCode a)).R h₁ (shPt i a s₁ x₁ d₁) δ₁) (β₁ : (ElCode b).V q₁' δ₁)
    {q₂' : (BasePreorder.lift K₀).P} {h₂ : (BasePreorder.lift K₀).le q₂' (up s₂.1)}
    {δ₂ : (ext (ext Γ (ElCode i)) (ElCode a)).V q₂'}
    (r₂ : (ext (ext Γ (ElCode i)) (ElCode a)).R h₂ (shPt i a s₂ x₂ d₂) δ₂) (β₂ : (ElCode b).V q₂' δ₂)
    {k : (BasePreorder.lift K₀).le q₂' q₁'}
    (E : (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R k ⟨δ₁, β₁⟩ ⟨δ₂, β₂⟩) :
    posRst i a b s₁ x₁ d₁ s₂ x₂ d₂ (mkPos i a b s₁ x₁ d₁ r₁ β₁) (mkPos i a b s₂ x₂ d₂ r₂ β₂) :=
  ⟨k, (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R_trans
    ((ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R_trans
      ((ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R_symm (mkPos_edge i a b s₁ x₁ d₁ r₁ β₁)) E)
    (mkPos_edge i a b s₂ x₂ d₂ r₂ β₂)⟩

/-- **The translation to the model preserves the relations**: a tree and one of its restrictions go to a tree and one
of its restrictions. -/
theorem toWV_R {q₁ : (BasePreorder.lift K₀).P} {γ₁ : Γ.V q₁} {s₁ : WIdx i γ₁} (T₁ : WCar i a b src γ₁ s₁) :
    ∀ {q₂ : (BasePreorder.lift K₀).P} {γ₂ : Γ.V q₂} {s₂ : WIdx i γ₂} (T₂ : WCar i a b src γ₂ s₂)
      (y₁ : (ext Γ (ElCode i)).V (up s₁.1))
      (e₁ : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up s₁.1)) (idxPt i s₁) y₁)
      (y₂ : (ext Γ (ElCode i)).V (up s₂.1))
      (e₂ : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up s₂.1)) (idxPt i s₂) y₂)
      (h : (BasePreorder.lift K₀).le (up s₂.1) (up s₁.1)), WRst i a b src T₁ T₂ →
      WR (ElCode i) (ElCode a) (ElCode b) src h (toWV i a b src T₁ y₁ e₁) (toWV i a b src T₂ y₂ e₂) := by
  induction T₁ with
  | sup x₁ d₁ g₁ ih =>
    intro q₂ γ₂ s₂ T₂ y₁ e₁ y₂ e₂ h H
    cases T₂ with
    | sup x₂ d₂ g₂ =>
      obtain ⟨⟨_, k₁⟩, ⟨_, _, _, k₂⟩, k₃⟩ := H.inv
      have E : (ext Γ (ElCode i)).R h y₁ y₂ :=
        (ext Γ (ElCode i)).R_trans ((ext Γ (ElCode i)).R_trans ((ext Γ (ElCode i)).R_symm e₁) k₁) e₂
      have EA : (ElCode a).R E ((ElCode a).res e₁ ⟨⟨x₁, d₁⟩⟩) ((ElCode a).res e₂ ⟨⟨x₂, d₂⟩⟩) :=
        (ElCode a).R_trans ((ElCode a).R_trans ((ElCode a).R_symm ((ElCode a).res_R e₁ ⟨⟨x₁, d₁⟩⟩)) k₂.snd)
          ((ElCode a).res_R e₂ ⟨⟨x₂, d₂⟩⟩)
      refine WR.mk E EA (fun s k z r' a'' ra' β => ?_)
      exact ih _ _ _ _ _ _ _ _ (k₃ _ _ _ _ (mkPos_rst i a b _ x₁ d₁ _ x₂ d₂ _ β _ β
        ((ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R_refl s ⟨⟨z, a''⟩, β⟩)))

/-- **The translation of a natural tree is natural.** -/
theorem toWV_nat {s : WIdx i γ} (T : WCar i a b src γ s) :
    ∀ (y : (ext Γ (ElCode i)).V (up s.1))
      (e : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up s.1)) (idxPt i s) y), WRst i a b src T T →
      WNat (ElCode i) (ElCode a) (ElCode b) src (toWV i a b src T y e) := by
  induction T with
  | sup x d g ih =>
    intro y e H
    obtain ⟨_, _, k₃⟩ := H.inv
    refine WNat.mk (fun q' h z r a' ra β => ih _ _ _ _ (k₃ _ _ _ _ (mkPos_rst i a b _ x d _ x d _ β _ β
        ((ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R_refl q' ⟨⟨z, a'⟩, β⟩)))) ?_
    intro q' s' h h' z z' r r' a₁ a₂ ra₁ ra₂ b₁ b₂ rb
    exact toWV_R i a b src _ _ _ _ _ _ _ (k₃ _ _ _ _ (mkPos_rst i a b _ x d _ x d _ b₁ _ b₂
      (k := h') ⟨⟨r', ra₂⟩, rb⟩))

/-- A position of the code is a restriction of itself. -/
theorem posRst_refl (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) (y : WPos i a b s x d) :
    posRst i a b s x d s x d y y :=
  ⟨(BasePreorder.lift K₀).refl (up y.1), (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R_refl _ _⟩

/-- **The translation to the model reflects the relations** on natural trees. -/
theorem WRst_of_toWV_R {q₁ : (BasePreorder.lift K₀).P} {γ₁ : Γ.V q₁} {s₁ : WIdx i γ₁} (T₁ : WCar i a b src γ₁ s₁) :
    ∀ {q₂ : (BasePreorder.lift K₀).P} {γ₂ : Γ.V q₂} {s₂ : WIdx i γ₂} (T₂ : WCar i a b src γ₂ s₂)
      (y₁ : (ext Γ (ElCode i)).V (up s₁.1))
      (e₁ : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up s₁.1)) (idxPt i s₁) y₁)
      (y₂ : (ext Γ (ElCode i)).V (up s₂.1))
      (e₂ : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up s₂.1)) (idxPt i s₂) y₂)
      (h : (BasePreorder.lift K₀).le (up s₂.1) (up s₁.1)), WRst i a b src T₁ T₁ → WRst i a b src T₂ T₂ →
      WR (ElCode i) (ElCode a) (ElCode b) src h (toWV i a b src T₁ y₁ e₁) (toWV i a b src T₂ y₂ e₂) →
      WRst i a b src T₁ T₂ := by
  induction T₁ with
  | @sup s₁ x₁ d₁ g₁ ih =>
    intro q₂ γ₂ s₂ T₂ y₁ e₁ y₂ e₂ h H₁ H₂ H
    cases T₂ with
    | @sup s₂ x₂ d₂ g₂ =>
      obtain ⟨_, _, n₁⟩ := H₁.inv
      obtain ⟨_, _, n₂⟩ := H₂.inv
      obtain ⟨E, EA, hf⟩ := H.inv
      have E' : (ext Γ (ElCode i)).R h (idxPt i s₁) (idxPt i s₂) :=
        (ext Γ (ElCode i)).R_trans ((ext Γ (ElCode i)).R_trans e₁ E) ((ext Γ (ElCode i)).R_symm e₂)
      have EA' : (ElCode a).R E' (⟨⟨x₁, d₁⟩⟩ : (ElCode a).V (up s₁.1) (idxPt i s₁)) ⟨⟨x₂, d₂⟩⟩ :=
        (ElCode a).R_trans ((ElCode a).R_trans ((ElCode a).res_R e₁ ⟨⟨x₁, d₁⟩⟩) EA)
          ((ElCode a).R_symm ((ElCode a).res_R e₂ ⟨⟨x₂, d₂⟩⟩))
      refine IWRel.mk ⟨h, E'⟩ ⟨d₁, d₂, h, ⟨E', EA'⟩⟩ (fun y y' ey ey' hy => ?_)
      obtain ⟨hp, ep⟩ := hy
      have P : (ext (ext Γ (ElCode i)) (ElCode a)).R (upLe y'.1)
          (⟨y₂, (ElCode a).res e₂ ⟨⟨x₂, d₂⟩⟩⟩ : (ext (ext Γ (ElCode i)) (ElCode a)).V (up s₂.1))
          ((ext (ext Γ (ElCode i)) (ElCode a)).at (shPt i a s₂ x₂ d₂) y'.1) :=
        (ext (ext Γ (ElCode i)) (ElCode a)).R_trans (h := (BasePreorder.lift K₀).refl (up s₂.1))
          (y := shPt i a s₂ x₂ d₂)
          ((ext (ext Γ (ElCode i)) (ElCode a)).R_symm ⟨e₂, (ElCode a).res_R e₂ ⟨⟨x₂, d₂⟩⟩⟩)
          ((ext (ext Γ (ElCode i)) (ElCode a)).res_R (upLe y'.1) (shPt i a s₂ x₂ d₂))
      have W := hf (up y'.1) (upLe y'.1) _ P.fst _ P.snd (posPt i a b s₂ x₂ d₂ y').2
      have P₂ := shEdge i a s₂ x₂ d₂ e₂ P.fst P.snd
      have P₁ := shEdge i a s₁ x₁ d₁ e₁ ((ext Γ (ElCode i)).R_trans E P.fst) ((ElCode a).R_trans EA P.snd)
      refine ih y ey (g₂ y' ey') _ ((ext Γ (ElCode i)).R_refl _ _) _ ((ext Γ (ElCode i)).R_refl _ _) hp
        (n₁ y y ey ey (posRst_refl i a b s₁ x₁ d₁ y)) (n₂ y' y' ey' ey' (posRst_refl i a b s₂ x₂ d₂ y')) ?_
      have W₁ := toWV_R i a b src (g₁ y ey) (g₁ _ (mkPos_E i a b s₁ x₁ d₁ P₁ (posPt i a b s₂ x₂ d₂ y').2))
        _ ((ext Γ (ElCode i)).R_refl _ _) _ (mkPos_nxt i a b src s₁ x₁ d₁ P₁ (posPt i a b s₂ x₂ d₂ y').2) hp
        (n₁ _ _ _ _ ⟨hp, (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R_trans ep
          (mkPos_edge i a b s₁ x₁ d₁ P₁ (posPt i a b s₂ x₂ d₂ y').2)⟩)
      have W₂ := toWV_R i a b src (g₂ _ (mkPos_E i a b s₂ x₂ d₂ P₂ (posPt i a b s₂ x₂ d₂ y').2)) (g₂ y' ey')
        _ (mkPos_nxt i a b src s₂ x₂ d₂ P₂ (posPt i a b s₂ x₂ d₂ y').2) _ ((ext Γ (ElCode i)).R_refl _ _)
        ((BasePreorder.lift K₀).refl _)
        (n₂ _ _ _ _ ⟨(BasePreorder.lift K₀).refl _, (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R_symm
          (mkPos_edge i a b s₂ x₂ d₂ P₂ (posPt i a b s₂ x₂ d₂ y').2)⟩)
      exact WR.trans _ _ _ (WR.trans _ _ _ W₁ W) W₂

/-! ## The translation to the code and the relations -/

/-- **The translation to the code preserves the relations**: a natural tree and one of its restrictions go to a tree
and one of its restrictions. -/
theorem ofWV_R {p₁ : (BasePreorder.lift K₀).P} {x₁ : (ext Γ (ElCode i)).V p₁}
    (w₁ : WV (ElCode i) (ElCode a) (ElCode b) src p₁ x₁) :
    ∀ {p₂ : (BasePreorder.lift K₀).P} {x₂ : (ext Γ (ElCode i)).V p₂}
      (w₂ : WV (ElCode i) (ElCode a) (ElCode b) src p₂ x₂)
      {q₁ : (BasePreorder.lift K₀).P} (γ₁ : Γ.V q₁) (hp₁ : (BasePreorder.lift K₀).le p₁ q₁)
      (ι₁ : (ElCode i).V p₁ (Γ.at γ₁ (stageOf hp₁)))
      (e₁ : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl p₁) x₁ ⟨Γ.at γ₁ (stageOf hp₁), ι₁⟩)
      {q₂ : (BasePreorder.lift K₀).P} (γ₂ : Γ.V q₂) (hp₂ : (BasePreorder.lift K₀).le p₂ q₂)
      (ι₂ : (ElCode i).V p₂ (Γ.at γ₂ (stageOf hp₂)))
      (e₂ : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl p₂) x₂ ⟨Γ.at γ₂ (stageOf hp₂), ι₂⟩)
      (h : (BasePreorder.lift K₀).le p₂ p₁),
      WNat (ElCode i) (ElCode a) (ElCode b) src w₁ → WNat (ElCode i) (ElCode a) (ElCode b) src w₂ →
      WR (ElCode i) (ElCode a) (ElCode b) src h w₁ w₂ →
      WRst i a b src (ofWV i a b src w₁ γ₁ hp₁ ι₁ e₁) (ofWV i a b src w₂ γ₂ hp₂ ι₂ e₂) := by
  induction w₁ with
  | @sup p₁ x₁ α₁ f₁ ih =>
    intro p₂ x₂ w₂ q₁ γ₁ hp₁ ι₁ e₁ q₂ γ₂ hp₂ ι₂ e₂ h N₁ N₂ H
    cases w₂ with
    | @sup p₂ x₂ α₂ f₂ =>
      obtain ⟨E, EA, hf⟩ := H.inv
      have E' : (ext Γ (ElCode i)).R h (⟨Γ.at γ₁ (stageOf hp₁), ι₁⟩ : (ext Γ (ElCode i)).V p₁)
          ⟨Γ.at γ₂ (stageOf hp₂), ι₂⟩ :=
        (ext Γ (ElCode i)).R_trans ((ext Γ (ElCode i)).R_trans ((ext Γ (ElCode i)).R_symm e₁) E) e₂
      have EA' : (ElCode a).R E' ((ElCode a).res e₁ α₁) ((ElCode a).res e₂ α₂) :=
        (ElCode a).R_trans ((ElCode a).R_trans ((ElCode a).R_symm ((ElCode a).res_R e₁ α₁)) EA)
          ((ElCode a).res_R e₂ α₂)
      refine IWRel.mk ⟨h, E'⟩ ⟨((ElCode a).res e₁ α₁).down.2, ((ElCode a).res e₂ α₂).down.2, h, ⟨E', EA'⟩⟩
        (fun y y' ey ey' hy => ?_)
      obtain ⟨hpos, ep⟩ := hy
      refine ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpos (N₁.child _ _ _ _ _ _ _) (N₂.child _ _ _ _ _ _ _) ?_
      have W₁ := N₁.nat (up y.1) (up y'.1) (upLe y.1) hpos _ _ (ofEdge i a α₁ hp₁ ι₁ e₁ y.1).fst ep.fst.fst _ _
        (ofEdge i a α₁ hp₁ ι₁ e₁ y.1).snd ep.fst.snd _ _ ep.snd
      have W₂ := hf (up y'.1) (upLe y'.1) _ (ofEdge i a α₂ hp₂ ι₂ e₂ y'.1).fst _ (ofEdge i a α₂ hp₂ ι₂ e₂ y'.1).snd
        (posPt i a b (mkIdx i γ₂ hp₂ ι₂) ((ElCode a).res e₂ α₂).down.1 ((ElCode a).res e₂ α₂).down.2 y').2
      exact WR.trans _ _ _ W₁ W₂

/-- **The translation of a natural tree is natural**: it is an element of the code. -/
theorem ofWV_elt {p : (BasePreorder.lift K₀).P} {x : (ext Γ (ElCode i)).V p}
    (w : WV (ElCode i) (ElCode a) (ElCode b) src p x) (γ : Γ.V q) (hp : (BasePreorder.lift K₀).le p q)
    (ι : (ElCode i).V p (Γ.at γ (stageOf hp)))
    (e : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl p) x ⟨Γ.at γ (stageOf hp), ι⟩)
    (N : WNat (ElCode i) (ElCode a) (ElCode b) src w) :
    WRst i a b src (ofWV i a b src w γ hp ι e) (ofWV i a b src w γ hp ι e) :=
  ofWV_R i a b src w w γ hp ι e γ hp ι e ((BasePreorder.lift K₀).refl p) N N (WR.refl N)

/-! ## The translations are inverse to each other -/

/-- **From the model to the code and back**: the translation to the model of the translation to the code of a natural
tree, at any element equal to the one named by the index, is equal to the tree. -/
theorem toWV_ofWV_at {p : (BasePreorder.lift K₀).P} {x : (ext Γ (ElCode i)).V p}
    (w : WV (ElCode i) (ElCode a) (ElCode b) src p x) :
    ∀ {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) (hp : (BasePreorder.lift K₀).le p q)
      (ι : (ElCode i).V p (Γ.at γ (stageOf hp)))
      (e : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl p) x ⟨Γ.at γ (stageOf hp), ι⟩)
      (y : (ext Γ (ElCode i)).V p)
      (e' : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl p) ⟨Γ.at γ (stageOf hp), ι⟩ y),
      WNat (ElCode i) (ElCode a) (ElCode b) src w →
      WR (ElCode i) (ElCode a) (ElCode b) src ((BasePreorder.lift K₀).refl p)
        (toWV i a b src (ofWV i a b src w γ hp ι e) y e') w := by
  induction w with
  | @sup p x α f ih =>
    intro q γ hp ι e y e' N
    have E : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl p) y x :=
      (ext Γ (ElCode i)).R_symm ((ext Γ (ElCode i)).R_trans e e')
    have EA : (ElCode a).R E ((ElCode a).res e' ((ElCode a).res e α)) α :=
      (ElCode a).R_symm ((ElCode a).R_trans ((ElCode a).res_R e α) ((ElCode a).res_R e' ((ElCode a).res e α)))
    refine WR.mk E EA (fun s k z r' a'' ra' β => ?_)
    have Q := mkPos_edge i a b (mkIdx i γ hp ι) ((ElCode a).res e α).down.1 ((ElCode a).res e α).down.2
      (shEdge i a (mkIdx i γ hp ι) ((ElCode a).res e α).down.1 ((ElCode a).res e α).down.2 e'
        ((ext Γ (ElCode i)).R_trans E r') ((ElCode a).R_trans EA ra')) β
    refine WR.trans (h' := (BasePreorder.lift K₀).refl s) _ _ _
      (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (N.child _ _ _ _ _ _ _)) ?_
    exact WR.symm _ _ (N.nat s s k ((BasePreorder.lift K₀).refl s) z _ r' Q.fst.fst a'' _ ra' Q.fst.snd β _ Q.snd)

/-- **From the model to the code and back**, at the index of the tree. -/
theorem toWV_ofWV {p : (BasePreorder.lift K₀).P} {x : (ext Γ (ElCode i)).V p}
    (w : WV (ElCode i) (ElCode a) (ElCode b) src p x) (γ : Γ.V q) (hp : (BasePreorder.lift K₀).le p q)
    (ι : (ElCode i).V p (Γ.at γ (stageOf hp)))
    (e : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl p) x ⟨Γ.at γ (stageOf hp), ι⟩)
    (N : WNat (ElCode i) (ElCode a) (ElCode b) src w) :
    WR (ElCode i) (ElCode a) (ElCode b) src ((BasePreorder.lift K₀).refl p)
      (toWV i a b src (ofWV i a b src w γ hp ι e) x ((ext Γ (ElCode i)).R_symm e)) w :=
  toWV_ofWV_at i a b src w γ hp ι e x ((ext Γ (ElCode i)).R_symm e) N

/-- **From the code to the model and back**: the translation to the code of the translation to the model of a natural
tree, at any index that names an element equal to the one of the tree, is a restriction of the tree along the
identity. -/
theorem ofWV_toWV {s : WIdx i γ} (T : WCar i a b src γ s) (y : (ext Γ (ElCode i)).V (up s.1))
    (e : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up s.1)) (idxPt i s) y)
    {q' : (BasePreorder.lift K₀).P} (γ' : Γ.V q') (hp' : (BasePreorder.lift K₀).le (up s.1) q')
    (ι' : (ElCode i).V (up s.1) (Γ.at γ' (stageOf hp')))
    (e' : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up s.1)) y ⟨Γ.at γ' (stageOf hp'), ι'⟩)
    (H : WRst i a b src T T) :
    WRst i a b src (ofWV i a b src (toWV i a b src T y e) γ' hp' ι' e') T :=
  WRst_of_toWV_R i a b src (ofWV i a b src (toWV i a b src T y e) γ' hp' ι' e') T
    y ((ext Γ (ElCode i)).R_symm e') y e ((BasePreorder.lift K₀).refl (up s.1))
    (ofWV_elt i a b src _ γ' hp' ι' e' (toWV_nat i a b src T y e H)) H
    (toWV_ofWV_at i a b src _ γ' hp' ι' e' y ((ext Γ (ElCode i)).R_symm e') (toWV_nat i a b src T y e H))

/-- **From the code to the model and back**, in the other direction: the tree is a restriction of its translation along
the identity. -/
theorem ofWV_toWV' {s : WIdx i γ} (T : WCar i a b src γ s) (y : (ext Γ (ElCode i)).V (up s.1))
    (e : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up s.1)) (idxPt i s) y)
    {q' : (BasePreorder.lift K₀).P} (γ' : Γ.V q') (hp' : (BasePreorder.lift K₀).le (up s.1) q')
    (ι' : (ElCode i).V (up s.1) (Γ.at γ' (stageOf hp')))
    (e' : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up s.1)) y ⟨Γ.at γ' (stageOf hp'), ι'⟩)
    (H : WRst i a b src T T) :
    WRst i a b src T (ofWV i a b src (toWV i a b src T y e) γ' hp' ι' e') :=
  WRst_of_toWV_R i a b src T (ofWV i a b src (toWV i a b src T y e) γ' hp' ι' e')
    y e y ((ext Γ (ElCode i)).R_symm e') ((BasePreorder.lift K₀).refl (up s.1)) H
    (ofWV_elt i a b src _ γ' hp' ι' e' (toWV_nat i a b src T y e H))
    (WR.symm _ _
      (toWV_ofWV_at i a b src _ γ' hp' ι' e' y ((ext Γ (ElCode i)).R_symm e') (toWV_nat i a b src T y e H)))

end Trees

end Sheaf
