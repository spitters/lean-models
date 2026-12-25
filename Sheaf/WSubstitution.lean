/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.W

/-!
# Stability of the indexed W-type under substitution

For a substitution `σ : Hom Δ Γ` the type `(Ty.W I A B src).sub (lift σ I)` and the W-type of the substituted data are
isomorphic types of the model (`Ty.W.subIso`). They are not equal: a tree over `Γ` has a child at every restriction of
the index in `Γ`, a tree over `Δ` only at the restrictions in `Δ`.

* `subTo`: the forward map keeps the children at the restrictions that come from `Δ`. It sends a node to a node by `rfl`
  (`subTo_sup`, `Ty.W.subIso_sup`).
* `subInv`: the backward map. A restriction `y'` in `Γ` of the image of an index `x` of `Δ` is related to the image of
  the chosen restriction of `x` in `Δ`, with the index transported along that relation (`subPt`). The child at `y'` is
  the child at that point, at the transported shape and position, restricted back to the index at `y'`.
* `subTo_R`, `subTo_nat`, `subInv_R`, `subInv_nat`: both maps preserve the relations and the natural trees.
* `subInv_to`, `subTo_inv`: they are inverse up to the relation of the trees.
* `resW_left`, `resW_right`: restriction along an edge over an identity arrow preserves the relation of the trees.
-/

set_option autoImplicit false

universe u

namespace Sheaf

variable {K : BasePreorder.{u}} {Γ Δ : Ctx K}

/-- Division of edges: two restrictions of the same element along `h` and along a composite with `h` are related. -/
theorem Ctx.R_div (Γ : Ctx K) {p q s : K.P} {h : K.le q p} {h' : K.le s q} {k : K.le s p} {x : Γ.V p} {y : Γ.V q}
    {z : Γ.V s} (r : Γ.R h x y) (r' : Γ.R k x z) : Γ.R h' y z :=
  Γ.R_trans (Γ.res_R h' y) (Γ.R_func (Γ.R_trans r (Γ.res_R h' y)) r')

section Res

variable {I : Ty Γ} {A : Ty (ext Γ I)} {B : Ty (ext (ext Γ I) A)}
  {src : Tm (ext (ext (ext Γ I) A) B) (I.sub ((wk I).comp ((wk A).comp (wk B))))}

/-- A tree restricted along an edge over an identity arrow is related to what the tree is related to. -/
theorem resW_left {p q : K.P} {x x₁ : (ext Γ I).V p} {y : (ext Γ I).V q} {h : K.le q p}
    (e : (ext Γ I).R (K.refl p) x x₁) {w : WV I A B src p x} {w' : WV I A B src q y}
    (H : WR I A B src h w w') : WR I A B src h (resW e w) w' := by
  cases w with
  | sup a f =>
    cases w' with
    | sup a' f' =>
      obtain ⟨e₀, ra, hf⟩ := H.inv
      exact WR.mk ((ext Γ I).R_trans ((ext Γ I).R_symm e) e₀) (A.R_trans (A.R_symm (A.res_R e a)) ra)
        (fun s k z r' a'' ra' b => hf s k z r' a'' ra' b)

/-- A tree is related to the restriction, along an edge over an identity arrow, of a tree it is related to. -/
theorem resW_right {p q : K.P} {x : (ext Γ I).V p} {y y₁ : (ext Γ I).V q} {h : K.le q p}
    (e : (ext Γ I).R (K.refl q) y y₁) {w : WV I A B src p x} {w' : WV I A B src q y}
    (H : WR I A B src h w w') : WR I A B src h w (resW e w') := by
  cases w with
  | sup a f =>
    cases w' with
    | sup a' f' =>
      obtain ⟨e₀, ra, hf⟩ := H.inv
      exact WR.mk ((ext Γ I).R_trans e₀ e) (A.R_trans ra (A.res_R e a'))
        (fun s k z r' a'' ra' b => hf s k z ((ext Γ I).R_trans e r') a'' (A.R_trans (A.res_R e a') ra') b)

end Res

section Substitution

variable {I : Ty Γ} {A : Ty (ext Γ I)} {B : Ty (ext (ext Γ I) A)}
  {src : Tm (ext (ext (ext Γ I) A) B) (I.sub ((wk I).comp ((wk A).comp (wk B))))} (σ : Hom Δ Γ)

local notation "IΔ" => Ty.sub I σ
local notation "AΔ" => Ty.sub A (lift σ I)
local notation "BΔ" => Ty.sub B (lift (lift σ I) A)
local notation "srcΔ" => (Tm.sub src (lift (lift (lift σ I) A) B) :
  Tm (ext (ext (ext Δ (Ty.sub I σ)) (Ty.sub A (lift σ I))) (Ty.sub B (lift (lift σ I) A)))
    (Ty.sub (Ty.sub I σ) (Hom.comp (wk (Ty.sub I σ))
      (Hom.comp (wk (Ty.sub A (lift σ I))) (wk (Ty.sub B (lift (lift σ I) A)))))))
local notation "WVΔ" => WV IΔ AΔ BΔ srcΔ
local notation "WRΔ" => WR IΔ AΔ BΔ srcΔ
local notation "WNatΔ" => WNat IΔ AΔ BΔ srcΔ

/-! ## The forward map -/

/-- The forward map on trees: the children at the restrictions that come from `Δ`. The index of the tree over `Γ` is a
variable, equal to the image of the index over `Δ`, so that the recursion is structural. -/
def subTo : {p : K.P} → {x' : (ext Γ I).V p} → WV I A B src p x' → (x : (ext Δ IΔ).V p) →
    (lift σ I).map p x = x' → WVΔ p x
  | _, _, .sup a f, _, rfl =>
    .sup a (fun q h y r a' ra b => subTo (f q h ((lift σ I).map q y) ((lift σ I).rel r) a' ra b) _ rfl)

/-- The forward map sends a node to a node, by `rfl`. -/
theorem subTo_sup {p : K.P} (x : (ext Δ IΔ).V p) (a : A.V p ((lift σ I).map p x)) (f) :
    subTo σ (WV.sup (I := I) (A := A) (B := B) (src := src) a f) x rfl =
      WV.sup (I := IΔ) (A := AΔ) (B := BΔ) (src := srcΔ) a (fun q h y r a' ra b =>
        subTo σ (f q h ((lift σ I).map q y) ((lift σ I).rel r) a' ra b) _ rfl) :=
  rfl

/-- The forward map preserves the relation of the trees, over an edge of `Δ`. -/
theorem subTo_R {p : K.P} {x' : (ext Γ I).V p} (w : WV I A B src p x') :
    ∀ (x : (ext Δ IΔ).V p) (e : (lift σ I).map p x = x') {q : K.P} {y' : (ext Γ I).V q}
      (w' : WV I A B src q y') (y : (ext Δ IΔ).V q) (e' : (lift σ I).map q y = y') {h : K.le q p},
      (ext Δ IΔ).R h x y → WR I A B src h w w' → WRΔ h (subTo σ w x e) (subTo σ w' y e') := by
  induction w with
  | sup a f ih =>
    intro x e q y' w' y e' h ed H
    cases w' with
    | sup a' f' =>
      subst e
      subst e'
      obtain ⟨e₀, ra, hf⟩ := H.inv
      exact WR.mk ed ra (fun s k z r' a'' ra' b =>
        ih s (K.trans k h) ((lift σ I).map s z) _ a'' _ b _ rfl _ _ rfl ((ext Δ IΔ).R_refl s _)
          (hf s k ((lift σ I).map s z) ((lift σ I).rel r') a'' ra' b))

/-- The forward map preserves the natural trees. -/
theorem subTo_nat {p : K.P} {x' : (ext Γ I).V p} {w : WV I A B src p x'} (H : WNat I A B src w) :
    ∀ (x : (ext Δ IΔ).V p) (e : (lift σ I).map p x = x'), WNatΔ (subTo σ w x e) := by
  induction H with
  | mk hc hn ih =>
    intro x e
    subst e
    refine WNat.mk (fun q h y r a' ra b => ih q h _ _ a' _ b _ rfl) ?_
    intro q s h h' y z r r' a₁ a₂ ra₁ ra₂ b₁ b₂ rb
    exact subTo_R σ _ _ rfl _ _ rfl ((childIdx IΔ AΔ BΔ srcΔ).rel (edge (edge r' ra₂) rb))
      (hn q s h h' ((lift σ I).map q y) ((lift σ I).map s z) ((lift σ I).rel r) ((lift σ I).rel r') a₁ a₂ ra₁ ra₂
        b₁ b₂ rb)

/-! ## The backward map -/

/-- A restriction in `Γ` of the image of an element of `Δ` is related to the image of the chosen restriction. -/
theorem subBase {p q : K.P} (h : K.le q p) (x : (ext Δ IΔ).V p) (y' : (ext Γ I).V q)
    (r : (ext Γ I).R h ((lift σ I).map p x) y') : Γ.R (K.refl q) y'.1 (σ.map q (Δ.res h x.1)) :=
  Γ.R_symm (Γ.R_func (σ.rel (Δ.res_R h x.1)) r.fst)

/-- The point of `Δ` for a restriction in `Γ` of the image of an index: the chosen restriction in `Δ`, with the index
transported. -/
def subPt {p q : K.P} (h : K.le q p) (x : (ext Δ IΔ).V p) (y' : (ext Γ I).V q)
    (r : (ext Γ I).R h ((lift σ I).map p x) y') : (ext Δ IΔ).V q :=
  ⟨Δ.res h x.1, I.res (subBase σ h x y' r) y'.2⟩

theorem subPt_to {p q : K.P} (h : K.le q p) (x : (ext Δ IΔ).V p) (y' : (ext Γ I).V q)
    (r : (ext Γ I).R h ((lift σ I).map p x) y') :
    (ext Γ I).R (K.refl q) y' ((lift σ I).map q (subPt σ h x y' r)) :=
  ⟨subBase σ h x y' r, I.res_R (subBase σ h x y' r) y'.2⟩

theorem subPt_R {p q : K.P} (h : K.le q p) (x : (ext Δ IΔ).V p) (y' : (ext Γ I).V q)
    (r : (ext Γ I).R h ((lift σ I).map p x) y') : (ext Δ IΔ).R h x (subPt σ h x y' r) :=
  ⟨Δ.res_R h x.1, I.R_trans r.snd (I.res_R (subBase σ h x y' r) y'.2)⟩

/-- The edge from the index of the child at the transported shape and position back to the index of the child. -/
theorem subChild_edge {q : K.P} {y' : (ext Γ I).V q} {y : (ext Δ IΔ).V q}
    (E : (ext Γ I).R (K.refl q) y' ((lift σ I).map q y)) (a' : A.V q y') (b : B.V q ⟨y', a'⟩) :
    (ext Γ I).R (K.refl q)
      ((lift σ I).map q ⟨y.1, (srcΔ).V q ⟨⟨y, A.res E a'⟩, B.res (edge E (A.res_R E a')) b⟩⟩)
      ⟨y'.1, src.V q ⟨⟨y', a'⟩, b⟩⟩ :=
  (ext Γ I).R_symm
    ((childIdx I A B src).rel (edge (edge E (A.res_R E a')) (B.res_R (edge E (A.res_R E a')) b)))

/-- Two points of `Δ` whose images are related to related points of `Γ` are related, when their first components
are. -/
theorem subEdge {q s : K.P} {h' : K.le s q} {y' : (ext Γ I).V q} {z' : (ext Γ I).V s} {y₁ : (ext Δ IΔ).V q}
    {y₂ : (ext Δ IΔ).V s} (E₁ : (ext Γ I).R (K.refl q) y' ((lift σ I).map q y₁))
    (E₂ : (ext Γ I).R (K.refl s) z' ((lift σ I).map s y₂)) (r' : (ext Γ I).R h' y' z')
    (d : Δ.R h' y₁.1 y₂.1) : (ext Δ IΔ).R h' y₁ y₂ :=
  ⟨d, I.R_trans (I.R_trans (I.R_symm E₁.snd) r'.snd) E₂.snd⟩

/-- The transported shapes of related shapes are related. -/
theorem subA_R {q s : K.P} {h' : K.le s q} {y' : (ext Γ I).V q} {z' : (ext Γ I).V s} {y₁ : (ext Δ IΔ).V q}
    {y₂ : (ext Δ IΔ).V s} (E₁ : (ext Γ I).R (K.refl q) y' ((lift σ I).map q y₁))
    (E₂ : (ext Γ I).R (K.refl s) z' ((lift σ I).map s y₂)) (r' : (ext Γ I).R h' y' z')
    (rΔ : (ext Δ IΔ).R h' y₁ y₂) {a₁ : A.V q y'} {a₂ : A.V s z'} (ra : A.R r' a₁ a₂) :
    (AΔ).R rΔ (A.res E₁ a₁) (A.res E₂ a₂) :=
  A.R_trans (A.R_trans (A.R_symm (A.res_R E₁ a₁)) ra) (A.res_R E₂ a₂)

/-- The transported positions of related positions are related. -/
theorem subB_R {q s : K.P} {h' : K.le s q} {y' : (ext Γ I).V q} {z' : (ext Γ I).V s} {y₁ : (ext Δ IΔ).V q}
    {y₂ : (ext Δ IΔ).V s} (E₁ : (ext Γ I).R (K.refl q) y' ((lift σ I).map q y₁))
    (E₂ : (ext Γ I).R (K.refl s) z' ((lift σ I).map s y₂)) (r' : (ext Γ I).R h' y' z')
    (rΔ : (ext Δ IΔ).R h' y₁ y₂) {a₁ : A.V q y'} {a₂ : A.V s z'} (ra : A.R r' a₁ a₂)
    {b₁ : B.V q ⟨y', a₁⟩} {b₂ : B.V s ⟨z', a₂⟩} (rb : B.R (edge r' ra) b₁ b₂) :
    (BΔ).R (edge rΔ (subA_R σ E₁ E₂ r' rΔ ra)) (B.res (edge E₁ (A.res_R E₁ a₁)) b₁)
      (B.res (edge E₂ (A.res_R E₂ a₂)) b₂) :=
  B.R_trans (B.R_trans (B.R_symm (B.res_R (edge E₁ (A.res_R E₁ a₁)) b₁)) rb)
    (B.res_R (edge E₂ (A.res_R E₂ a₂)) b₂)

/-- The backward map on trees. The child at a restriction `y'` in `Γ` is the child at the point `subPt` of `Δ`, at the
transported shape and position, restricted back to the index of the child at `y'`. -/
def subInv : {p : K.P} → {x : (ext Δ IΔ).V p} → WVΔ p x → WV I A B src p ((lift σ I).map p x)
  | _, x, .sup a f => .sup a (fun q h y' r a' ra b =>
      resW (subChild_edge σ (subPt_to σ h x y' r) a' b)
        (subInv (f q h (subPt σ h x y' r) (subPt_R σ h x y' r) (A.res (subPt_to σ h x y' r) a')
          (A.R_trans ra (A.res_R (subPt_to σ h x y' r) a'))
          (B.res (edge (subPt_to σ h x y' r) (A.res_R (subPt_to σ h x y' r) a')) b))))

/-- The backward map preserves the relation of the trees, from a natural tree. -/
theorem subInv_R {p : K.P} {x : (ext Δ IΔ).V p} (w : WVΔ p x) :
    WNatΔ w → ∀ {q : K.P} {y : (ext Δ IΔ).V q} {h : K.le q p} (w' : WVΔ q y), WRΔ h w w' →
      WR I A B src h (subInv σ w) (subInv σ w') := by
  induction w with
  | @sup p x a f ih =>
    intro Hw q y h w' H
    cases w' with
    | sup a' f' =>
      obtain ⟨ed, ra, hf⟩ := H.inv
      refine WR.mk ((lift σ I).rel ed) ra (fun s k z' r' a'' ra' b => ?_)
      have r₁ : (ext Γ I).R (K.trans k h) ((lift σ I).map p x) z' := (ext Γ I).R_trans ((lift σ I).rel ed) r'
      have E₁ := subPt_to σ (K.trans k h) x z' r₁
      have E₂ := subPt_to σ k y z' r'
      have rΔ : (ext Δ IΔ).R (K.refl s) (subPt σ (K.trans k h) x z' r₁) (subPt σ k y z' r') :=
        subEdge σ E₁ E₂ ((ext Γ I).R_refl s z')
          (Δ.R_func (Δ.res_R (K.trans k h) x.1) (Δ.R_trans ed.fst (Δ.res_R k y.1)))
      have ra₀ : A.R ((ext Γ I).R_refl s z') a'' a'' := A.R_refl s z' a''
      have rb₀ : B.R (edge ((ext Γ I).R_refl s z') ra₀) b b := B.R_refl s ⟨z', a''⟩ b
      have N := Hw.nat s s (K.trans k h) (K.refl s) (subPt σ (K.trans k h) x z' r₁) (subPt σ k y z' r')
        (subPt_R σ (K.trans k h) x z' r₁) rΔ (A.res E₁ a'') (A.res E₂ a'')
        (A.R_trans (A.R_trans ra ra') (A.res_R E₁ a'')) (subA_R σ E₁ E₂ _ rΔ ra₀)
        (B.res (edge E₁ (A.res_R E₁ a'')) b) (B.res (edge E₂ (A.res_R E₂ a'')) b) (subB_R σ E₁ E₂ _ rΔ ra₀ rb₀)
      have M := hf s k (subPt σ k y z' r') (subPt_R σ k y z' r') (A.res E₂ a'')
        (A.R_trans ra' (A.res_R E₂ a'')) (B.res (edge E₂ (A.res_R E₂ a'')) b)
      exact resW_left _ (resW_right _ (ih _ _ _ _ _ _ _ (Hw.child _ _ _ _ _ _ _) _ (WR.trans _ _ _ N M)))

/-- The backward map preserves the natural trees. -/
theorem subInv_nat {p : K.P} {x : (ext Δ IΔ).V p} {w : WVΔ p x} (H : WNatΔ w) :
    WNat I A B src (subInv σ w) := by
  induction H with
  | @mk p x a f hc hn ih =>
    refine WNat.mk (fun q h y' r a' ra b => resW_nat _ (ih _ _ _ _ _ _ _)) ?_
    intro q s h h' y' z' r r' a₁ a₂ ra₁ ra₂ b₁ b₂ rb
    have r₂ : (ext Γ I).R (K.trans h' h) ((lift σ I).map p x) z' := (ext Γ I).R_trans r r'
    have E₁ := subPt_to σ h x y' r
    have E₂ := subPt_to σ (K.trans h' h) x z' r₂
    have rΔ : (ext Δ IΔ).R h' (subPt σ h x y' r) (subPt σ (K.trans h' h) x z' r₂) :=
      subEdge σ E₁ E₂ r' (Δ.R_div (Δ.res_R h x.1) (Δ.res_R (K.trans h' h) x.1))
    have N := hn q s h h' (subPt σ h x y' r) (subPt σ (K.trans h' h) x z' r₂) (subPt_R σ h x y' r) rΔ
      (A.res E₁ a₁) (A.res E₂ a₂) (A.R_trans ra₁ (A.res_R E₁ a₁)) (subA_R σ E₁ E₂ r' rΔ ra₂)
      (B.res (edge E₁ (A.res_R E₁ a₁)) b₁) (B.res (edge E₂ (A.res_R E₂ a₂)) b₂) (subB_R σ E₁ E₂ r' rΔ ra₂ rb)
    exact resW_left _ (resW_right _ (subInv_R σ _ (hc _ _ _ _ _ _ _) _ N))

/-! ## The two maps are inverse -/

/-- The backward map after the forward map, on a natural tree, is related to the tree. -/
theorem subInv_to {p : K.P} {x' : (ext Γ I).V p} (w : WV I A B src p x') :
    WNat I A B src w → ∀ (x : (ext Δ IΔ).V p) (e : (lift σ I).map p x = x'),
      WR I A B src (K.refl p) (subInv σ (subTo σ w x e)) w := by
  induction w with
  | @sup p x' a f ih =>
    intro H x e
    subst e
    refine WR.mk ((ext Γ I).R_refl p _) (A.R_refl p _ a) (fun s k z' r' a'' ra' b => ?_)
    have E₁ := subPt_to σ k x z' r'
    have N := H.nat s s k (K.refl s) z' ((lift σ I).map s (subPt σ k x z' r')) r' E₁ a'' (A.res E₁ a'') ra'
      (A.res_R E₁ a'') b (B.res (edge E₁ (A.res_R E₁ a'')) b) (B.res_R (edge E₁ (A.res_R E₁ a'')) b)
    have M := ih s k ((lift σ I).map s (subPt σ k x z' r')) ((lift σ I).rel (subPt_R σ k x z' r')) (A.res E₁ a'')
      (A.R_trans ra' (A.res_R E₁ a'')) (B.res (edge E₁ (A.res_R E₁ a'')) b) (H.child _ _ _ _ _ _ _)
      ((childIdx IΔ AΔ BΔ srcΔ).map s ⟨⟨subPt σ k x z' r', A.res E₁ a''⟩, B.res (edge E₁ (A.res_R E₁ a'')) b⟩) rfl
    exact resW_left _ (WR.trans _ _ _ M (WR.symm _ _ N))

/-- The forward map after the backward map, on a natural tree, is related to the tree. -/
theorem subTo_inv {p : K.P} {x : (ext Δ IΔ).V p} (w : WVΔ p x) :
    WNatΔ w → WRΔ (K.refl p) (subTo σ (subInv σ w) x rfl) w := by
  induction w with
  | @sup p x a f ih =>
    intro H
    refine WR.mk ((ext Δ IΔ).R_refl p x) ((AΔ).R_refl p x a) (fun s k z r' a'' ra' b => ?_)
    have rΓ : (ext Γ I).R k ((lift σ I).map p x) ((lift σ I).map s z) := (lift σ I).rel r'
    have E₁ := subPt_to σ k x ((lift σ I).map s z) rΓ
    have rzy : (ext Δ IΔ).R (K.refl s) z (subPt σ k x ((lift σ I).map s z) rΓ) :=
      ⟨Δ.R_func r'.fst (Δ.res_R k x.1), E₁.snd⟩
    have raΔ : (AΔ).R rzy a'' (A.res E₁ a'') := A.res_R E₁ a''
    have rbΔ : (BΔ).R (edge rzy raΔ) b (B.res (edge E₁ (A.res_R E₁ a'')) b) :=
      B.res_R (edge E₁ (A.res_R E₁ a'')) b
    have N := H.nat s s k (K.refl s) z (subPt σ k x ((lift σ I).map s z) rΓ) r' rzy a'' (A.res E₁ a'') ra' raΔ b
      (B.res (edge E₁ (A.res_R E₁ a'')) b) rbΔ
    have Hc := H.child s k (subPt σ k x ((lift σ I).map s z) rΓ) (subPt_R σ k x ((lift σ I).map s z) rΓ)
      (A.res E₁ a'') (A.R_trans ra' (A.res_R E₁ a'')) (B.res (edge E₁ (A.res_R E₁ a'')) b)
    have M := ih s k (subPt σ k x ((lift σ I).map s z) rΓ) (subPt_R σ k x ((lift σ I).map s z) rΓ)
      (A.res E₁ a'') (A.R_trans ra' (A.res_R E₁ a'')) (B.res (edge E₁ (A.res_R E₁ a'')) b) Hc
    have ed : (ext Δ IΔ).R (K.refl s)
        ((childIdx IΔ AΔ BΔ srcΔ).map s
          ⟨⟨subPt σ k x ((lift σ I).map s z) rΓ, A.res E₁ a''⟩, B.res (edge E₁ (A.res_R E₁ a'')) b⟩)
        ((childIdx IΔ AΔ BΔ srcΔ).map s ⟨⟨z, a''⟩, b⟩) :=
      (ext Δ IΔ).R_symm ((childIdx IΔ AΔ BΔ srcΔ).rel (edge (edge rzy raΔ) rbΔ))
    have T := subTo_R σ _ _ rfl _ _ rfl ed (resW_R (subChild_edge σ E₁ a'' b) (subInv_nat σ Hc))
    exact WR.trans _ _ _ (WR.symm _ _ T) (WR.trans _ _ _ M (WR.symm _ _ N))

end Substitution

/-! ## The isomorphism -/

section Iso

variable (I : Ty Γ) (A : Ty (ext Γ I)) (B : Ty (ext (ext Γ I) A))
  (src : Tm (ext (ext (ext Γ I) A) B) (I.sub ((wk I).comp ((wk A).comp (wk B))))) (σ : Hom Δ Γ)

/-- **Stability of the indexed W-type under substitution**, up to isomorphism of types of the model. -/
def Ty.W.subIso : Ty.Iso ((Ty.W I A B src).sub (lift σ I))
    (Ty.W (I.sub σ) (A.sub (lift σ I)) (B.sub (lift (lift σ I) A)) (src.sub (lift (lift (lift σ I) A) B))) where
  to := fun _ x w => ⟨subTo σ w.1 x rfl, subTo_nat σ w.2 x rfl⟩
  inv := fun _ _ w => ⟨subInv σ w.1, subInv_nat σ w.2⟩
  to_R := fun {_ _ _ _ _} r {_ _} H => subTo_R σ _ _ rfl _ _ rfl r H
  inv_R := fun {_ _ _ _ _} _ {x _} H => subInv_R σ _ x.2 _ H
  inv_to := fun _ x w => subInv_to σ w.1 w.2 x rfl
  to_inv := fun _ _ w => subTo_inv σ w.1 w.2

/-- The forward map of the isomorphism sends a node to a node, by `rfl`: the shape is kept, and the children are the
images of the children at the restrictions that come from `Δ`. -/
theorem Ty.W.subIso_sup (p : K.P) (x : (ext Δ (I.sub σ)).V p) (a : A.V p ((lift σ I).map p x)) (f)
    (H : WNat I A B src (.sup a f)) :
    ((Ty.W.subIso I A B src σ).to p x ⟨.sup a f, H⟩).1 = .sup a (fun q h y r a' ra b =>
      ((Ty.W.subIso I A B src σ).to q ⟨y.1, (src.sub (lift (lift (lift σ I) A) B)).V q ⟨⟨y, a'⟩, b⟩⟩
        ⟨f q h ((lift σ I).map q y) ((lift σ I).rel r) a' ra b, H.child _ _ _ _ _ _ _⟩).1) :=
  rfl

end Iso

end Sheaf
