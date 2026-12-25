/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.PresheafUniverseW

/-!
# The universe of presheaves is closed under indexed W-types

The codes `wCodeAt` of the trees at a stage and an element of the context form a term `Tm.codeW` of the universe of
presheaves, over the context of the indices.

* The relations of restriction `idxRst`, `shRst`, `posRst` of the indices, the shapes and the positions are edges of
  contexts, so they compose (`idxRst.trans`) and a restriction factors through a restriction to an intermediate stage
  (`idxRst.func`). A position of a restriction of a shape is a position of the shape, at the same stage (`posBack`).
  So the relation of trees `WRst` is transitive (`WRst.trans`) and two restrictions of a tree, the second at a later stage
  than the first, are related (`WRst.func`).
* At two elements of the context related over an identity arrow the relations of the codes are the relations of
  restriction between indices, shapes and positions at equal stages. So the codes are equal (`wCodeAt_eq`), and two trees
  are related by the codes exactly when they are natural and the second is a restriction of the first (`wCodeAt_rel_iff`).
* A tree is restricted along a restriction of its index by restricting the shapes and moving the positions back (`wRes`);
  a natural tree is related to its restriction (`WRst.res`).
* `wPresheaf`, `Tm.codeW`: the presheaf of codes and the term of the universe.
* `codeW_dom_iff`, `codeW_R_iff`: the elements of the decoding of `Tm.codeW` are the natural trees, and its relation along
  an edge is `WRst`.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid CodedSetoid CodedSetoid.carrier CodedSetoid.code)
open Sheaf.Code

/-! ## Relations of trees -/

section Func

variable {S S' S'' : Type u} {A : S → Type u} {D : ∀ s, A s → Prop} {B : ∀ s (x : A s), D s x → Type u}
  {E : ∀ s (x : A s) (d : D s x), B s x d → Prop} {nxt : ∀ s (x : A s) (d : D s x), B s x d → S}
  {A' : S' → Type u} {D' : ∀ s, A' s → Prop} {B' : ∀ s (x : A' s), D' s x → Type u}
  {E' : ∀ s (x : A' s) (d : D' s x), B' s x d → Prop} {nxt' : ∀ s (x : A' s) (d : D' s x), B' s x d → S'}
  {A'' : S'' → Type u} {D'' : ∀ s, A'' s → Prop} {B'' : ∀ s (x : A'' s), D'' s x → Type u}
  {E'' : ∀ s (x : A'' s) (d : D'' s x), B'' s x d → Prop}
  {nxt'' : ∀ s (x : A'' s) (d : D'' s x), B'' s x d → S''}
  {rs₁ : S → S' → Prop} {ra₁ : ∀ s s', A s → A' s' → Prop}
  {rb₁ : ∀ s (x : A s) (d : D s x) s' (x' : A' s') (d' : D' s' x'), B s x d → B' s' x' d' → Prop}
  {rs₂ : S → S'' → Prop} {ra₂ : ∀ s s', A s → A'' s' → Prop}
  {rb₂ : ∀ s (x : A s) (d : D s x) s' (x' : A'' s') (d' : D'' s' x'), B s x d → B'' s' x' d' → Prop}
  {rs₃ : S' → S'' → Prop} {ra₃ : ∀ s s', A' s → A'' s' → Prop}
  {rb₃ : ∀ s (x : A' s) (d : D' s x) s' (x' : A'' s') (d' : D'' s' x'), B' s x d → B'' s' x' d' → Prop}

/-- Two trees related to one tree are related, when their indices are comparable (`c`), the relations of the indices and
the shapes are functional on comparable indices, every pair of related positions has a position of the first tree
related to both, and the children at related positions have comparable indices. -/
theorem IWRel.func (c : S' → S'' → Prop)
    (hs : ∀ s s' s'', c s' s'' → rs₁ s s' → rs₂ s s'' → rs₃ s' s'')
    (ha : ∀ s s' s'' x x' x'', c s' s'' → rs₁ s s' → rs₂ s s'' → ra₁ s s' x x' → ra₂ s s'' x x'' →
      ra₃ s' s'' x' x'')
    (hb : ∀ s x d s' x' d' s'' x'' d'' y' y'', c s' s'' → rs₁ s s' → rs₂ s s'' → ra₁ s s' x x' → ra₂ s s'' x x'' →
      E' s' x' d' y' → E'' s'' x'' d'' y'' → rb₃ s' x' d' s'' x'' d'' y' y'' →
      ∃ y, E s x d y ∧ rb₁ s x d s' x' d' y y' ∧ rb₂ s x d s'' x'' d'' y y'' ∧
        c (nxt' s' x' d' y') (nxt'' s'' x'' d'' y''))
    {s : S} (T : WT A D B E nxt s) :
    ∀ {s' : S'} {T' : WT A' D' B' E' nxt' s'} {s'' : S''} {T'' : WT A'' D'' B'' E'' nxt'' s''}, c s' s'' →
      IWRel rs₁ ra₁ rb₁ T T' → IWRel rs₂ ra₂ rb₂ T T'' → IWRel rs₃ ra₃ rb₃ T' T'' := by
  induction T with
  | sup x d f ih =>
    intro s' T' s'' T'' hc h₁ h₂
    cases T' with
    | sup x' d' f' =>
      cases T'' with
      | sup x'' d'' f'' =>
        obtain ⟨k₁, k₂, k₃⟩ := h₁.inv
        obtain ⟨j₁, j₂, j₃⟩ := h₂.inv
        refine IWRel.mk (hs _ _ _ hc k₁ j₁) (ha _ _ _ _ _ _ hc k₁ j₁ k₂ j₂) (fun y' y'' e' e'' hy => ?_)
        obtain ⟨y, e, r₁, r₂, hc'⟩ := hb _ _ d _ _ d' _ _ d'' y' y'' hc k₁ j₁ k₂ j₂ e' e'' hy
        exact ih y e hc' (k₃ y y' e e' r₁) (j₃ y y'' e e'' r₂)

end Func

section MonoIndex

variable {S S' : Type u} {A : S → Type u} {D : ∀ s, A s → Prop} {B : ∀ s (x : A s), D s x → Type u}
  {E : ∀ s (x : A s) (d : D s x), B s x d → Prop} {nxt : ∀ s (x : A s) (d : D s x), B s x d → S}
  {A' : S' → Type u} {D' : ∀ s, A' s → Prop} {B' : ∀ s (x : A' s), D' s x → Type u}
  {E' : ∀ s (x : A' s) (d : D' s x), B' s x d → Prop} {nxt' : ∀ s (x : A' s) (d : D' s x), B' s x d → S'}
  {rs rs₂ : S → S' → Prop} {ra ra₂ : ∀ s s', A s → A' s' → Prop}
  {rb rb₂ : ∀ s (x : A s) (d : D s x) s' (x' : A' s') (d' : D' s' x'), B s x d → B' s' x' d' → Prop}

/-- A change of the relations of related trees, along a relation `c` of the indices that holds at the roots and is
inherited by the children at positions related by the new relation. -/
theorem IWRel.mono_index (c : S → S' → Prop)
    (hn : ∀ s x d s' x' d' y y', c s s' → rs s s' → ra s s' x x' → E s x d y → E' s' x' d' y' →
      rb₂ s x d s' x' d' y y' → c (nxt s x d y) (nxt' s' x' d' y'))
    (hs : ∀ s s' x x', D s x → D' s' x' → c s s' → rs s s' → ra s s' x x' → rs₂ s s')
    (ha : ∀ s s' x x', D s x → D' s' x' → c s s' → rs s s' → ra s s' x x' → ra₂ s s' x x')
    (hb : ∀ s x d s' x' d' y y', c s s' → rs s s' → ra s s' x x' → E s x d y → E' s' x' d' y' →
      rb₂ s x d s' x' d' y y' → rb s x d s' x' d' y y')
    {s : S} {s' : S'} {T : WT A D B E nxt s} {T' : WT A' D' B' E' nxt' s'} (h : IWRel rs ra rb T T') :
    c s s' → IWRel rs₂ ra₂ rb₂ T T' := by
  induction h with
  | @mk _ _ _ d _ _ d' _ h₁ h₂ _ ih =>
    intro hc
    exact IWRel.mk (hs _ _ _ _ d d' hc h₁ h₂) (ha _ _ _ _ d d' hc h₁ h₂)
      (fun y y' e e' hy => ih y y' e e' (hb _ _ _ _ _ _ _ _ hc h₁ h₂ e e' hy)
        (hn _ _ _ _ _ _ _ _ hc h₁ h₂ e e' hy))

end MonoIndex

/-- A restriction factors through a restriction to an intermediate stage. -/
theorem Ctx.R_factor {K : BasePreorder.{u + 1}} (C : Ctx K) {p q s : K.P} {h₁ : K.le q p} {h₂ : K.le s p}
    (hl : K.le s q) {x : C.V p} {y : C.V q} {z : C.V s} (r₁ : C.R h₁ x y) (r₂ : C.R h₂ x z) : C.R hl y z :=
  C.R_trans (C.res_R hl y) (C.R_func (C.R_trans r₁ (C.res_R hl y)) r₂)

variable {K₀ : BasePreorder.{u}} {Γ : Ctx (BasePreorder.lift K₀)}

/-! ## The relations of restriction -/

section Restriction

variable (i : Tm Γ (Ty.U Γ)) (a : Tm (ext Γ (ElCode i)) (Ty.U (ext Γ (ElCode i))))
  (b : Tm (ext (ext Γ (ElCode i)) (ElCode a)) (Ty.U (ext (ext Γ (ElCode i)) (ElCode a))))
  (src : Tm (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b))
    ((ElCode i).sub ((wk (ElCode i)).comp ((wk (ElCode a)).comp (wk (ElCode b))))))

variable {q q' q'' : (BasePreorder.lift K₀).P} {γ : Γ.V q} {γ' : Γ.V q'} {γ'' : Γ.V q''}

/-- The arrow of a restriction of an index. -/
theorem idxRst.le {s : WIdx i γ} {s' : WIdx i γ'} (k : idxRst i s s') :
    (BasePreorder.lift K₀).le (up s'.1) (up s.1) :=
  Exists.fst k

/-- The edge of a restriction of an index. -/
theorem idxRst.edge {s : WIdx i γ} {s' : WIdx i γ'} (k : idxRst i s s') :
    (ext Γ (ElCode i)).R (idxRst.le i k) (idxPt i s) (idxPt i s') :=
  Exists.snd k

theorem idxRst.trans {s : WIdx i γ} {s' : WIdx i γ'} {s'' : WIdx i γ''} (k : idxRst i s s')
    (k' : idxRst i s' s'') : idxRst i s s'' :=
  ⟨(BasePreorder.lift K₀).trans (idxRst.le i k') (idxRst.le i k),
    (ext Γ (ElCode i)).R_trans (idxRst.edge i k) (idxRst.edge i k')⟩

/-- Two restrictions of an index, the second at a later stage than the first. -/
theorem idxRst.func {s : WIdx i γ} {s' : WIdx i γ'} {s'' : WIdx i γ''} (k : idxRst i s s') (k' : idxRst i s s'')
    (hl : (BasePreorder.lift K₀).le (up s''.1) (up s'.1)) : idxRst i s' s'' :=
  ⟨hl, Ctx.R_factor _ hl (idxRst.edge i k) (idxRst.edge i k')⟩

/-- The indices of a shape and of its restriction. -/
theorem shRst.idx {s : WIdx i γ} {s' : WIdx i γ'} {x : WSh i a s} {x' : WSh i a s'} (k : shRst i a s s' x x') :
    idxRst i s s' := by
  obtain ⟨_, _, h, E⟩ := k
  exact ⟨h, E.fst⟩

theorem shRst.trans {s : WIdx i γ} {s' : WIdx i γ'} {s'' : WIdx i γ''} {x : WSh i a s} {x' : WSh i a s'}
    {x'' : WSh i a s''} (k : shRst i a s s' x x') (k' : shRst i a s' s'' x' x'') : shRst i a s s'' x x'' := by
  obtain ⟨d, _, h, E⟩ := k
  obtain ⟨_, d'', h', E'⟩ := k'
  exact ⟨d, d'', (BasePreorder.lift K₀).trans h' h, (ext (ext Γ (ElCode i)) (ElCode a)).R_trans E E'⟩

/-- Two restrictions of a shape, the second at a later stage than the first. -/
theorem shRst.func {s : WIdx i γ} {s' : WIdx i γ'} {s'' : WIdx i γ''} {x : WSh i a s} {x' : WSh i a s'}
    {x'' : WSh i a s''} (k : shRst i a s s' x x') (k' : shRst i a s s'' x x'')
    (hl : (BasePreorder.lift K₀).le (up s''.1) (up s'.1)) : shRst i a s' s'' x' x'' := by
  obtain ⟨_, d', h, E⟩ := k
  obtain ⟨_, d'', h', E'⟩ := k'
  exact ⟨d', d'', hl, Ctx.R_factor _ hl E E'⟩

/-- Every position is an element of the code of the positions. -/
theorem posE_all {s : WIdx i γ} {x : WSh i a s} {d : shD i a s x} (y : WPos i a b s x d) : posE i a b s x d y :=
  ⟨y.2.1.down, y.2.2.2.1.down, trivial⟩

/-- A position of a restriction of a shape, as a position of the shape at the same stage. -/
noncomputable def posBack {s : WIdx i γ} {s' : WIdx i γ'} {x : WSh i a s} {d : shD i a s x} {x' : WSh i a s'}
    {d' : shD i a s' x'} {h : (BasePreorder.lift K₀).le (up s'.1) (up s.1)}
    (E : (ext (ext Γ (ElCode i)) (ElCode a)).R h (shPt i a s x d) (shPt i a s' x' d')) (y' : WPos i a b s' x' d') :
    WPos i a b s x d :=
  ⟨liftStage h y'.1, ⟨⟨rfl, rfl⟩⟩,
    b.rawRes ((ext (ext Γ (ElCode i)) (ElCode a)).R_symm (atEdge E y'.1)) y'.2.2.1,
    ⟨b.rawRes_dom ((ext (ext Γ (ElCode i)) (ElCode a)).R_symm (atEdge E y'.1)) y'.2.2.2.1.down⟩, ⟨⟩⟩

/-- The edge from a position moved back to the position. -/
theorem posBack_edge {s : WIdx i γ} {s' : WIdx i γ'} {x : WSh i a s} {d : shD i a s x} {x' : WSh i a s'}
    {d' : shD i a s' x'} {h : (BasePreorder.lift K₀).le (up s'.1) (up s.1)}
    (E : (ext (ext Γ (ElCode i)) (ElCode a)).R h (shPt i a s x d) (shPt i a s' x' d')) (y' : WPos i a b s' x' d') :
    (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R ((BasePreorder.lift K₀).refl (up y'.1))
      (posPt i a b s x d (posBack i a b E y')) (posPt i a b s' x' d' y') :=
  ⟨atEdge E y'.1, ElCode.R_of_rel b _
    (rel_symm (b.cd_eq ((ext (ext Γ (ElCode i)) (ElCode a)).R_symm (atEdge E y'.1)))
      (b.rawRes_self ((ext (ext Γ (ElCode i)) (ElCode a)).R_symm (atEdge E y'.1)) y'.2.2.2.1.down))⟩

/-- A position moved back restricts to the position. -/
theorem posBack_rst {s : WIdx i γ} {s' : WIdx i γ'} {x : WSh i a s} {d : shD i a s x} {x' : WSh i a s'}
    {d' : shD i a s' x'} {h : (BasePreorder.lift K₀).le (up s'.1) (up s.1)}
    (E : (ext (ext Γ (ElCode i)) (ElCode a)).R h (shPt i a s x d) (shPt i a s' x' d')) (y' : WPos i a b s' x' d') :
    posRst i a b s x d s' x' d' (posBack i a b E y') y' :=
  ⟨(BasePreorder.lift K₀).refl (up y'.1), posBack_edge i a b E y'⟩

/-- A restriction of a position restricts to the position moved back. -/
theorem posRst.back {s₀ : WIdx i γ''} {x₀ : WSh i a s₀} {d₀ : shD i a s₀ x₀} {s : WIdx i γ} {s' : WIdx i γ'}
    {x : WSh i a s} {d : shD i a s x} {x' : WSh i a s'}
    {d' : shD i a s' x'} {h : (BasePreorder.lift K₀).le (up s'.1) (up s.1)}
    (E : (ext (ext Γ (ElCode i)) (ElCode a)).R h (shPt i a s x d) (shPt i a s' x' d')) {y₀ : WPos i a b s₀ x₀ d₀}
    {y' : WPos i a b s' x' d'} (k : posRst i a b s₀ x₀ d₀ s' x' d' y₀ y') :
    posRst i a b s₀ x₀ d₀ s x d y₀ (posBack i a b E y') := by
  obtain ⟨hy, P⟩ := k
  exact ⟨hy, (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R_trans P
    ((ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R_symm (posBack_edge i a b E y'))⟩

theorem posRst.trans {s : WIdx i γ} {s' : WIdx i γ'} {s'' : WIdx i γ''} {x : WSh i a s} {d : shD i a s x}
    {x' : WSh i a s'} {d' : shD i a s' x'} {x'' : WSh i a s''} {d'' : shD i a s'' x''} {y : WPos i a b s x d}
    {y' : WPos i a b s' x' d'} {y'' : WPos i a b s'' x'' d''} (k : posRst i a b s x d s' x' d' y y')
    (k' : posRst i a b s' x' d' s'' x'' d'' y' y'') : posRst i a b s x d s'' x'' d'' y y'' := by
  obtain ⟨h, P⟩ := k
  obtain ⟨h', P'⟩ := k'
  exact ⟨(BasePreorder.lift K₀).trans h' h, (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R_trans P P'⟩

/-- The children at a position and at one of its restrictions have an index and one of its restrictions. -/
theorem wNxt_rst {s : WIdx i γ} {s' : WIdx i γ'} {x : WSh i a s} {d : shD i a s x} {x' : WSh i a s'}
    {d' : shD i a s' x'} {y : WPos i a b s x d} {y' : WPos i a b s' x' d'}
    (k : posRst i a b s x d s' x' d' y y') : idxRst i (wNxt i a b src s x d y) (wNxt i a b src s' x' d' y') := by
  obtain ⟨h, P⟩ := k
  have A₁ : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up y.1))
      ⟨_, src.V (up y.1) (posPt i a b s x d y)⟩ ⟨_, wNxtEl i a b src s x d y⟩ :=
    ⟨nxtEdge s.1 y.1, (ElCode i).res_R (nxtEdge s.1 y.1) (src.V (up y.1) (posPt i a b s x d y))⟩
  have A₂ : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl (up y'.1))
      ⟨_, src.V (up y'.1) (posPt i a b s' x' d' y')⟩ ⟨_, wNxtEl i a b src s' x' d' y'⟩ :=
    ⟨nxtEdge s'.1 y'.1, (ElCode i).res_R (nxtEdge s'.1 y'.1) (src.V (up y'.1) (posPt i a b s' x' d' y'))⟩
  have B₀ : (ext Γ (ElCode i)).R h ⟨_, src.V (up y.1) (posPt i a b s x d y)⟩
      ⟨_, src.V (up y'.1) (posPt i a b s' x' d' y')⟩ :=
    ⟨((wk (ElCode i)).comp ((wk (ElCode a)).comp (wk (ElCode b)))).rel P, src.R P⟩
  exact ⟨h, (ext Γ (ElCode i)).R_trans ((ext Γ (ElCode i)).R_symm A₁) ((ext Γ (ElCode i)).R_trans B₀ A₂)⟩

/-! ## Restrictions of trees -/

theorem WRst.trans {s : WIdx i γ} {s' : WIdx i γ'} {s'' : WIdx i γ''} {T : WCar i a b src γ s}
    {T' : WCar i a b src γ' s'} {T'' : WCar i a b src γ'' s''} (h : WRst i a b src T T')
    (h' : WRst i a b src T' T'') : WRst i a b src T T'' :=
  IWRel.trans (rs₁ := idxRst i) (ra₁ := shRst i a) (rb₁ := posRst i a b) (rs₂ := idxRst i) (ra₂ := shRst i a)
    (rb₂ := posRst i a b) (rs₃ := idxRst i) (ra₃ := shRst i a) (rb₃ := posRst i a b)
    (fun _ _ _ k k' => idxRst.trans i k k')
    (fun _ _ _ _ _ _ _ _ k k' => shRst.trans i a k k')
    (fun _ _ _ s' x' d' s'' x'' d'' _ y'' _ _ _ kx' _ _ ky => by
      obtain ⟨_, _, h, E⟩ := kx'
      have E' : (ext (ext Γ (ElCode i)) (ElCode a)).R h (shPt i a s' x' d') (shPt i a s'' x'' d'') := E
      exact ⟨posBack i a b E' y'', posE_all i a b _, posRst.back i a b E' ky, posBack_rst i a b E' y''⟩)
    h h'

/-- Two restrictions of a tree, the second at a later stage than the first: the second is a restriction of the
first. -/
theorem WRst.func {s : WIdx i γ} {s' : WIdx i γ'} {s'' : WIdx i γ''} {T : WCar i a b src γ s}
    {T' : WCar i a b src γ' s'} {T'' : WCar i a b src γ'' s''} (h : WRst i a b src T T')
    (h' : WRst i a b src T T'') (hl : (BasePreorder.lift K₀).le (up s''.1) (up s'.1)) : WRst i a b src T' T'' :=
  IWRel.func (rs₁ := idxRst i) (ra₁ := shRst i a) (rb₁ := posRst i a b) (rs₂ := idxRst i) (ra₂ := shRst i a)
    (rb₂ := posRst i a b) (rs₃ := idxRst i) (ra₃ := shRst i a) (rb₃ := posRst i a b)
    (fun (s' : WIdx i γ') (s'' : WIdx i γ'') => (BasePreorder.lift K₀).le (up s''.1) (up s'.1))
    (fun _ _ _ hc k k' => idxRst.func i k k' hc)
    (fun _ _ _ _ _ _ hc _ _ k k' => shRst.func i a k k' hc)
    (fun s x d s' x' d' _ _ _ y' _ _ _ _ kx _ _ _ ky => by
      obtain ⟨_, _, h, E⟩ := kx
      have E' : (ext (ext Γ (ElCode i)) (ElCode a)).R h (shPt i a s x d) (shPt i a s' x' d') := E
      exact ⟨posBack i a b E' y', posE_all i a b _, posBack_rst i a b E' y',
        posRst.trans i a b (posBack_rst i a b E' y') ky, Exists.fst ky⟩)
    T hl h h'

/-- The edge from a shape to its restriction along a restriction of its index. -/
theorem resShEdge {s : WIdx i γ} {s' : WIdx i γ'} (k : idxRst i s s') (x : WSh i a s) (d : shD i a s x) :
    (ext (ext Γ (ElCode i)) (ElCode a)).R (idxRst.le i k) (shPt i a s x d)
      (shPt i a s' (a.rawRes (idxRst.edge i k) x) (a.rawRes_dom (idxRst.edge i k) d)) :=
  ⟨idxRst.edge i k, a.rawRes_R (idxRst.edge i k) d⟩

/-- The restriction of a tree along a restriction of its index: the shapes are restricted, and a position of the
restriction of a shape is a position of the shape. -/
noncomputable def wRes {s : WIdx i γ} {s' : WIdx i γ'} (k : idxRst i s s') :
    WCar i a b src γ s → WCar i a b src γ' s' :=
  WT.map (idxRst i) (fun _ _ k x => a.rawRes (idxRst.edge i k) x)
    (fun _ _ k _ d => a.rawRes_dom (idxRst.edge i k) d)
    (fun _ _ k x d y' => posBack i a b (resShEdge i a k x d) y')
    (fun _ _ _ _ _ _ _ => posE_all i a b _)
    (fun _ _ k x d y' _ => wNxt_rst i a b src (posBack_rst i a b (resShEdge i a k x d) y')) k

/-- A restriction of a tree restricts to the restriction of the tree. -/
theorem WRst.res {s₀ s : WIdx i γ} {s' : WIdx i γ'} (k : idxRst i s s') {T₀ : WCar i a b src γ s₀}
    {T : WCar i a b src γ s} (h : WRst i a b src T₀ T) : WRst i a b src T₀ (wRes i a b src k T) :=
  IWRel.map_right (rs₀ := idxRst i) (ra₀ := shRst i a) (rb₀ := posRst i a b) (rs₁ := idxRst i) (ra := shRst i a)
    (rb := posRst i a b)
    (fun _ _ _ k₀ k => idxRst.trans i k₀ k)
    (fun _ _ _ k _ x d _ kx => shRst.trans i a kx
      ⟨d, a.rawRes_dom (idxRst.edge i k) d, idxRst.le i k, resShEdge i a k x d⟩)
    (fun _ _ _ k _ _ x d _ _ _ _ _ _ ky => posRst.back i a b (resShEdge i a k x d) ky)
    T T₀ k h

/-- The restrictions of two natural trees, the second a restriction of the first, to indices of which the second is
at a later stage than the first. -/
theorem WRst.res_res {p p' : (BasePreorder.lift K₀).P} {ζ : Γ.V p} {ζ' : Γ.V p'} {s₁ : WIdx i γ}
    {s₂ : WIdx i γ'} {s₁' : WIdx i ζ} {s₂' : WIdx i ζ'} (k₁ : idxRst i s₁ s₁') (k₂ : idxRst i s₂ s₂')
    (hl : (BasePreorder.lift K₀).le (up s₂'.1) (up s₁'.1)) {T₁ : WCar i a b src γ s₁} {T₂ : WCar i a b src γ' s₂}
    (H : WRst i a b src T₁ T₂) (n₁ : WRst i a b src T₁ T₁) (n₂ : WRst i a b src T₂ T₂) :
    WRst i a b src (wRes i a b src k₁ T₁) (wRes i a b src k₂ T₂) :=
  WRst.func i a b src (WRst.res i a b src k₁ n₁) (WRst.trans i a b src H (WRst.res i a b src k₂ n₂)) hl

end Restriction

/-! ## The codes at related elements of the context -/

/-- Equal codes have equal boxed codes. -/
theorem boxCode_eq {c c' : CodedSetoid.{u}} (h : CodeEq c c') : (boxCode c).eq (boxCode c') :=
  ⟨h, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ _ _ _ => trivial,
    fun x d => ⟨coe _ _ h x, rel_right h (coe_rel _ _ h d), coe_rel _ _ h d⟩,
    fun x' d' => ⟨coeBack _ _ h x', rel_left h (coeBack_rel _ _ h d'), coeBack_rel _ _ h d'⟩⟩

section Codes

variable (i : Tm Γ (Ty.U Γ)) (a : Tm (ext Γ (ElCode i)) (Ty.U (ext Γ (ElCode i))))
  (b : Tm (ext (ext Γ (ElCode i)) (ElCode a)) (Ty.U (ext (ext Γ (ElCode i)) (ElCode a))))
  (src : Tm (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b))
    ((ElCode i).sub ((wk (ElCode i)).comp ((wk (ElCode a)).comp (wk (ElCode b))))))

variable {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q}

/-- The relation of the codes of the indices at two elements of the context. -/
abbrev idxRel (s : WIdx i γ₁) (s' : WIdx i γ₂) : Prop := (idxCode i γ₁).rel (idxCode i γ₂) s s'

/-- The relation of the codes of the shapes at two indices. -/
abbrev shRel (s : WIdx i γ₁) (s' : WIdx i γ₂) (x : WSh i a s) (x' : WSh i a s') : Prop :=
  CodeRel (a.cd (up s.1) (idxPt i s)) (a.cd (up s'.1) (idxPt i s')) x x'

/-- The relation of the codes of the positions of two shapes. -/
abbrev posRel (s : WIdx i γ₁) (x : WSh i a s) (d : shD i a s x) (s' : WIdx i γ₂) (x' : WSh i a s')
    (d' : shD i a s' x') (y : WPos i a b s x d) (y' : WPos i a b s' x' d') : Prop :=
  (posCode i a b s x d).rel (posCode i a b s' x' d') y y'

/-- Related indices are at the same stage. -/
theorem idxRel_stage {s : WIdx i γ₁} {s' : WIdx i γ₂} (hs : idxRel i s s') : s.1.1 = s'.1.1 :=
  congrArg Subtype.val (stageCode_rel.mp hs.1)

/-- The codes of the indices at related elements of the context are equal. -/
theorem idxCode_eq (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) : (idxCode i γ₁).eq (idxCode i γ₂) :=
  ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun t t' _ _ ht => by
      cases (stageCode_rel.mp ht)
      exact boxCode_eq (i.cd_eq (Γ.at_R e t)),
    fun t d => ⟨t, d, ⟨rfl, rfl⟩⟩, fun t d => ⟨t, d, ⟨rfl, rfl⟩⟩⟩

/-- Related indices name related elements of the context of indices. -/
theorem idxRst_of_rel (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s : WIdx i γ₁} {s' : WIdx i γ₂}
    (hs : idxRel i s s') : idxRst i s s' := by
  obtain ⟨t, d, x, dx, u⟩ := s
  obtain ⟨t', d', x', dx', u'⟩ := s'
  cases (stageCode_rel.mp hs.1)
  exact ⟨(BasePreorder.lift K₀).refl _, Γ.at_R e t, ElCode.R_of_rel i _ hs.2.1⟩

/-- Conversely, for indices at the same stage. -/
theorem idxRel_of_rst {s : WIdx i γ₁} {s' : WIdx i γ₂} (hst : s.1.1 = s'.1.1) (k : idxRst i s s') :
    idxRel i s s' := by
  obtain ⟨⟨t, ht⟩, d, x, dx, u⟩ := s
  obtain ⟨⟨t', ht'⟩, d', x', dx', u'⟩ := s'
  have hst' : t = t' := hst
  cases hst'
  obtain ⟨h, r, hx⟩ := k
  exact ⟨⟨rfl, rfl⟩, ElCode.rel_of_R i r hx, trivial⟩

theorem idxRel.symm (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s : WIdx i γ₁} {s' : WIdx i γ₂}
    (hs : idxRel i s s') : idxRel i s' s :=
  rel_symm (idxCode_eq i e) hs

/-- Related indices have equal codes of shapes. -/
theorem shCode_eq (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s : WIdx i γ₁} {s' : WIdx i γ₂}
    (hs : idxRel i s s') : CodeEq (a.cd (up s.1) (idxPt i s)) (a.cd (up s'.1) (idxPt i s')) := by
  obtain ⟨t, d, x, dx, u⟩ := s
  obtain ⟨t', d', x', dx', u'⟩ := s'
  cases (stageCode_rel.mp hs.1)
  obtain ⟨h, E⟩ := idxRst_of_rel i e hs
  exact a.cd_eq E

/-- Related shapes name related elements of the context of shapes. -/
theorem shRst_of_rel (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s : WIdx i γ₁} {s' : WIdx i γ₂}
    (hs : idxRel i s s') {x : WSh i a s} {x' : WSh i a s'} (hx : shRel i a s s' x x') : shRst i a s s' x x' := by
  have d := rel_left (shCode_eq i a e hs) hx
  have d' := rel_right (shCode_eq i a e hs) hx
  obtain ⟨t, dt, z, dz, u⟩ := s
  obtain ⟨t', dt', z', dz', u'⟩ := s'
  cases (stageCode_rel.mp hs.1)
  obtain ⟨h, E⟩ := idxRst_of_rel i e hs
  exact ⟨d, d', h, E, ElCode.R_of_rel a E hx⟩

/-- Conversely, for shapes at indices at the same stage. -/
theorem shRel_of_rst {s : WIdx i γ₁} {s' : WIdx i γ₂} (hst : s.1.1 = s'.1.1) {x : WSh i a s} {x' : WSh i a s'}
    (k : shRst i a s s' x x') : shRel i a s s' x x' := by
  obtain ⟨⟨t, ht⟩, dt, z, dz, u⟩ := s
  obtain ⟨⟨t', ht'⟩, dt', z', dz', u'⟩ := s'
  have hst' : t = t' := hst
  cases hst'
  obtain ⟨d, d', h, E, hx⟩ := k
  exact ElCode.rel_of_R a E hx

theorem shRel.symm (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s : WIdx i γ₁} {s' : WIdx i γ₂}
    (hs : idxRel i s s') {x : WSh i a s} {x' : WSh i a s'} (hx : shRel i a s s' x x') : shRel i a s' s x' x :=
  rel_symm (shCode_eq i a e hs) hx

/-- Related shapes have equal codes of positions. -/
theorem posCode_eq (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s : WIdx i γ₁} {s' : WIdx i γ₂}
    (hs : idxRel i s s') {x : WSh i a s} {x' : WSh i a s'} (hx : shRel i a s s' x x') {d : shD i a s x}
    {d' : shD i a s' x'} : (posCode i a b s x d).eq (posCode i a b s' x' d') := by
  obtain ⟨t, dt, z, dz, u⟩ := s
  obtain ⟨t', dt', z', dz', u'⟩ := s'
  cases (stageCode_rel.mp hs.1)
  obtain ⟨_, _, h, E⟩ := shRst_of_rel i a e hs hx
  exact ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun t₁ t₂ _ _ ht => by
      cases (stageCode_rel.mp ht)
      exact boxCode_eq (b.cd_eq (Ctx.at_R E t₁)),
    fun t d => ⟨t, d, ⟨rfl, rfl⟩⟩, fun t d => ⟨t, d, ⟨rfl, rfl⟩⟩⟩

/-- Related positions name related elements of the context of positions. -/
theorem posRst_of_rel (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s : WIdx i γ₁} {s' : WIdx i γ₂}
    (hs : idxRel i s s') {x : WSh i a s} {x' : WSh i a s'} (hx : shRel i a s s' x x') {d : shD i a s x}
    {d' : shD i a s' x'} {y : WPos i a b s x d} {y' : WPos i a b s' x' d'}
    (hy : posRel i a b s x d s' x' d' y y') : posRst i a b s x d s' x' d' y y' := by
  obtain ⟨t, dt, z, dz, u⟩ := s
  obtain ⟨t', dt', z', dz', u'⟩ := s'
  cases (stageCode_rel.mp hs.1)
  obtain ⟨_, _, h, E⟩ := shRst_of_rel i a e hs hx
  obtain ⟨t₁, e₁, w, dw, v⟩ := y
  obtain ⟨t₂, e₂, w', dw', v'⟩ := y'
  cases (stageCode_rel.mp hy.1)
  exact ⟨(BasePreorder.lift K₀).refl _, Ctx.at_R E t₁, ElCode.R_of_rel b _ hy.2.1⟩

/-- Related positions are at the same stage. -/
theorem posRel_stage {s : WIdx i γ₁} {s' : WIdx i γ₂} (hs : idxRel i s s') {x : WSh i a s} {x' : WSh i a s'}
    {d : shD i a s x} {d' : shD i a s' x'} {y : WPos i a b s x d} {y' : WPos i a b s' x' d'}
    (hy : posRel i a b s x d s' x' d' y y') : y.1.1 = y'.1.1 := by
  obtain ⟨t, dt, z, dz, u⟩ := s
  obtain ⟨t', dt', z', dz', u'⟩ := s'
  cases (stageCode_rel.mp hs.1)
  exact congrArg Subtype.val (stageCode_rel.mp hy.1)

theorem posRel.symm (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s : WIdx i γ₁} {s' : WIdx i γ₂}
    (hs : idxRel i s s') {x : WSh i a s} {x' : WSh i a s'} (hx : shRel i a s s' x x') {d : shD i a s x}
    {d' : shD i a s' x'} {y : WPos i a b s x d} {y' : WPos i a b s' x' d'}
    (hy : posRel i a b s x d s' x' d' y y') : posRel i a b s' x' d' s x d y' y :=
  rel_symm (posCode_eq i a b e hs hx) hy

/-- The children at related positions have related indices. -/
theorem wNxt_rel (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s : WIdx i γ₁} {s' : WIdx i γ₂}
    (hs : idxRel i s s') {x : WSh i a s} {x' : WSh i a s'} (hx : shRel i a s s' x x') {d : shD i a s x}
    {d' : shD i a s' x'} {y : WPos i a b s x d} {y' : WPos i a b s' x' d'}
    (hy : posRel i a b s x d s' x' d' y y') :
    idxRel i (wNxt i a b src s x d y) (wNxt i a b src s' x' d' y') :=
  idxRel_of_rst i (posRel_stage i a b hs hy) (wNxt_rst i a b src (posRst_of_rel i a b e hs hx hy))

/-- The relations of restriction of the shapes agree on related shapes. -/
theorem shRst_congr (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s₁ s₂ : WIdx i γ₁} {s₁' s₂' : WIdx i γ₂}
    (h₁ : idxRel i s₁ s₁') (h₂ : idxRel i s₂ s₂') {x₁ : WSh i a s₁} {x₂ : WSh i a s₂} {x₁' : WSh i a s₁'}
    {x₂' : WSh i a s₂'} (hx₁ : shRel i a s₁ s₁' x₁ x₁') (hx₂ : shRel i a s₂ s₂' x₂ x₂') :
    shRst i a s₁ s₂ x₁ x₂ ↔ shRst i a s₁' s₂' x₁' x₂' :=
  ⟨fun k => shRst.trans i a
      (shRst_of_rel i a (Γ.R_symm e) (idxRel.symm i e h₁) (shRel.symm i a e h₁ hx₁))
      (shRst.trans i a k (shRst_of_rel i a e h₂ hx₂)),
    fun k => shRst.trans i a (shRst_of_rel i a e h₁ hx₁)
      (shRst.trans i a k (shRst_of_rel i a (Γ.R_symm e) (idxRel.symm i e h₂) (shRel.symm i a e h₂ hx₂)))⟩

/-- The relations of restriction of the positions agree on related positions. -/
theorem posRst_congr (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s₁ s₂ : WIdx i γ₁} {s₁' s₂' : WIdx i γ₂}
    (h₁ : idxRel i s₁ s₁') (h₂ : idxRel i s₂ s₂') {x₁ : WSh i a s₁} {x₂ : WSh i a s₂} {x₁' : WSh i a s₁'}
    {x₂' : WSh i a s₂'} (hx₁ : shRel i a s₁ s₁' x₁ x₁') (hx₂ : shRel i a s₂ s₂' x₂ x₂')
    {d₁ : shD i a s₁ x₁} {d₂ : shD i a s₂ x₂} {d₁' : shD i a s₁' x₁'} {d₂' : shD i a s₂' x₂'}
    {y₁ : WPos i a b s₁ x₁ d₁} {y₂ : WPos i a b s₂ x₂ d₂} {y₁' : WPos i a b s₁' x₁' d₁'}
    {y₂' : WPos i a b s₂' x₂' d₂'} (hy₁ : posRel i a b s₁ x₁ d₁ s₁' x₁' d₁' y₁ y₁')
    (hy₂ : posRel i a b s₂ x₂ d₂ s₂' x₂' d₂' y₂ y₂') :
    posRst i a b s₁ x₁ d₁ s₂ x₂ d₂ y₁ y₂ ↔ posRst i a b s₁' x₁' d₁' s₂' x₂' d₂' y₁' y₂' :=
  ⟨fun k => posRst.trans i a b
      (posRst_of_rel i a b (Γ.R_symm e) (idxRel.symm i e h₁) (shRel.symm i a e h₁ hx₁)
        (posRel.symm i a b e h₁ hx₁ hy₁))
      (posRst.trans i a b k (posRst_of_rel i a b e h₂ hx₂ hy₂)),
    fun k => posRst.trans i a b (posRst_of_rel i a b e h₁ hx₁ hy₁)
      (posRst.trans i a b k (posRst_of_rel i a b (Γ.R_symm e) (idxRel.symm i e h₂) (shRel.symm i a e h₂ hx₂)
        (posRel.symm i a b e h₂ hx₂ hy₂)))⟩

/-- The codes of the trees at related elements of the context and related indices are equal. -/
theorem wCodeAt_eq (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s₁ : WIdx i γ₁} {s₂ : WIdx i γ₂}
    (hs : idxRel i s₁ s₂) : (wCodeAt i a b src γ₁ s₁).eq (wCodeAt i a b src γ₂ s₂) :=
  { eS := idxCode_eq i e
    dA := fun _ _ => Iff.rfl
    dB := fun _ _ _ _ => Iff.rfl
    dA' := fun _ _ => Iff.rfl
    dB' := fun _ _ _ _ => Iff.rfl
    eA := fun _ _ _ _ h => shCode_eq i a e h
    eB := fun _ _ _ _ _ _ _ _ h hx => posCode_eq i a b e h hx
    tS := fun s ds => ⟨coe _ _ (idxCode_eq i e) s, rel_right (idxCode_eq i e) (coe_rel _ _ _ ds),
      coe_rel _ _ _ ds⟩
    tS' := fun s' ds' => ⟨coeBack _ _ (idxCode_eq i e) s', rel_left (idxCode_eq i e) (coeBack_rel _ _ _ ds'),
      coeBack_rel _ _ _ ds'⟩
    tA := fun _ _ x _ _ h d => ⟨coe _ _ (shCode_eq i a e h) x, rel_right (shCode_eq i a e h) (coe_rel _ _ _ d),
      coe_rel _ _ _ d⟩
    tA' := fun _ _ x' _ _ h d' => ⟨coeBack _ _ (shCode_eq i a e h) x',
      rel_left (shCode_eq i a e h) (coeBack_rel _ _ _ d'), coeBack_rel _ _ _ d'⟩
    tB := fun _ _ _ _ _ _ y _ _ h hx ey => ⟨coe _ _ (posCode_eq i a b e h hx) y,
      rel_right (posCode_eq i a b e h hx) (coe_rel _ _ _ ey), coe_rel _ _ _ ey⟩
    tB' := fun _ _ _ _ _ _ y' _ _ h hx ey' => ⟨coeBack _ _ (posCode_eq i a b e h hx) y',
      rel_left (posCode_eq i a b e h hx) (coeBack_rel _ _ _ ey'), coeBack_rel _ _ _ ey'⟩
    nx := fun _ _ _ _ _ _ _ _ _ _ h hx _ _ hy => wNxt_rel i a b src e h hx hy
    rA := fun _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ _ _ _ _ hx₁ hx₂ => shRst_congr i a e h₁ h₂ hx₁ hx₂
    rB := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ hx₁ hx₂ _ _ _ _ hy₁ hy₂ =>
      posRst_congr i a b e h₁ h₂ hx₁ hx₂ hy₁ hy₂
    ix := hs }

/-- The code of the trees at an element of the context and an index, with its equality to itself. -/
noncomputable def wU (γ : Γ.V q) (s₀ : WIdx i γ) (d : idxRel i s₀ s₀) : CodedSetoid.{u} :=
  ⟨_, ⟨wCodeAt i a b src γ s₀, wCodeAt_eq i a b src (Γ.R_refl q γ) d⟩⟩

/-! ## The relation of the codes -/

/-- A tree that is natural for the relations of restriction of the shapes and the positions. -/
theorem WRst.of_true {s s' : WIdx i γ₁} {T : WCar i a b src γ₁ s} {T' : WCar i a b src γ₁ s'}
    (h : IWRel (fun _ _ => True) (shRst i a) (posRst i a b) T T') : WRst i a b src T T' :=
  IWRel.mono (rs := fun _ _ => True) (ra := shRst i a) (rb := posRst i a b) (rs₂ := idxRst i) (ra₂ := shRst i a)
    (rb₂ := posRst i a b) (fun _ _ _ _ _ _ _ k => shRst.idx i a k) (fun _ _ _ _ _ _ _ k => k)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ k => k) h

theorem WRst.to_true {s s' : WIdx i γ₁} {T : WCar i a b src γ₁ s} {T' : WCar i a b src γ₁ s'}
    (h : WRst i a b src T T') : IWRel (fun _ _ => True) (shRst i a) (posRst i a b) T T' :=
  IWRel.mono (rs := idxRst i) (ra := shRst i a) (rb := posRst i a b) (rs₂ := fun _ _ => True) (ra₂ := shRst i a)
    (rb₂ := posRst i a b) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ k => k)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ k => k) h

/-- Trees related by the codes are natural, and the second is a restriction of the first. -/
theorem WRst_of_rel (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s₁ : WIdx i γ₁} {s₂ : WIdx i γ₂}
    {T₁ : WCar i a b src γ₁ s₁} {T₂ : WCar i a b src γ₂ s₂}
    (H : (wCodeAt i a b src γ₁ s₁).rel (wCodeAt i a b src γ₂ s₂) T₁ T₂) :
    WRst i a b src T₁ T₂ ∧ WRst i a b src T₁ T₁ ∧ WRst i a b src T₂ T₂ := by
  obtain ⟨H₀, n₁, n₂⟩ := H
  have N₂ := WRst.of_true i a b src n₂
  refine ⟨?_, WRst.of_true i a b src n₁, N₂⟩
  exact IWRel.trans (rs₁ := idxRel i) (ra₁ := shRel i a) (rb₁ := posRel i a b) (rs₂ := idxRst i)
    (ra₂ := shRst i a) (rb₂ := posRst i a b) (rs₃ := idxRst i) (ra₃ := shRst i a) (rb₃ := posRst i a b)
    (fun _ _ _ h k => idxRst.trans i (idxRst_of_rel i e h) k)
    (fun _ _ _ _ _ _ h _ hx kx => shRst.trans i a (shRst_of_rel i a e h hx) kx)
    (fun _ _ d _ _ d' _ _ _ y _ h _ hx _ ey _ ky =>
      ⟨coe _ _ (posCode_eq i a b e h hx (d := d) (d' := d')) y,
        rel_right (posCode_eq i a b e h hx) (coe_rel _ _ _ ey), coe_rel _ _ _ ey,
        posRst.trans i a b (posRst_of_rel i a b (Γ.R_symm e) (idxRel.symm i e h) (shRel.symm i a e h hx)
          (posRel.symm i a b e h hx (coe_rel _ _ (posCode_eq i a b e h hx) ey))) ky⟩)
    H₀ N₂

/-- Natural trees at related indices, the second a restriction of the first, are related by the codes. -/
theorem rel_of_WRst (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s₁ : WIdx i γ₁} {s₂ : WIdx i γ₂}
    (hs : idxRel i s₁ s₂) {T₁ : WCar i a b src γ₁ s₁} {T₂ : WCar i a b src γ₂ s₂} (H : WRst i a b src T₁ T₂)
    (n₁ : WRst i a b src T₁ T₁) (n₂ : WRst i a b src T₂ T₂) :
    (wCodeAt i a b src γ₁ s₁).rel (wCodeAt i a b src γ₂ s₂) T₁ T₂ :=
  ⟨IWRel.mono_index (rs := idxRst i) (ra := shRst i a) (rb := posRst i a b) (rs₂ := idxRel i) (ra₂ := shRel i a)
      (rb₂ := posRel i a b) (idxRel i)
      (fun _ _ _ _ _ _ _ _ hc _ kx _ _ hy =>
        wNxt_rel i a b src e hc (shRel_of_rst i a (idxRel_stage i hc) kx) hy)
      (fun _ _ _ _ _ _ hc _ _ => hc)
      (fun _ _ _ _ _ _ hc _ kx => shRel_of_rst i a (idxRel_stage i hc) kx)
      (fun _ _ _ _ _ _ _ _ hc _ kx _ _ hy =>
        posRst_of_rel i a b e hc (shRel_of_rst i a (idxRel_stage i hc) kx) hy)
      H hs,
    WRst.to_true i a b src n₁, WRst.to_true i a b src n₂⟩

/-- The relation of the codes of the trees at related elements of the context and related indices: both trees are
natural, and the second is a restriction of the first. -/
theorem wCodeAt_rel_iff (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s₁ : WIdx i γ₁} {s₂ : WIdx i γ₂}
    (hs : idxRel i s₁ s₂) (T₁ : WCar i a b src γ₁ s₁) (T₂ : WCar i a b src γ₂ s₂) :
    (wCodeAt i a b src γ₁ s₁).rel (wCodeAt i a b src γ₂ s₂) T₁ T₂ ↔
      WRst i a b src T₁ T₂ ∧ WRst i a b src T₁ T₁ ∧ WRst i a b src T₂ T₂ :=
  ⟨WRst_of_rel i a b src e, fun H => rel_of_WRst i a b src e hs H.1 H.2.1 H.2.2⟩

/-- Two restrictions of a tree to related indices are related by the codes. -/
theorem rel_of_common {q' : (BasePreorder.lift K₀).P} {γ : Γ.V q'}
    (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {s₁ : WIdx i γ₁} {s₂ : WIdx i γ₂}
    (hs : idxRel i s₁ s₂) {s : WIdx i γ} {T : WCar i a b src γ s} {T₁ : WCar i a b src γ₁ s₁}
    {T₂ : WCar i a b src γ₂ s₂} (h₁ : WRst i a b src T T₁) (h₂ : WRst i a b src T T₂) :
    (wCodeAt i a b src γ₁ s₁).rel (wCodeAt i a b src γ₂ s₂) T₁ T₂ :=
  rel_of_WRst i a b src e hs (WRst.func i a b src h₁ h₂ (idxRst.le i (idxRst_of_rel i e hs)))
    (WRst.func i a b src h₁ h₁ ((BasePreorder.lift K₀).refl _))
    (WRst.func i a b src h₂ h₂ ((BasePreorder.lift K₀).refl _))

end Codes

/-! ## The presheaf of codes -/

/-- The edge between the chosen restrictions of the two ends of an edge. -/
theorem resRelEdge {K : BasePreorder.{u + 1}} {C : Ctx K} {p q s : K.P} {h : K.le q p} {x : C.V p} {y : C.V q}
    (r : C.R h x y) (h' : K.le s q) : C.R (K.refl s) (C.res (K.trans h' h) x) (C.res h' y) :=
  C.R_func (C.res_R (K.trans h' h) x) (C.R_trans r (C.res_R h' y))

section Presheaf

variable (i : Tm Γ (Ty.U Γ)) (a : Tm (ext Γ (ElCode i)) (Ty.U (ext Γ (ElCode i))))
  (b : Tm (ext (ext Γ (ElCode i)) (ElCode a)) (Ty.U (ext (ext Γ (ElCode i)) (ElCode a))))
  (src : Tm (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b))
    ((ElCode i).sub ((wk (ElCode i)).comp ((wk (ElCode a)).comp (wk (ElCode b))))))

/-- The index of the root is an element of the code of the indices. -/
theorem wRoot_dom {q : (BasePreorder.lift K₀).P} (δ : (ext Γ (ElCode i)).V q) :
    idxRel i (wRoot i δ) (wRoot i δ) :=
  ⟨⟨rfl, rfl⟩, (wRootEl i δ).down.2, trivial⟩

/-- The indices of the roots at the two ends of an edge of the context of indices. -/
theorem wRoot_rst {q q' : (BasePreorder.lift K₀).P} {h : (BasePreorder.lift K₀).le q' q}
    {δ : (ext Γ (ElCode i)).V q} {δ' : (ext Γ (ElCode i)).V q'} (E : (ext Γ (ElCode i)).R h δ δ') :
    idxRst i (wRoot i δ) (wRoot i δ') := by
  have e₁ : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl q) δ ⟨Γ.at δ.1 (topStage q), wRootEl i δ⟩ :=
    ⟨Γ.res_R (upLe (topStage q)) δ.1, (ElCode i).res_R (Γ.res_R (upLe (topStage q)) δ.1) δ.2⟩
  have e₂ : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl q') δ' ⟨Γ.at δ'.1 (topStage q'), wRootEl i δ'⟩ :=
    ⟨Γ.res_R (upLe (topStage q')) δ'.1, (ElCode i).res_R (Γ.res_R (upLe (topStage q')) δ'.1) δ'.2⟩
  exact ⟨h, (ext Γ (ElCode i)).R_trans ((ext Γ (ElCode i)).R_symm e₁) ((ext Γ (ElCode i)).R_trans E e₂)⟩

/-- The indices of the roots at related elements of the context of indices are related. -/
theorem wRoot_rel {q : (BasePreorder.lift K₀).P} {δ₁ δ₂ : (ext Γ (ElCode i)).V q}
    (E : (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl q) δ₁ δ₂) : idxRel i (wRoot i δ₁) (wRoot i δ₂) :=
  idxRel_of_rst i rfl (wRoot_rst i E)

/-- The presheaf of the codes of the trees at a stage and an element of the context of indices. -/
noncomputable def wPresheaf {p : (BasePreorder.lift K₀).P} (δ : (ext Γ (ElCode i)).V p) :
    CodePresheaf (BasePreorder.lift K₀) p where
  c := fun _ h => wU i a b src ((ext Γ (ElCode i)).res h δ).1 (wRoot i ((ext Γ (ElCode i)).res h δ))
    (wRoot_dom i _)
  ρ := fun _ _ h h' => wRes i a b src (wRoot_rst i (resEdge h h' δ))
  ρ_rel := fun _ _ h h' {_ _} H => by
    obtain ⟨H₀, n₁, n₂⟩ := WRst_of_rel i a b src (Γ.R_refl _ _) H
    exact rel_of_common i a b src (Γ.R_refl _ _) (wRoot_dom i _)
      (WRst.res i a b src (wRoot_rst i (resEdge h h' δ)) n₁)
      (WRst.trans i a b src H₀ (WRst.res i a b src (wRoot_rst i (resEdge h h' δ)) n₂))
  ρ_refl := fun _ h {_} H => by
    obtain ⟨_, n, _⟩ := WRst_of_rel i a b src (Γ.R_refl _ _) H
    exact rel_of_common i a b src (Γ.R_refl _ _) (wRoot_dom i _)
      (WRst.res i a b src (wRoot_rst i (resEdge h ((BasePreorder.lift K₀).refl _) δ)) n) n
  ρ_trans := fun _ _ _ h h' h'' {_} H => by
    obtain ⟨_, n, _⟩ := WRst_of_rel i a b src (Γ.R_refl _ _) H
    have n₁ := WRst.res i a b src (wRoot_rst i (resEdge h h' δ)) n
    exact rel_of_common i a b src (Γ.R_refl _ _) (wRoot_dom i _)
      (WRst.trans i a b src n₁ (WRst.res i a b src
        (wRoot_rst i (resEdge ((BasePreorder.lift K₀).trans h' h) h'' δ))
        (WRst.func i a b src n₁ n₁ ((BasePreorder.lift K₀).refl _))))
      (WRst.res i a b src (wRoot_rst i (resEdge h ((BasePreorder.lift K₀).trans h'' h') δ)) n)

/-- The code of the indexed W-type, as a term of the universe over the context of indices. -/
noncomputable def Tm.codeW : Tm (ext Γ (ElCode i)) (Ty.U (ext Γ (ElCode i))) where
  V := fun _ δ => wPresheaf i a b src δ
  R := fun {_ _ h δ δ'} r =>
    ⟨fun _ h' => wCodeAt_eq i a b src (resRelEdge r h').fst (wRoot_rel i (resRelEdge r h')),
      fun _ _ h' h'' _ _ H => by
        obtain ⟨H₀, n₁, n₂⟩ := WRst_of_rel i a b src (resRelEdge r h').fst H
        exact rel_of_common i a b src (resRelEdge r ((BasePreorder.lift K₀).trans h'' h')).fst
          (wRoot_rel i (resRelEdge r ((BasePreorder.lift K₀).trans h'' h')))
          (WRst.res i a b src (wRoot_rst i (resEdge ((BasePreorder.lift K₀).trans h' h) h'' δ)) n₁)
          (WRst.trans i a b src H₀ (WRst.res i a b src (wRoot_rst i (resEdge h' h'' δ')) n₂))⟩

/-! ## The decoding -/

/-- The elements of the decoding of the code of the W-type are the natural trees. -/
theorem codeW_dom_iff {p : (BasePreorder.lift K₀).P} {δ : (ext Γ (ElCode i)).V p}
    (T : ((Tm.codeW i a b src).cd p δ).carrier) :
    CodeRel ((Tm.codeW i a b src).cd p δ) ((Tm.codeW i a b src).cd p δ) T T ↔ WRst i a b src T T :=
  ⟨fun H => (WRst_of_rel i a b src (Γ.R_refl _ _) H).2.1,
    fun n => rel_of_WRst i a b src (Γ.R_refl _ _) (wRoot_dom i _) n n n⟩

/-- The relation of the decoding of the code of the W-type along an edge is the relation of restriction of the
trees. -/
theorem codeW_R_iff {p q : (BasePreorder.lift K₀).P} {h : (BasePreorder.lift K₀).le q p}
    {δ : (ext Γ (ElCode i)).V p} {δ' : (ext Γ (ElCode i)).V q} (r : (ext Γ (ElCode i)).R h δ δ')
    (X : (ElCode (Tm.codeW i a b src)).V p δ) (Y : (ElCode (Tm.codeW i a b src)).V q δ') :
    (ElCode (Tm.codeW i a b src)).R r X Y ↔ WRst i a b src X.down.1 Y.down.1 := by
  have nX := (codeW_dom_iff i a b src X.down.1).mp X.down.2
  have E := resRelEdge r ((BasePreorder.lift K₀).refl q)
  have nR := WRst.res i a b src (wRoot_rst i (resEdge ((BasePreorder.lift K₀).refl p) h δ)) nX
  exact ⟨fun H => WRst.trans i a b src nR (WRst_of_rel i a b src E.fst H).1,
    fun H => rel_of_common i a b src E.fst (wRoot_rel i E) nR H⟩

end Presheaf

end Sheaf
