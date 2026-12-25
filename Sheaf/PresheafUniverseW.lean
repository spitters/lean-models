/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.PresheafUniversePi
import Sheaf.W

/-!
# The code of the indexed W-type in the universe of presheaves

Let the preorder be small, `K = BasePreorder.lift K₀`, as for the dependent product. Over codes `i` of the indices, `a` of the
shapes and `b` of the positions, and the index `src` of the child at a position, the code at a stage `q` and an element `γ`
of the context is a code `Code.iw` of indexed trees:

* an index (`WIdx`) is a stage `t ≤ q` with an element of `i` at the restriction of `γ` to `t`; the element is boxed with the
  proof that it is an element (`boxCode`, a `sigma` code over the unit code), so that the codes of the shapes can depend on it;
* a shape at an index is an element of `a` there (`WSh`);
* a position of a shape (`WPos`) is a stage `t' ≤ t` with a boxed element of `b` at the restriction of the shape to `t'`;
* the index of the child (`wNxt`) is `src` there, moved to the restriction of `γ`;
* the relations of restriction `shRst`, `posRst` are the relations of the contexts of shapes and of positions along an arrow;
  `WRst` is the relation of trees they give, between the trees at two stages.

So the tree of the code branches over the chosen restrictions only, where the tree of the model (`WV`) branches over all
restrictions; the two agree up to the relation.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid CodedSetoid CodedSetoid.carrier CodedSetoid.code)
open Sheaf.Code

variable {K₀ : BasePreorder.{u}} {Γ : Ctx (BasePreorder.lift K₀)}

/-- The carrier of the boxed code: an element with the proof that it is one. -/
abbrev BoxCar (c : CodedSetoid.{u}) : Type u :=
  (x : c.carrier) × (_ : PLift (c.code.rel c.code x x)) × PUnit.{u + 1}

/-- The boxed code: the same elements and relation, with the proof in the carrier. -/
def boxCode (c : CodedSetoid.{u}) : Code (BoxCar c) :=
  Code.sigma (fun x => c.code.rel c.code x x) c.code (fun _ _ => Code.unit)

section Codes

variable (i : Tm Γ (Ty.U Γ)) (a : Tm (ext Γ (ElCode i)) (Ty.U (ext Γ (ElCode i))))
  (b : Tm (ext (ext Γ (ElCode i)) (ElCode a)) (Ty.U (ext (ext Γ (ElCode i)) (ElCode a))))
  (src : Tm (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b))
    ((ElCode i).sub ((wk (ElCode i)).comp ((wk (ElCode a)).comp (wk (ElCode b))))))

variable {q : (BasePreorder.lift K₀).P} (γ : Γ.V q)

/-- The indices at `(q, γ)`: a stage `t ≤ q` and a boxed element of `i` at `(t, γ_t)`. -/
abbrev WIdx : Type u :=
  (t : (below q).carrier) × (_ : PLift ((stageCode q).rel (stageCode q) t t)) ×
    BoxCar (i.cd (up t) (Γ.at γ t))

/-- The code of the indices. -/
noncomputable def idxCode : Code (WIdx i γ) :=
  Code.sigma (fun t => (stageCode q).rel (stageCode q) t t) (stageCode q)
    (fun t _ => boxCode (i.cd (up t) (Γ.at γ t)))

variable {γ}

/-- The element of the context of indices named by an index. -/
abbrev idxPt (s : WIdx i γ) : (ext Γ (ElCode i)).V (up s.1) :=
  ⟨Γ.at γ s.1, ⟨⟨s.2.2.1, s.2.2.2.1.down⟩⟩⟩

/-- The shapes at an index. -/
abbrev WSh (s : WIdx i γ) : Type u := (a.cd (up s.1) (idxPt i s)).carrier

/-- The elements among the shapes. -/
abbrev shD (s : WIdx i γ) (x : WSh i a s) : Prop := a.dom (idxPt i s) x

/-- The element of the context of shapes named by a shape. -/
abbrev shPt (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) :
    (ext (ext Γ (ElCode i)) (ElCode a)).V (up s.1) :=
  ⟨idxPt i s, ⟨⟨x, d⟩⟩⟩

/-- The positions of a shape: a stage `t' ≤ t` and a boxed element of `b` at the restriction of the shape. -/
abbrev WPos (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) : Type u :=
  (t' : (below (up s.1)).carrier) × (_ : PLift ((stageCode (up s.1)).rel (stageCode (up s.1)) t' t')) ×
    BoxCar (b.cd (up t') ((ext (ext Γ (ElCode i)) (ElCode a)).at (shPt i a s x d) t'))

/-- The code of the positions. -/
noncomputable def posCode (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) : Code (WPos i a b s x d) :=
  Code.sigma (fun t' => (stageCode (up s.1)).rel (stageCode (up s.1)) t' t') (stageCode (up s.1))
    (fun t' _ => boxCode (b.cd (up t') ((ext (ext Γ (ElCode i)) (ElCode a)).at (shPt i a s x d) t')))

/-- The elements among the positions. -/
abbrev posE (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) (y : WPos i a b s x d) : Prop :=
  (posCode i a b s x d).rel (posCode i a b s x d) y y

/-- The element of the context of positions named by a position. -/
noncomputable abbrev posPt (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) (y : WPos i a b s x d) :
    (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).V (up y.1) :=
  ⟨(ext (ext Γ (ElCode i)) (ElCode a)).at (shPt i a s x d) y.1, ⟨⟨y.2.2.1, y.2.2.2.1.down⟩⟩⟩

/-- The edge from the restriction of a restriction of `γ` to its restriction along the composite. -/
theorem nxtEdge (s : (below q).carrier) (t' : (below (up s)).carrier) :
    Γ.R ((BasePreorder.lift K₀).refl (up t')) (Γ.res (upLe t') (Γ.at γ s)) (Γ.at γ (liftStage (upLe s) t')) :=
  Γ.R_func (Γ.res_R (upLe t') (Γ.at γ s)) (resEdge (upLe s) (upLe t') γ)

/-- The index of the child at a position: `src` there, moved to the restriction of `γ`. -/
noncomputable def wNxtEl (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) (y : WPos i a b s x d) :
    (ElCode i).V (up y.1) (Γ.at γ (liftStage (upLe s.1) y.1)) :=
  (ElCode i).res (nxtEdge s.1 y.1) (src.V (up y.1) (posPt i a b s x d y))

/-- The index of the child at a position. -/
noncomputable def wNxt (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) (y : WPos i a b s x d) : WIdx i γ :=
  ⟨liftStage (upLe s.1) y.1, ⟨⟨rfl, rfl⟩⟩, (wNxtEl i a b src s x d y).down.1, ⟨(wNxtEl i a b src s x d y).down.2⟩, ⟨⟩⟩

variable {q' : (BasePreorder.lift K₀).P} {γ' : Γ.V q'}

/-- An index at `(q, γ)` and one of its restrictions at `(q', γ')`. -/
def idxRst (s : WIdx i γ) (s' : WIdx i γ') : Prop :=
  ∃ h : (BasePreorder.lift K₀).le (up s'.1) (up s.1), (ext Γ (ElCode i)).R h (idxPt i s) (idxPt i s')

/-- A shape and one of its restrictions. -/
def shRst (s : WIdx i γ) (s' : WIdx i γ') (x : WSh i a s) (x' : WSh i a s') : Prop :=
  ∃ (d : shD i a s x) (d' : shD i a s' x') (h : (BasePreorder.lift K₀).le (up s'.1) (up s.1)),
    (ext (ext Γ (ElCode i)) (ElCode a)).R h (shPt i a s x d) (shPt i a s' x' d')

/-- A position and one of its restrictions. -/
def posRst (s : WIdx i γ) (x : WSh i a s) (d : shD i a s x) (s' : WIdx i γ') (x' : WSh i a s')
    (d' : shD i a s' x') (y : WPos i a b s x d) (y' : WPos i a b s' x' d') : Prop :=
  ∃ h : (BasePreorder.lift K₀).le (up y'.1) (up y.1),
    (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b)).R h (posPt i a b s x d y) (posPt i a b s' x' d' y')

variable (γ)

/-- The trees of the code at `(q, γ)` and an index. -/
abbrev WCar (s₀ : WIdx i γ) : Type u :=
  WT (WSh i a (γ := γ)) (shD i a) (WPos i a b) (posE i a b) (wNxt i a b src) s₀

/-- The code of the natural trees at `(q, γ)` and an index. The relations of restriction are those of the shapes and the
positions at `(q, γ)` itself. -/
noncomputable def wCodeAt (s₀ : WIdx i γ) : Code (WCar i a b src γ s₀) :=
  Code.iw (idxCode i γ) (shD i a) (fun s => (a.cd (up s.1) (idxPt i s)).code) (posCode i a b) (posE i a b)
    (wNxt i a b src) (shRst i a (γ := γ) (γ' := γ)) (posRst i a b (γ := γ) (γ' := γ)) s₀

variable {γ}

/-- A tree at `(q, γ)` and one of its restrictions at `(q', γ')`: the relation of trees for the relations of
restriction. For `γ' = γ` and the tree itself this states that the tree is natural. -/
def WRst {s : WIdx i γ} {s' : WIdx i γ'} (T : WCar i a b src γ s) (T' : WCar i a b src γ' s') : Prop :=
  IWRel (idxRst i) (shRst i a) (posRst i a b) T T'

/-- The stage `q` among the stages below `q`. -/
abbrev topStage (q : (BasePreorder.lift K₀).P) : (below q).carrier := ⟨q.down, K₀.refl q.down⟩

/-- The index of the root at an element of the context of indices: the stage itself, and the element moved to the
chosen restriction of `γ` along the identity. -/
noncomputable def wRootEl (δ : (ext Γ (ElCode i)).V q) : (ElCode i).V (up (topStage q)) (Γ.at δ.1 (topStage q)) :=
  (ElCode i).res (Γ.res_R (upLe (topStage q)) δ.1) δ.2

/-- The index of the root. -/
noncomputable def wRoot (δ : (ext Γ (ElCode i)).V q) : WIdx i δ.1 :=
  ⟨topStage q, ⟨⟨rfl, rfl⟩⟩, (wRootEl i δ).down.1, ⟨(wRootEl i δ).down.2⟩, ⟨⟩⟩

end Codes

end Sheaf
