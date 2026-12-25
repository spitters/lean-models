/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.WSubstitution

/-!
# The recursor of the indexed W-type under substitution

For a substitution `σ : Hom Δ Γ` the W-type of the substituted data is isomorphic to the substituted W-type
(`Ty.W.subIso`), and not equal to it. This file shows that the recursor `Tm.elim` commutes with substitution along that
isomorphism, and that the isomorphism is coherent for identities and composites.

* `subInvHom`: the backward map of the isomorphism as a substitution from the trees over `Δ` to the trees over `Γ`.
  A motive `X` over the trees over `Γ` gives the motive `X.sub (subInvHom I A B src σ)` over the trees over `Δ`.
* `subArgHom`: the action on the arguments of the constructor. The constructor commutes with it by `rfl`
  (`subArg_sup`), and evaluation of the children commutes with it up to the relation (`subEval_R`).
* `subIH`, `subElimHom`: the action on the induction hypotheses. A hypothesis at a restriction in `Γ` of the arguments
  is the hypothesis at the chosen restriction in `Δ`, at the transported position, transported back.
* `subAlg`: the algebra over `Δ`, the algebra over `Γ` substituted along `subElimHom`.
* `Tm.elim_sub`: **the recursor commutes with substitution**. The recursor over `Δ` of the motive and the algebra above
  is related, at every tree over `Δ`, to the recursor over `Γ` at the image of the tree under the backward map.
  `Tm.elim_sub_to` is the same statement at a tree of the substituted W-type and its image under the forward map.
* `Ty.W.subIso_id_to`, `Ty.W.subIso_id_inv`: the isomorphism at the identity substitution is the identity, up to the
  relation of the trees.
* `Ty.W.subIso_comp_to`, `Ty.W.subIso_comp_inv`: the isomorphism at a composite is the composite of the isomorphisms,
  up to the relation of the trees.
-/

set_option autoImplicit false

universe u

namespace Sheaf

variable {K : BasePreorder.{u}} {Γ Δ Θ : Ctx K}

/-! ## The recursor commutes with substitution -/

section Elim

variable (I : Ty Γ) (A : Ty (ext Γ I)) (B : Ty (ext (ext Γ I) A))
  (src : Tm (ext (ext (ext Γ I) A) B) (I.sub ((wk I).comp ((wk A).comp (wk B))))) (σ : Hom Δ Γ)

local notation "IΔ" => Ty.sub I σ
local notation "AΔ" => Ty.sub A (lift σ I)
local notation "BΔ" => Ty.sub B (lift (lift σ I) A)
local notation "srcΔ" => (Tm.sub src (lift (lift (lift σ I) A) B) :
  Tm (ext (ext (ext Δ (Ty.sub I σ)) (Ty.sub A (lift σ I))) (Ty.sub B (lift (lift σ I) A)))
    (Ty.sub (Ty.sub I σ) (Hom.comp (wk (Ty.sub I σ))
      (Hom.comp (wk (Ty.sub A (lift σ I))) (wk (Ty.sub B (lift (lift σ I) A)))))))
local notation "WΓ" => Ty.W I A B src
local notation "WΔ" => Ty.W IΔ AΔ BΔ srcΔ
local notation "CΓ" => argCtx I A B src (Ty.W I A B src)
local notation "CΔ" => argCtx IΔ AΔ BΔ srcΔ (Ty.W IΔ AΔ BΔ srcΔ)

/-- The backward map of the isomorphism, as a substitution from the trees over `Δ` to the trees over `Γ`. -/
def subInvHom : Hom (ext (ext Δ IΔ) WΔ) (ext (ext Γ I) WΓ) where
  map := fun p y => ⟨(lift σ I).map p y.1, (Ty.W.subIso I A B src σ).inv p y.1 y.2⟩
  rel := fun e => ⟨(lift σ I).rel e.fst, (Ty.W.subIso I A B src σ).inv_R e.fst e.snd⟩

/-- The action of the backward map on the arguments of the constructor: the same shape, and at a restriction in `Γ`
the child at the chosen restriction in `Δ`, at the transported shape and position, restricted back. -/
def subArgHom : Hom CΔ CΓ where
  map := fun p g => ⟨(lift (lift σ I) A).map p g.1,
    ⟨fun q h γ' r b =>
      ⟨resW (subChild_edge σ (subPt_to σ h g.1.1 γ'.1 r.fst) γ'.2 b)
        (subInv σ (g.2.1 q h ⟨subPt σ h g.1.1 γ'.1 r.fst, A.res (subPt_to σ h g.1.1 γ'.1 r.fst) γ'.2⟩
          ⟨subPt_R σ h g.1.1 γ'.1 r.fst, A.R_trans r.snd (A.res_R (subPt_to σ h g.1.1 γ'.1 r.fst) γ'.2)⟩
          (B.res (edge (subPt_to σ h g.1.1 γ'.1 r.fst) (A.res_R (subPt_to σ h g.1.1 γ'.1 r.fst) γ'.2)) b)).1),
        resW_nat _ (subInv_nat σ (g.2.1 q h _ _ _).2)⟩,
      fun q s h h' γ' γ'' r r' b b' rb =>
        (subInv_nat σ ((supHom IΔ AΔ BΔ srcΔ).map p g).2.2).nat q s h h' γ'.1 γ''.1 r.fst r'.fst γ'.2 γ''.2
          r.snd r'.snd b b' rb⟩⟩
  rel := fun e => ⟨(lift (lift σ I) A).rel e.fst, fun s h' γ'' r' b =>
    (WR.inv ((subInvHom I A B src σ).rel ((supHom IΔ AΔ BΔ srcΔ).rel e)).snd).snd.snd s h' γ''.1 r'.fst γ''.2
      r'.snd b⟩

/-- The constructor commutes with the backward map, by `rfl`. -/
theorem subArg_sup (p : K.P) (g : (CΔ).V p) :
    (supHom I A B src).map p ((subArgHom I A B src σ).map p g) =
      (subInvHom I A B src σ).map p ((supHom IΔ AΔ BΔ srcΔ).map p g) :=
  rfl

/-- Evaluation of the children commutes with the backward map, up to the relation: the child of the transported
arguments at a position is related to the image of the child at that position. -/
theorem subEval_R (p : K.P) (g : (CΔ).V p) (b : (BΔ).V p g.1) :
    (ext (ext Γ I) WΓ).R (K.refl p) ((evalHom I A B src).map p ⟨(subArgHom I A B src σ).map p g, b⟩)
      ((subInvHom I A B src σ).map p ((evalHom IΔ AΔ BΔ srcΔ).map p ⟨g, b⟩)) := by
  have E := subPt_to σ (K.refl p) g.1.1 ((lift σ I).map p g.1.1) ((ext Γ I).R_refl p _)
  have N := g.2.2 p p (K.refl p) (K.refl p) g.1
    ⟨subPt σ (K.refl p) g.1.1 ((lift σ I).map p g.1.1) ((ext Γ I).R_refl p _), A.res E g.1.2⟩
    ((ext (ext Δ IΔ) AΔ).R_refl p g.1)
    ⟨subPt_R σ (K.refl p) g.1.1 ((lift σ I).map p g.1.1) ((ext Γ I).R_refl p _), A.res_R E g.1.2⟩
    b (B.res (edge E (A.res_R E g.1.2)) b) (B.res_R (edge E (A.res_R E g.1.2)) b)
  exact ⟨(ext Γ I).R_refl p _, resW_left _ (WR.symm _ _
    (subInv_R σ _ (g.2.1 p (K.refl p) g.1 ((ext (ext Δ IΔ) AΔ).R_refl p g.1) b).2 _ N))⟩

/-- A restriction in `Γ` of the transported arguments is related to the transported chosen restriction in `Δ`. -/
theorem subArg_res {p q : K.P} (h : K.le q p) (g : (CΔ).V p) (γ' : (CΓ).V q)
    (r : (CΓ).R h ((subArgHom I A B src σ).map p g) γ') :
    (CΓ).R (K.refl q) γ' ((subArgHom I A B src σ).map q ((CΔ).res h g)) :=
  (CΓ).R_func r ((subArgHom I A B src σ).rel ((CΔ).res_R h g))

/-- The child at a position of a restriction in `Γ` of the transported arguments is related to the image of the child
of the chosen restriction in `Δ` at the transported position. -/
theorem subIH_edge {p q : K.P} (h : K.le q p) (g : (CΔ).V p) (γ' : (CΓ).V q)
    (r : (CΓ).R h ((subArgHom I A B src σ).map p g) γ') (b : B.V q γ'.1) :
    (ext (ext Γ I) WΓ).R (K.refl q)
      ((subInvHom I A B src σ).map q ((evalHom IΔ AΔ BΔ srcΔ).map q
        ⟨(CΔ).res h g, B.res (subArg_res I A B src σ h g γ' r).fst b⟩))
      ((evalHom I A B src).map q ⟨γ', b⟩) :=
  (ext (ext Γ I) WΓ).R_symm ((ext (ext Γ I) WΓ).R_trans
    ((evalHom I A B src).rel (h := K.refl q) (x := ⟨γ', b⟩)
      (y := ⟨(subArgHom I A B src σ).map q ((CΔ).res h g), B.res (subArg_res I A B src σ h g γ' r).fst b⟩)
      ⟨subArg_res I A B src σ h g γ' r, B.res_R (subArg_res I A B src σ h g γ' r).fst b⟩)
    (subEval_R I A B src σ q ((CΔ).res h g) (B.res (subArg_res I A B src σ h g γ' r).fst b)))

variable (X : Ty (ext (ext Γ I) (Ty.W I A B src)))

local notation "XΔ" => Ty.sub X (subInvHom I A B src σ)

/-- The action of the backward map on the induction hypotheses: the hypothesis at a restriction in `Γ` of the
transported arguments is the hypothesis at the chosen restriction in `Δ`, at the transported position, transported
along `subIH_edge`. -/
def subIH {p : K.P} (g : (CΔ).V p) (φ : (ihTy IΔ AΔ BΔ srcΔ XΔ).V p g) :
    (ihTy I A B src X).V p ((subArgHom I A B src σ).map p g) :=
  ⟨fun q h γ' r b => X.res (subIH_edge I A B src σ h g γ' r b)
      (φ.1 q h ((CΔ).res h g) ((CΔ).res_R h g) (B.res (subArg_res I A B src σ h g γ' r).fst b)),
    fun q s h h' γ' γ'' r r' b b' rb =>
      X.R_trans (X.R_trans (X.R_symm (X.res_R (subIH_edge I A B src σ h g γ' r b) _))
        (φ.2 q s h h' ((CΔ).res h g) ((CΔ).res (K.trans h' h) g) ((CΔ).res_R h g)
          ((CΔ).R_div ((CΔ).res_R h g) ((CΔ).res_R (K.trans h' h) g))
          (B.res (subArg_res I A B src σ h g γ' r).fst b)
          (B.res (subArg_res I A B src σ (K.trans h' h) g γ'' ((CΓ).R_trans r r')).fst b')
          (B.R_trans (B.R_trans (B.R_symm (B.res_R (subArg_res I A B src σ h g γ' r).fst b)) rb)
            (B.res_R (subArg_res I A B src σ (K.trans h' h) g γ'' ((CΓ).R_trans r r')).fst b'))))
        (X.res_R (subIH_edge I A B src σ (K.trans h' h) g γ'' ((CΓ).R_trans r r') b') _)⟩

/-- The action of the backward map on the context of the eliminator. -/
def subElimHom : Hom (elimCtx IΔ AΔ BΔ srcΔ XΔ) (elimCtx I A B src X) where
  map := fun p y => ⟨(subArgHom I A B src σ).map p y.1, subIH I A B src σ X y.1 y.2⟩
  rel := fun {_ _ h y y'} e => ⟨(subArgHom I A B src σ).rel e.fst, fun s h' γ'' r' b =>
    X.R_trans (X.R_trans (X.R_trans
      (X.R_symm (X.res_R (subIH_edge I A B src σ (K.trans h' h) y.1 γ''
        ((CΓ).R_trans ((subArgHom I A B src σ).rel e.fst) r') b) _))
      (y.2.2 s s (K.trans h' h) (K.refl s) ((CΔ).res (K.trans h' h) y.1) ((CΔ).res h' y'.1)
        ((CΔ).res_R (K.trans h' h) y.1)
        ((CΔ).R_func ((CΔ).res_R (K.trans h' h) y.1) ((CΔ).R_trans e.fst ((CΔ).res_R h' y'.1)))
        (B.res (subArg_res I A B src σ (K.trans h' h) y.1 γ''
          ((CΓ).R_trans ((subArgHom I A B src σ).rel e.fst) r')).fst b)
        (B.res (subArg_res I A B src σ h' y'.1 γ'' r').fst b)
        (B.R_trans (B.R_symm (B.res_R (subArg_res I A B src σ (K.trans h' h) y.1 γ''
          ((CΓ).R_trans ((subArgHom I A B src σ).rel e.fst) r')).fst b))
          (B.res_R (subArg_res I A B src σ h' y'.1 γ'' r').fst b))))
      (e.snd s h' ((CΔ).res h' y'.1) ((CΔ).res_R h' y'.1) (B.res (subArg_res I A B src σ h' y'.1 γ'' r').fst b)))
      (X.res_R (subIH_edge I A B src σ h' y'.1 γ'' r' b) _)⟩

variable (alg : Tm (elimCtx I A B src X) (X.sub ((supHom I A B src).comp (wk (ihTy I A B src X)))))

/-- The algebra over `Δ` for the motive pulled back along the backward map: the algebra over `Γ` at the transported
arguments and induction hypotheses. Its type is the type of an algebra over `Δ` because the constructor commutes with
the backward map by `rfl`. -/
def subAlg : Tm (elimCtx IΔ AΔ BΔ srcΔ XΔ)
    ((XΔ).sub ((supHom IΔ AΔ BΔ srcΔ).comp (wk (ihTy IΔ AΔ BΔ srcΔ XΔ)))) :=
  alg.sub (subElimHom I A B src σ X)

/-- **The recursor commutes with substitution.** For a motive `X` and an algebra `alg` over `Γ`, the recursor over
`Δ` of the motive `X.sub (subInvHom I A B src σ)` and the algebra `subAlg I A B src σ X alg` is related, at every
stage and every tree of the W-type of the substituted data, to the recursor over `Γ` substituted along the backward
map of the isomorphism. -/
theorem Tm.elim_sub (p : K.P) (y : (ext (ext Δ IΔ) WΔ).V p) :
    (XΔ).R ((ext (ext Δ IΔ) WΔ).R_refl p y)
      ((Tm.elim (XΔ) (subAlg I A B src σ X alg)).V p y)
      (((Tm.elim X alg).sub (subInvHom I A B src σ)).V p y) := by
  refine Ty.W.induction (I := IΔ) (A := AΔ) (B := BΔ) (src := srcΔ)
    (fun p x w => (XΔ).R ((ext (ext Δ IΔ) WΔ).R_refl p ⟨x, w⟩)
      ((Tm.elim (XΔ) (subAlg I A B src σ X alg)).V p ⟨x, w⟩)
      (((Tm.elim X alg).sub (subInvHom I A B src σ)).V p ⟨x, w⟩)) ?_ p y.1 y.2
  intro p g ih
  have h₁ := Tm.elim_sup (XΔ) (subAlg I A B src σ X alg) p g
  have h₂ := Tm.elim_sup X alg p ((subArgHom I A B src σ).map p g)
  have h₃ : X.R ((ext (ext Γ I) WΓ).R_refl p ((supHom I A B src).map p ((subArgHom I A B src σ).map p g)))
      (alg.V p ⟨(subArgHom I A B src σ).map p g,
        subIH I A B src σ X g ((ihTm (XΔ) (subAlg I A B src σ X alg)).V p g)⟩)
      (alg.V p ⟨(subArgHom I A B src σ).map p g, (ihTm X alg).V p ((subArgHom I A B src σ).map p g)⟩) := by
    refine alg.R (h := K.refl p)
      (γ := ⟨(subArgHom I A B src σ).map p g,
        subIH I A B src σ X g ((ihTm (XΔ) (subAlg I A B src σ X alg)).V p g)⟩)
      (γ' := ⟨(subArgHom I A B src σ).map p g, (ihTm X alg).V p ((subArgHom I A B src σ).map p g)⟩)
      ⟨(CΓ).R_refl p _, ?_⟩
    intro s h' γ'' r' b
    exact X.R_trans (X.R_trans (X.R_symm (X.res_R _ _))
      (ih s (K.trans h' (K.refl p)) ((CΔ).res (K.trans h' (K.refl p)) g).1
        ((CΔ).res_R (K.trans h' (K.refl p)) g).fst
        (B.res (subArg_res I A B src σ (K.trans h' (K.refl p)) g γ''
          ((CΓ).R_trans ((CΓ).R_refl p _) r')).fst b)))
      ((Tm.elim X alg).R (subIH_edge I A B src σ (K.trans h' (K.refl p)) g γ''
        ((CΓ).R_trans ((CΓ).R_refl p _) r') b))
  exact X.R_trans (X.R_trans h₁ h₃) (X.R_symm h₂)

/-- The recursor commutes with substitution, at a tree of the substituted W-type: the recursor over `Δ` at the image
of the tree under the isomorphism is related to the substituted recursor over `Γ` at the tree, along the edge given
by `Ty.Iso.inv_to`. -/
theorem Tm.elim_sub_to (p : K.P) (x : (ext Δ IΔ).V p) (w : ((WΓ).sub (lift σ I)).V p x) :
    X.R (h := K.refl p)
      (γ := (subInvHom I A B src σ).map p ⟨x, (Ty.W.subIso I A B src σ).to p x w⟩)
      (γ' := (lift (lift σ I) WΓ).map p ⟨x, w⟩)
      ⟨(ext Γ I).R_refl p _, (Ty.W.subIso I A B src σ).inv_to p x w⟩
      ((Tm.elim (XΔ) (subAlg I A B src σ X alg)).V p ⟨x, (Ty.W.subIso I A B src σ).to p x w⟩)
      (((Tm.elim X alg).sub (lift (lift σ I) WΓ)).V p ⟨x, w⟩) :=
  X.R_trans (Tm.elim_sub I A B src σ X alg p ⟨x, (Ty.W.subIso I A B src σ).to p x w⟩)
    ((Tm.elim X alg).R (h := K.refl p)
      (γ := (subInvHom I A B src σ).map p ⟨x, (Ty.W.subIso I A B src σ).to p x w⟩)
      (γ' := (lift (lift σ I) WΓ).map p ⟨x, w⟩)
      ⟨(ext Γ I).R_refl p _, (Ty.W.subIso I A B src σ).inv_to p x w⟩)

end Elim

/-! ## Coherence of the isomorphism -/

section Coherence

variable {I : Ty Γ} {A : Ty (ext Γ I)} {B : Ty (ext (ext Γ I) A)}
  {src : Tm (ext (ext (ext Γ I) A) B) (I.sub ((wk I).comp ((wk A).comp (wk B))))}

/-- The forward map at the identity substitution is related to the identity. -/
theorem subTo_id {p : K.P} {x' : (ext Γ I).V p} (w : WV I A B src p x') :
    ∀ (x : (ext Γ I).V p) (e : (lift (Hom.id Γ) I).map p x = x'),
      WR I A B src (K.refl p) (subTo (Hom.id Γ) w x e) w := by
  induction w with
  | sup a f ih =>
    intro x e
    subst e
    exact WR.mk ((ext Γ I).R_refl _ _) (A.R_refl _ _ a) (fun s k z r' a'' ra' b =>
      ih s _ ((lift (Hom.id Γ) I).map s z) _ a'' _ b _ rfl)

/-- The forward map at a composite is related to the composite of the forward maps. -/
theorem subTo_comp (σ : Hom Δ Γ) (τ : Hom Θ Δ) {p : K.P} {x' : (ext Γ I).V p} (w : WV I A B src p x') :
    ∀ (x : (ext Θ (I.sub (σ.comp τ))).V p) (e : (lift (σ.comp τ) I).map p x = x'),
      WR (I.sub (σ.comp τ)) (A.sub (lift (σ.comp τ) I)) (B.sub (lift (lift (σ.comp τ) I) A))
        (src.sub (lift (lift (lift (σ.comp τ) I) A) B)) (K.refl p)
        (subTo τ (subTo σ w ((lift τ (I.sub σ)).map p x) e) x rfl) (subTo (σ.comp τ) w x e) := by
  induction w with
  | sup a f ih =>
    intro x e
    subst e
    exact WR.mk ((ext Θ (I.sub (σ.comp τ))).R_refl _ _) (A.R_refl _ _ a) (fun s k z r' a'' ra' b =>
      ih s _ ((lift (σ.comp τ) I).map s z) _ a'' _ b _ rfl)

end Coherence

section CoherenceIso

variable (I : Ty Γ) (A : Ty (ext Γ I)) (B : Ty (ext (ext Γ I) A))
  (src : Tm (ext (ext (ext Γ I) A) B) (I.sub ((wk I).comp ((wk A).comp (wk B)))))

/-- At the identity substitution the substituted W-type is the W-type, by `rfl`. -/
example : (Ty.W I A B src).sub (lift (Hom.id Γ) I) = Ty.W I A B src := rfl

/-- At the identity substitution the W-type of the substituted data is the W-type, by `rfl`. -/
example : Ty.W (I.sub (Hom.id Γ)) (A.sub (lift (Hom.id Γ) I)) (B.sub (lift (lift (Hom.id Γ) I) A))
    (src.sub (lift (lift (lift (Hom.id Γ) I) A) B)) = Ty.W I A B src := rfl

/-- **The isomorphism at the identity substitution is the identity**: the forward map, up to the relation of the
trees. -/
theorem Ty.W.subIso_id_to (p : K.P) (x : (ext Γ I).V p) (w : (Ty.W I A B src).V p x) :
    (Ty.W I A B src).R ((ext Γ I).R_refl p x) ((Ty.W.subIso I A B src (Hom.id Γ)).to p x w) w :=
  subTo_id w.1 x rfl

/-- The isomorphism at the identity substitution is the identity: the backward map, up to the relation of the
trees. -/
theorem Ty.W.subIso_id_inv (p : K.P) (x : (ext Γ I).V p) (w : (Ty.W I A B src).V p x) :
    (Ty.W I A B src).R ((ext Γ I).R_refl p x) ((Ty.W.subIso I A B src (Hom.id Γ)).inv p x w) w :=
  (Ty.W I A B src).R_trans
    ((Ty.W I A B src).R_symm
      (Ty.W.subIso_id_to I A B src p x ((Ty.W.subIso I A B src (Hom.id Γ)).inv p x w)))
    ((Ty.W.subIso I A B src (Hom.id Γ)).to_inv p x w)

variable (σ : Hom Δ Γ) (τ : Hom Θ Δ)

/-- The substituted W-type at a composite is the substituted W-type substituted again, by `rfl`. -/
example : (Ty.W I A B src).sub (lift (σ.comp τ) I) =
    ((Ty.W I A B src).sub (lift σ I)).sub (lift τ (I.sub σ)) := rfl

/-- The W-type of the data substituted along a composite is the W-type of the data substituted twice, by `rfl`. -/
example : Ty.W (I.sub (σ.comp τ)) (A.sub (lift (σ.comp τ) I)) (B.sub (lift (lift (σ.comp τ) I) A))
      (src.sub (lift (lift (lift (σ.comp τ) I) A) B)) =
    Ty.W ((I.sub σ).sub τ) ((A.sub (lift σ I)).sub (lift τ (I.sub σ)))
      ((B.sub (lift (lift σ I) A)).sub (lift (lift τ (I.sub σ)) (A.sub (lift σ I))))
      ((src.sub (lift (lift (lift σ I) A) B)).sub
        (lift (lift (lift τ (I.sub σ)) (A.sub (lift σ I))) (B.sub (lift (lift σ I) A)))) := rfl

/-- **The isomorphism at a composite is the composite of the isomorphisms**: the forward map for `σ`, substituted
along `τ`, followed by the forward map for `τ` is related to the forward map for the composite. -/
theorem Ty.W.subIso_comp_to (p : K.P) (x : (ext Θ (I.sub (σ.comp τ))).V p)
    (w : ((Ty.W I A B src).sub (lift (σ.comp τ) I)).V p x) :
    (Ty.W (I.sub (σ.comp τ)) (A.sub (lift (σ.comp τ) I)) (B.sub (lift (lift (σ.comp τ) I) A))
        (src.sub (lift (lift (lift (σ.comp τ) I) A) B))).R ((ext Θ (I.sub (σ.comp τ))).R_refl p x)
      ((Ty.W.subIso (I.sub σ) (A.sub (lift σ I)) (B.sub (lift (lift σ I) A))
          (src.sub (lift (lift (lift σ I) A) B)) τ).to p x
        ((Ty.W.subIso I A B src σ).to p ((lift τ (I.sub σ)).map p x) w))
      ((Ty.W.subIso I A B src (σ.comp τ)).to p x w) :=
  subTo_comp σ τ w.1 x rfl

/-- The isomorphism at a composite is the composite of the isomorphisms: the backward map for `τ` followed by the
backward map for `σ`, substituted along `τ`, is related to the backward map for the composite. -/
theorem Ty.W.subIso_comp_inv (p : K.P) (x : (ext Θ (I.sub (σ.comp τ))).V p)
    (w : (Ty.W (I.sub (σ.comp τ)) (A.sub (lift (σ.comp τ) I)) (B.sub (lift (lift (σ.comp τ) I) A))
      (src.sub (lift (lift (lift (σ.comp τ) I) A) B))).V p x) :
    ((Ty.W I A B src).sub (lift (σ.comp τ) I)).R ((ext Θ (I.sub (σ.comp τ))).R_refl p x)
      ((Ty.W.subIso I A B src σ).inv p ((lift τ (I.sub σ)).map p x)
        ((Ty.W.subIso (I.sub σ) (A.sub (lift σ I)) (B.sub (lift (lift σ I) A))
          (src.sub (lift (lift (lift σ I) A) B)) τ).inv p x w))
      ((Ty.W.subIso I A B src (σ.comp τ)).inv p x w) := by
  have h₁ := Ty.W.subIso_comp_to I A B src σ τ p x
    ((Ty.W.subIso I A B src σ).inv p ((lift τ (I.sub σ)).map p x)
      ((Ty.W.subIso (I.sub σ) (A.sub (lift σ I)) (B.sub (lift (lift σ I) A))
        (src.sub (lift (lift (lift σ I) A) B)) τ).inv p x w))
  have h₂ := (Ty.W.subIso I A B src σ).to_inv p ((lift τ (I.sub σ)).map p x)
    ((Ty.W.subIso (I.sub σ) (A.sub (lift σ I)) (B.sub (lift (lift σ I) A))
      (src.sub (lift (lift (lift σ I) A) B)) τ).inv p x w)
  have h₃ := (Ty.W.subIso (I.sub σ) (A.sub (lift σ I)) (B.sub (lift (lift σ I) A))
    (src.sub (lift (lift (lift σ I) A) B)) τ).to_R ((ext Θ ((I.sub σ).sub τ)).R_refl p x) h₂
  have h₄ := (Ty.W.subIso (I.sub σ) (A.sub (lift σ I)) (B.sub (lift (lift σ I) A))
    (src.sub (lift (lift (lift σ I) A) B)) τ).to_inv p x w
  have h₅ := (Ty.W.subIso I A B src (σ.comp τ)).inv_R ((ext Θ (I.sub (σ.comp τ))).R_refl p x)
    (WR.trans _ _ _ (WR.trans _ _ _ (WR.symm _ _ h₁) h₃) h₄)
  have h₆ := (Ty.W.subIso I A B src (σ.comp τ)).inv_to p x
    ((Ty.W.subIso I A B src σ).inv p ((lift τ (I.sub σ)).map p x)
      ((Ty.W.subIso (I.sub σ) (A.sub (lift σ I)) (B.sub (lift (lift σ I) A))
        (src.sub (lift (lift (lift σ I) A) B)) τ).inv p x w))
  exact WR.trans _ _ _ (WR.symm _ _ h₆) h₅

end CoherenceIso

end Sheaf
