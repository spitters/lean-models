/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafFull
import SheafModel.FullFormers
import SheafModel.PresheafInv

/-!
# The inversion of the trees of the presheaf model

The elements of the family of the trees of a signature in the presheaf model are, through `wTo` and `wInv`, the
natural trees `Sheaf.WV` of the indexed W-type of the model over the context of the signatures.

* `WV.shapeOf`, `WV.argsOf`: the shape and the children of a tree, and `WR.args`: related trees have related shapes
  and children.
* `chS`: the children of a node of the model as the subtrees (`WChildren`) of the signature; it is inverse to
  `mkChildren` up to the relations (`chS_mk`, `mk_chS`), and natural along the arrows of stages (`chS_rel`).
* `shapeS`, `childS`: the shape and the subtrees of an element of the family of the trees.
* `wAccS`: every element is well-founded (`WAcc`), by induction on a tree for all the elements whose tree is
  related to it.
* `presheafWInv K₀ : WInv (presheafFull K₀).C (presheafFull K₀).w.toWFormer`.
* `presheafInv K₀ : FullInv (presheafFull K₀).toFormers`: all the inversions, with those of
  `SheafModel.PresheafInv` and accessibility at the stages (`accOfEl`).

No definition or theorem of this file depends on an axiom.
-/

set_option autoImplicit false

universe u

namespace Sheaf

variable {K : BasePreorder.{u}} {Γ : Ctx K} {I : Ty Γ} {A : Ty (ext Γ I)} {B : Ty (ext (ext Γ I) A)}
  {src : Tm (ext (ext (ext Γ I) A) B) (I.sub ((wk I).comp ((wk A).comp (wk B))))}

/-- The shape of a tree. -/
def WV.shapeOf {p : K.P} {x : (ext Γ I).V p} : WV I A B src p x → A.V p x
  | .sup a _ => a

/-- The children of a natural tree, as an element of the type of the children at its shape. -/
def WV.argsOf {p : K.P} {x : (ext Γ I).V p} : (w : WV I A B src p x) → WNat I A B src w →
    (childrenTy I A B src (Ty.W I A B src)).V p ⟨x, w.shapeOf⟩
  | .sup a f, H => (nodeArgs a f H).2

/-- A natural tree is the node of its shape and children. -/
theorem WV.sup_argsOf {p : K.P} {x : (ext Γ I).V p} (w : WV I A B src p x) (H : WNat I A B src w) :
    WR I A B src (K.refl p) w ((supHom I A B src).map p ⟨⟨x, w.shapeOf⟩, w.argsOf H⟩).2.1 := by
  cases w with
  | sup a f => exact WR.refl H

/-- Related trees have related shapes and children. -/
theorem WR.args {p q : K.P} {x : (ext Γ I).V p} {y : (ext Γ I).V q} {h : K.le q p} {w : WV I A B src p x}
    {w' : WV I A B src q y} (Hw : WNat I A B src w) (Hw' : WNat I A B src w') (H : WR I A B src h w w') :
    (argCtx I A B src (Ty.W I A B src)).R h ⟨⟨x, w.shapeOf⟩, w.argsOf Hw⟩ ⟨⟨y, w'.shapeOf⟩, w'.argsOf Hw'⟩ := by
  cases w with
  | sup a f =>
    cases w' with
    | sup a' f' =>
      exact H.inv.elim fun e H' => H'.elim fun ra hf =>
        ⟨⟨e, ra⟩, fun s k γ'' r' b => hf s k γ''.1 r'.fst γ''.2 r'.snd b⟩

end Sheaf

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code)

namespace PresheafModel

variable {K₀ : BasePreorder.{u}} {ℓI ℓA ℓB : Nat}

local notation "𝕂" => BasePreorder.lift K₀
local notation "ℂ" => presheafCore (BasePreorder.lift K₀)
local notation "ΓI" => SigICtx (BasePreorder.lift K₀) ℓI ℓA ℓB
local notation "ΓA" => SigACtx (BasePreorder.lift K₀) ℓI ℓA ℓB
local notation "ΓB" => SigBCtx (BasePreorder.lift K₀) ℓI ℓA ℓB
local notation "TI" => ElCode (sigI (BasePreorder.lift K₀) ℓI ℓA ℓB)
local notation "TA" => ElCode (sigA (BasePreorder.lift K₀) ℓI ℓA ℓB)
local notation "TB" => ElCode (sigB (BasePreorder.lift K₀) ℓI ℓA ℓB)
local notation "tSrc" => sigSrc (BasePreorder.lift K₀) ℓI ℓA ℓB
local notation "𝕎" => WT K₀ ℓI ℓA ℓB

/-! ## The subtrees of a node of the model -/

section Node

variable {p q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
  (D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB)
  (i : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h D.I))
  (a : ((presheafCore (BasePreorder.lift K₀)).S q).El (D.A.fam h i))

/-- The restrictions of a shape to two stages are related. -/
theorem canDiv {s' t : (𝕂).P} (h' : (𝕂).le s' q) (h'' : (𝕂).le t s') :
    (ΓA).R h'' (canPt h D i a h') (canPt h D i a ((𝕂).trans h'' h')) :=
  Ctx.R_div _ (canEdge h D i a h') (canEdge h D i a ((𝕂).trans h'' h'))

variable {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)

/-- **The subtrees of a node of the model**: the children at the restrictions of the shape with the same
signature. -/
noncomputable def chS (f : (childrenTy TI TA TB tSrc 𝕎).V q (shPt h D i a)) : WChildren ℂ D (wFam lv D) h i a where
  f := fun {s'} k b => wInv lv.2.2.2 (f.1 s' k (canPt h D i a k) (canEdge h D i a k) b)
  coh := fun {s' t} h' h'' b b₂ rb =>
    wInv_R lv.2.2.2
      ((childIdx TI TA TB tSrc).rel (h := h'') (x := ⟨canPt h D i a h', b⟩)
        (y := ⟨canPt h D i a ((𝕂).trans h'' h'), b₂⟩) ⟨canDiv h D i a h' h'', elB_R (canDiv h D i a h' h'') rb⟩)
      (f.2 s' t h' h'' (canPt h D i a h') (canPt h D i a ((𝕂).trans h'' h')) (canEdge h D i a h')
        (canDiv h D i a h' h'') b b₂ (elB_R (canDiv h D i a h' h'') rb))

/-- The subtrees of the node of the model of the subtrees of a node are these subtrees. -/
theorem chS_mk (c : WChildren ℂ D (wFam lv D) h i a) {s' : (𝕂).P} (k : (𝕂).le s' q)
    (b : ((ℂ).S s').El (D.B ((𝕂).trans k h) (resR ℂ h k i) (D.resA h k i a))) :
    Related ((ℂ).S s') ((chS h D i a lv (mkChildren h D i a lv c)).f k b) (c.f k b) := by
  have r0 := canBack h D i a k (canEdge h D i a k)
  have eI := (childIdx TI TA TB tSrc).rel (h := (𝕂).refl s') (x := ⟨canPt h D i a k, b⟩)
    (y := ⟨canPt h D i a k, (TB).res r0 b⟩) ⟨r0, (TB).res_R r0 b⟩
  have h1 := wInv_R lv.2.2.2 eI ((𝕎).R_symm ((𝕎).res_R ((ΓI).R_symm eI)
    (wTo lv.2.2.2 (c.f k ((TB).res r0 b)))))
  have h2 := wInv_to lv.2.2.2 (c.f k ((TB).res r0 b))
  have h3 : Related ((ℂ).S s') (c.f k ((TB).res r0 b)) (c.f k b) :=
    c.resp k (Related.symm (ElAlong.related (C := ℂ) (elB_along r0 ((TB).res_R r0 b))))
  exact Related.trans (ElAlong.related (C := ℂ) h1) (Related.trans h2 h3)

/-- The children of a node of the model are the children of the node of its subtrees. -/
theorem mk_chS (f : (childrenTy TI TA TB tSrc 𝕎).V q (shPt h D i a)) :
    (argCtx TI TA TB tSrc 𝕎).R ((𝕂).refl q) ⟨shPt h D i a, f⟩
      ⟨shPt h D i a, mkChildren h D i a lv (chS h D i a lv f)⟩ := by
  refine ⟨(ΓA).R_refl q _, ?_⟩
  intro s' k' γ'' r' b
  have r0 := canBack h D i a k' r'
  have N := f.2 s' s' k' ((𝕂).refl s') γ'' (canPt h D i a k') r' r0 b ((TB).res r0 b) ((TB).res_R r0 b)
  have T := wTo_inv lv.2.2.2 (f.1 s' k' (canPt h D i a k') (canEdge h D i a k') ((TB).res r0 b))
  exact WR.trans _ _ _ (WR.trans _ _ _ N (WR.symm _ _ T))
    ((𝕎).res_R _ (wTo lv.2.2.2 ((chS h D i a lv f).f k' ((TB).res r0 b))))

end Node

/-- **The subtrees of nodes of the model related along an arrow are related.** -/
theorem chS_rel {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {p p' s t : (𝕂).P} {k : (𝕂).le t s} {D : WSig ℂ p ℓI ℓA ℓB}
    {D' : WSig ℂ p' ℓI ℓA ℓB} {h : (𝕂).le s p} {h' : (𝕂).le t p'}
    {i : ((ℂ).S s).El ((ℂ).resU h D.I)} {a : ((ℂ).S s).El (D.A.fam h i)}
    {i' : ((ℂ).S t).El ((ℂ).resU h' D'.I)} {a' : ((ℂ).S t).El (D'.A.fam h' i')}
    {f : (childrenTy TI TA TB tSrc 𝕎).V s (shPt h D i a)} {f' : (childrenTy TI TA TB tSrc 𝕎).V t (shPt h' D' i' a')}
    (E : (argCtx TI TA TB tSrc 𝕎).R k ⟨shPt h D i a, f⟩ ⟨shPt h' D' i' a', f'⟩) {r : (𝕂).P} (k' : (𝕂).le r t)
    {b : ((ℂ).S r).El (D.B ((𝕂).trans ((𝕂).trans k' k) h) (resR ℂ h ((𝕂).trans k' k) i)
      (D.resA h ((𝕂).trans k' k) i a))}
    {b' : ((ℂ).S r).El (D'.B ((𝕂).trans k' h') (resR ℂ h' k' i') (D'.resA h' k' i' a'))}
    (rb : Related ((ℂ).S r) b b') :
    Related ((ℂ).S r) ((chS h D i a lv f).f ((𝕂).trans k' k) b) ((chS h' D' i' a' lv f').f k' b') := by
  have eA : (ΓA).R ((𝕂).refl r) (canPt h D i a ((𝕂).trans k' k)) (canPt h' D' i' a' k') :=
    Ctx.R_div _ (h' := (𝕂).refl r) (canEdge h D i a ((𝕂).trans k' k))
      ((ΓA).R_trans E.fst (canEdge h' D' i' a' k'))
  have rB : (TB).R eA b b' := elB_R eA (ElAlong.of_related rb)
  have n := f.2 r r ((𝕂).trans k' k) ((𝕂).refl r) (canPt h D i a ((𝕂).trans k' k)) (canPt h' D' i' a' k')
    (canEdge h D i a ((𝕂).trans k' k)) eA b b' rB
  have m := E.snd r k' (canPt h' D' i' a' k') (canEdge h' D' i' a' k') b'
  have e₁ : (ΓI).R ((𝕂).refl r) ((childIdx TI TA TB tSrc).map r ⟨canPt h D i a ((𝕂).trans k' k), b⟩)
      ((childIdx TI TA TB tSrc).map r ⟨canPt h' D' i' a' k', b'⟩) :=
    (childIdx TI TA TB tSrc).rel (h := (𝕂).refl r) (x := ⟨canPt h D i a ((𝕂).trans k' k), b⟩)
      (y := ⟨canPt h' D' i' a' k', b'⟩) ⟨eA, rB⟩
  have e₂ := (ΓI).R_refl r ((childIdx TI TA TB tSrc).map r ⟨canPt h' D' i' a' k', b'⟩)
  exact ElAlong.related (C := ℂ) (wInv_R lv.2.2.2 (k := (𝕂).refl r) e₁ ((𝕎).R_trans (r₁ := e₁) (r₂ := e₂) n m))

/-! ## The shape and the subtrees of an element -/

section Elem

variable {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {p q : (BasePreorder.lift K₀).P}
  (D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB) (h : (BasePreorder.lift K₀).le q p)
  (i : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h D.I))
  (x : ((presheafCore (BasePreorder.lift K₀)).S q).El ((wFam lv D).fam h i))

/-- The tree of an element of the family of the trees. -/
noncomputable abbrev treeS : (𝕎).V q (sigPt h D i) := wTo lv.2.2.2 (δ := sigPt h D i) x

/-- **The shape of a tree.** -/
noncomputable def shapeS : ((ℂ).S q).El (D.A.fam h i) := (treeS lv D h i x).1.shapeOf

/-- The children of the tree of an element. -/
noncomputable def argsS : (childrenTy TI TA TB tSrc 𝕎).V q (shPt h D i (shapeS lv D h i x)) :=
  (treeS lv D h i x).1.argsOf (treeS lv D h i x).2

/-- **The subtrees of a tree.** -/
noncomputable def childS : WChildren ℂ D (wFam lv D) h i (shapeS lv D h i x) :=
  chS h D i (shapeS lv D h i x) lv (argsS lv D h i x)

end Elem

/-- **The shapes and the children of elements related along an arrow are related**, for signatures that agree
below the later stage. -/
theorem argsS_along {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {p p' s t : (𝕂).P} (k : (𝕂).le t s) {D : WSig ℂ p ℓI ℓA ℓB}
    {D' : WSig ℂ p' ℓI ℓA ℓB} {h : (𝕂).le s p} {h' : (𝕂).le t p'} (H : SigSpan ((𝕂).trans k h) h' D D')
    {i : ((ℂ).S s).El ((ℂ).resU h D.I)} {i' : ((ℂ).S t).El ((ℂ).resU h' D'.I)}
    {x : ((ℂ).S s).El ((wFam lv D).fam h i)} {x' : ((ℂ).S t).El ((wFam lv D').fam h' i')}
    (ri : ElAlong ℂ k i i') (rx : ElAlong ℂ k x x') :
    (argCtx TI TA TB tSrc 𝕎).R k ⟨shPt h D i (shapeS lv D h i x), argsS lv D h i x⟩
      ⟨shPt h' D' i' (shapeS lv D' h' i' x'), argsS lv D' h' i' x'⟩ :=
  WR.args _ _ (wTo_R lv.2.2.2 (sigEdge k (X := ⟨p, h, D⟩) (Y := ⟨p', h', D'⟩) H ri) rx)

/-- The shapes and the subtrees of elements related along an arrow are related. -/
theorem nodeS_along {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {p p' s t : (𝕂).P} (k : (𝕂).le t s) {D : WSig ℂ p ℓI ℓA ℓB}
    {D' : WSig ℂ p' ℓI ℓA ℓB} {h : (𝕂).le s p} {h' : (𝕂).le t p'} (H : SigSpan ((𝕂).trans k h) h' D D')
    {i : ((ℂ).S s).El ((ℂ).resU h D.I)} {i' : ((ℂ).S t).El ((ℂ).resU h' D'.I)}
    {x : ((ℂ).S s).El ((wFam lv D).fam h i)} {x' : ((ℂ).S t).El ((wFam lv D').fam h' i')}
    (ri : ElAlong ℂ k i i') (rx : ElAlong ℂ k x x') :
    ElAlong ℂ k (shapeS lv D h i x) (shapeS lv D' h' i' x') ∧
    ∀ {r : (𝕂).P} (k' : (𝕂).le r t)
      (b : ((ℂ).S r).El (D.B ((𝕂).trans ((𝕂).trans k' k) h) (resR ℂ h ((𝕂).trans k' k) i)
        (D.resA h ((𝕂).trans k' k) i (shapeS lv D h i x))))
      (b' : ((ℂ).S r).El (D'.B ((𝕂).trans k' h') (resR ℂ h' k' i') (D'.resA h' k' i' (shapeS lv D' h' i' x')))),
      Related ((ℂ).S r) b b' →
      Related ((ℂ).S r) ((childS lv D h i x).f ((𝕂).trans k' k) b) ((childS lv D' h' i' x').f k' b') :=
  ⟨elA_along (argsS_along lv k H ri rx).fst.fst (argsS_along lv k H ri rx).fst.snd,
    fun k' _ _ rb => chS_rel lv (argsS_along lv k H ri rx) k' rb⟩

/-! ## The node of the shape and the subtrees -/

section Sup

variable {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {p q : (BasePreorder.lift K₀).P}
  (D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB) (h : (BasePreorder.lift K₀).le q p)
  (i : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h D.I))

/-- **A tree is the node of its shape and subtrees.** -/
theorem specS (x : ((ℂ).S q).El ((wFam lv D).fam h i)) :
    ((ℂ).S q).Eqv _ x (wSup h D i (shapeS lv D h i x) lv (childS lv D h i x)) :=
  Related.eqv (Related.trans (Related.symm (wInv_to lv.2.2.2 (δ := sigPt h D i) x))
    (ElAlong.related (C := ℂ) (wInv_R lv.2.2.2 ((ΓI).R_refl q (sigPt h D i)) (w := treeS lv D h i x)
      (w' := ((supHom TI TA TB tSrc).map q ⟨shPt h D i (shapeS lv D h i x),
        mkChildren h D i (shapeS lv D h i x) lv (childS lv D h i x)⟩).2)
      (WR.trans _ _ _ (WV.sup_argsOf (treeS lv D h i x).1 (treeS lv D h i x).2)
        ((supHom TI TA TB tSrc).rel (mk_chS h D i (shapeS lv D h i x) lv (argsS lv D h i x))).snd))))

/-- The shape and the children of a node are those of the node. -/
theorem supS_args (a : ((ℂ).S q).El (D.A.fam h i)) (c : WChildren ℂ D (wFam lv D) h i a) :
    (argCtx TI TA TB tSrc 𝕎).R ((𝕂).refl q)
      ⟨shPt h D i (shapeS lv D h i (wSup h D i a lv c)), argsS lv D h i (wSup h D i a lv c)⟩
      ⟨shPt h D i a, mkChildren h D i a lv c⟩ :=
  WR.args (treeS lv D h i (wSup h D i a lv c)).2
    ((supHom TI TA TB tSrc).map q ⟨shPt h D i a, mkChildren h D i a lv c⟩).2.2
    (wTo_inv lv.2.2.2 ((supHom TI TA TB tSrc).map q ⟨shPt h D i a, mkChildren h D i a lv c⟩).2)

end Sup

/-! ## Every tree is well-founded -/

/-- **The shape and the subtrees of the trees of the presheaf model.** -/
noncomputable def wInvDataS (K₀ : BasePreorder.{u}) :
    WInvData (presheafCore (BasePreorder.lift K₀)) (presheafWFormer K₀) where
  shape := fun {_ _ _ _ _} lv D {_} h i x => shapeS lv D h i x
  children := fun {_ _ _ _ _} lv D {_} h i x => childS lv D h i x

/-- **Every tree is well-founded**: by induction on a tree of the model, every element whose tree is related to it
is well-founded. -/
theorem wAccS {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) :
    ∀ (s : (𝕂).P) (δ : (ΓI).V s) (w : (𝕎).V s δ) (x : ((ℂ).S s).El ((wFam lv δ.1.D).fam δ.1.h δ.2)),
      (𝕎).R ((ΓI).R_refl s δ) (treeS lv δ.1.D δ.1.h δ.2 x) w →
      WAcc ℂ (wInvDataS K₀) lv δ.1.D δ.1.h δ.2 x := by
  refine Ty.W.induction
    (P := fun (s : (𝕂).P) (δ : (ΓI).V s) (w : (𝕎).V s δ) => ∀ (x : ((ℂ).S s).El ((wFam lv δ.1.D).fam δ.1.h δ.2)),
      (𝕎).R ((ΓI).R_refl s δ) (treeS lv δ.1.D δ.1.h δ.2 x) w → WAcc ℂ (wInvDataS K₀) lv δ.1.D δ.1.h δ.2 x) ?_
  intro s g IH x Rx
  refine WAcc.intro _ _ _ (fun {s'} h' b => ?_)
  have E : (argCtx TI TA TB tSrc 𝕎).R ((𝕂).refl s) g
      ⟨shPt g.1.1.1.h g.1.1.1.D g.1.1.2 (shapeS lv g.1.1.1.D g.1.1.1.h g.1.1.2 x),
        argsS lv g.1.1.1.D g.1.1.1.h g.1.1.2 x⟩ :=
    WR.args ((supHom TI TA TB tSrc).map s g).2.2 (treeS lv g.1.1.1.D g.1.1.1.h g.1.1.2 x).2
      (WR.symm _ _ Rx)
  have m := E.snd s' h'
    (canPt g.1.1.1.h g.1.1.1.D g.1.1.2 (shapeS lv g.1.1.1.D g.1.1.1.h g.1.1.2 x) h')
    (canEdge g.1.1.1.h g.1.1.1.D g.1.1.2 (shapeS lv g.1.1.1.D g.1.1.1.h g.1.1.2 x) h') b
  exact IH s' _ (canPt g.1.1.1.h g.1.1.1.D g.1.1.2 (shapeS lv g.1.1.1.D g.1.1.1.h g.1.1.2 x) h')
    ((ΓA).R_trans E.fst (canEdge g.1.1.1.h g.1.1.1.D g.1.1.2 (shapeS lv g.1.1.1.D g.1.1.1.h g.1.1.2 x) h')) b _
    (WR.trans _ _ _ (wTo_inv lv.2.2.2 _) (WR.symm _ _ m))

end PresheafModel

open PresheafModel

/-- **The inversion of the trees of the presheaf model**, over the former `presheafWFormer`. -/
noncomputable def presheafWInvF (K₀ : BasePreorder.{u}) :
    WInv (presheafCore (BasePreorder.lift K₀)) (presheafWFormer K₀) where
  toWInvData := wInvDataS K₀
  spec := fun {_ _ _ _ _} lv D {_} h i x => specS lv D h i x
  shape_sup := fun {_ _ _ _ _} lv D {_} h i a c =>
    Related.eqv (ElAlong.related (C := presheafCore (BasePreorder.lift K₀))
      (elA_along (supS_args lv D h i a c).fst.fst (supS_args lv D h i a c).fst.snd))
  children_sup := fun {_ _ _ _ _} lv D {q} h i a c {_} h' _ b' rb =>
    Related.trans (chS_rel lv (k := (BasePreorder.lift K₀).refl q) (supS_args lv D h i a c) h' rb)
      (chS_mk h D i a lv c h' b')
  res := fun {_ _ _ _ _} lv D {_ _} _ h' _ _ _ _ ri rx =>
    ⟨(nodeS_along lv h' (SigSpan.refl _ _ D) ri rx).1,
      fun {_} h'' b b' rb => (nodeS_along lv h' (SigSpan.refl _ _ D) ri rx).2 h'' b b' rb⟩
  along := fun {_ _} _ {_ _ _ _} lv {_ _} H {s} h' _ _ _ _ ri rx =>
    ⟨ElAlong.related (nodeS_along lv ((BasePreorder.lift K₀).refl s) ((SigSpan.ofAlong H).mono h')
        (ElAlong.of_related ri) (ElAlong.of_related rx)).1,
      fun {_} h'' b b₁ rb => (nodeS_along lv ((BasePreorder.lift K₀).refl s) ((SigSpan.ofAlong H).mono h')
        (ElAlong.of_related ri) (ElAlong.of_related rx)).2 h'' b b₁ rb⟩
  wf := fun {_ _ _ _ _} lv D {q} h i x =>
    wAccS lv q (sigPt h D i) (treeS lv D h i x) x
      ((WT K₀ _ _ _).R_refl q (sigPt h D i) (treeS lv D h i x))

/-- **The inversion of the trees of `presheafFull`.** -/
noncomputable def presheafWInv (K₀ : BasePreorder.{u}) :
    WInv (presheafFull K₀).C (presheafFull K₀).w.toWFormer :=
  presheafWInvF K₀

/-- **The inversions of the formers of `presheafFull`.** -/
noncomputable def presheafInv (K₀ : BasePreorder.{u}) : FullInv (presheafFull K₀).toFormers where
  nat := presheafNatInv K₀
  sum := presheafSumInv K₀
  quot := presheafQuotInv K₀
  w := presheafWInv K₀
  acc := fun {_ _ _} R {_} h x e => accOfEl R h x e

end SheafModel
