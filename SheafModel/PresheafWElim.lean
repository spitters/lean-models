/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafWAlg
import Sheaf.WSubstitutionElim

/-!
# The recursor of indexed W-types in the presheaf model

The recursor of a signature with a motive and an algebra is the recursor `Sheaf.Tm.elim` of the indexed W-type of the
model over the context `algCtx` of the signatures with a motive and an algebra.

* `AlgW`: the W-type of the model over `algCtx`, for the data of the signature substituted along `algPi`; it is
  isomorphic to the substituted W-type over the signatures (`algIso`, an instance of `Sheaf.Ty.W.subIso`), so its
  elements are the elements of the code of the W-type (`tTo`, `tInv`).
* `algX`: the motive, a term of the universe over the trees; `chOf`, `hyOf`: the children and the induction hypotheses
  of a node of the model as the subtrees and the induction hypotheses of `SheafModel.FullModel`; `algTm`: the algebra,
  a term over the context of the recursor.
* `wElimY`: the recursor; `wElimY_along`: its naturality along the edges of `algCtx`, which gives both the naturality
  along restriction and the naturality in the signature, the motive and the algebra; `wElimY_sup`: the computation
  rule, from `Sheaf.Tm.elim_sup`.
* `presheafW K₀ : FullW (presheafCore (BasePreorder.lift K₀))`.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code)

namespace PresheafModel

/-! ## The W-type over the signatures with a motive and an algebra -/

section Data

variable (K₀ : BasePreorder.{u}) {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (ℓ' : Nat)

/-- The indices over the signatures with a motive and an algebra. -/
noncomputable abbrev AlgI : Ty (algCtx K₀ lv ℓ') :=
  (ElCode (sigI (BasePreorder.lift K₀) ℓI ℓA ℓB)).sub (algPi K₀ lv ℓ')

/-- The shapes. -/
noncomputable abbrev AlgA : Ty (ext (algCtx K₀ lv ℓ') (AlgI K₀ lv ℓ')) :=
  (ElCode (sigA (BasePreorder.lift K₀) ℓI ℓA ℓB)).sub
    (lift (algPi K₀ lv ℓ') (ElCode (sigI (BasePreorder.lift K₀) ℓI ℓA ℓB)))

/-- The positions. -/
noncomputable abbrev AlgB : Ty (ext (ext (algCtx K₀ lv ℓ') (AlgI K₀ lv ℓ')) (AlgA K₀ lv ℓ')) :=
  (ElCode (sigB (BasePreorder.lift K₀) ℓI ℓA ℓB)).sub
    (lift (lift (algPi K₀ lv ℓ') (ElCode (sigI (BasePreorder.lift K₀) ℓI ℓA ℓB)))
      (ElCode (sigA (BasePreorder.lift K₀) ℓI ℓA ℓB)))

/-- The index of the subtree at a position. -/
noncomputable abbrev algSrc :
    Tm (ext (ext (ext (algCtx K₀ lv ℓ') (AlgI K₀ lv ℓ')) (AlgA K₀ lv ℓ')) (AlgB K₀ lv ℓ'))
      ((AlgI K₀ lv ℓ').sub ((wk (AlgI K₀ lv ℓ')).comp ((wk (AlgA K₀ lv ℓ')).comp (wk (AlgB K₀ lv ℓ'))))) :=
  (sigSrc (BasePreorder.lift K₀) ℓI ℓA ℓB).sub
    (lift (lift (lift (algPi K₀ lv ℓ') (ElCode (sigI (BasePreorder.lift K₀) ℓI ℓA ℓB)))
      (ElCode (sigA (BasePreorder.lift K₀) ℓI ℓA ℓB))) (ElCode (sigB (BasePreorder.lift K₀) ℓI ℓA ℓB)))

/-- The indexed W-type of the model over the signatures with a motive and an algebra. -/
noncomputable abbrev AlgW : Ty (ext (algCtx K₀ lv ℓ') (AlgI K₀ lv ℓ')) :=
  Ty.W (AlgI K₀ lv ℓ') (AlgA K₀ lv ℓ') (AlgB K₀ lv ℓ') (algSrc K₀ lv ℓ')

/-- The substituted W-type over the signatures is the W-type of the substituted data. -/
noncomputable abbrev algIso :
    Ty.Iso ((WT K₀ ℓI ℓA ℓB).sub (lift (algPi K₀ lv ℓ') (ElCode (sigI (BasePreorder.lift K₀) ℓI ℓA ℓB))))
      (AlgW K₀ lv ℓ') :=
  Ty.W.subIso (ElCode (sigI (BasePreorder.lift K₀) ℓI ℓA ℓB)) (ElCode (sigA (BasePreorder.lift K₀) ℓI ℓA ℓB))
    (ElCode (sigB (BasePreorder.lift K₀) ℓI ℓA ℓB)) (sigSrc (BasePreorder.lift K₀) ℓI ℓA ℓB) (algPi K₀ lv ℓ')

end Data

variable {K₀ : BasePreorder.{u}} {ℓI ℓA ℓB ℓW : Nat} {lv : WLevel ℓI ℓA ℓB ℓW} {ℓ' : Nat}

local notation "𝕂" => BasePreorder.lift K₀
local notation "ℂ" => presheafCore (BasePreorder.lift K₀)
local notation "𝔽" => presheafWFormer K₀
local notation "ΓI" => SigICtx (BasePreorder.lift K₀) ℓI ℓA ℓB
local notation "ΓA" => SigACtx (BasePreorder.lift K₀) ℓI ℓA ℓB
local notation "TI" => ElCode (sigI (BasePreorder.lift K₀) ℓI ℓA ℓB)
local notation "TA" => ElCode (sigA (BasePreorder.lift K₀) ℓI ℓA ℓB)
local notation "TB" => ElCode (sigB (BasePreorder.lift K₀) ℓI ℓA ℓB)
local notation "tSrc" => sigSrc (BasePreorder.lift K₀) ℓI ℓA ℓB
local notation "𝕎" => WT K₀ ℓI ℓA ℓB
local notation "𝔾" => algCtx K₀ lv ℓ'
local notation "ϖ" => algPi K₀ lv ℓ'
local notation "𝕀" => AlgI K₀ lv ℓ'
local notation "𝔸" => AlgA K₀ lv ℓ'
local notation "𝔹" => AlgB K₀ lv ℓ'
local notation "𝕤" => algSrc K₀ lv ℓ'
local notation "𝕋" => AlgW K₀ lv ℓ'
local notation "𝔾I" => ext (algCtx K₀ lv ℓ') (AlgI K₀ lv ℓ')
local notation "𝔾A" => ext (ext (algCtx K₀ lv ℓ') (AlgI K₀ lv ℓ')) (AlgA K₀ lv ℓ')
local notation "𝔾W" => ext (ext (algCtx K₀ lv ℓ') (AlgI K₀ lv ℓ')) (AlgW K₀ lv ℓ')

/-! ## The trees -/

/-- The tree over the signatures with a motive and an algebra of an element of the code of the W-type. -/
noncomputable def tTo {s : (𝕂).P} {Z : (𝔾I).V s} (x : El₁ (up (wCode lv.2.2.2 ((lift ϖ TI).map s Z)))) :
    (𝕋).V s Z :=
  (algIso K₀ lv ℓ').to s Z (wTo lv.2.2.2 x)

/-- The element of the code of the W-type of a tree. -/
noncomputable def tInv {s : (𝕂).P} {Z : (𝔾I).V s} (w : (𝕋).V s Z) :
    El₁ (up (wCode lv.2.2.2 ((lift ϖ TI).map s Z))) :=
  wInv lv.2.2.2 ((algIso K₀ lv ℓ').inv s Z w)

theorem tTo_R {s t : (𝕂).P} {k : (𝕂).le t s} {Z : (𝔾I).V s} {Z' : (𝔾I).V t} (e : (𝔾I).R k Z Z')
    {x : El₁ (up (wCode lv.2.2.2 ((lift ϖ TI).map s Z)))} {y : El₁ (up (wCode lv.2.2.2 ((lift ϖ TI).map t Z')))}
    (H : ElAlong ℂ k (A := wCode lv.2.2.2 ((lift ϖ TI).map s Z)) (A₁ := wCode lv.2.2.2 ((lift ϖ TI).map t Z'))
      x y) : (𝕋).R e (tTo x) (tTo y) :=
  (algIso K₀ lv ℓ').to_R e (wTo_R lv.2.2.2 ((lift ϖ TI).rel e) H)

theorem tInv_R {s t : (𝕂).P} {k : (𝕂).le t s} {Z : (𝔾I).V s} {Z' : (𝔾I).V t} (e : (𝔾I).R k Z Z')
    {w : (𝕋).V s Z} {w' : (𝕋).V t Z'} (H : (𝕋).R e w w') :
    ElAlong ℂ k (A := wCode lv.2.2.2 ((lift ϖ TI).map s Z)) (A₁ := wCode lv.2.2.2 ((lift ϖ TI).map t Z'))
      (tInv w) (tInv w') :=
  wInv_R lv.2.2.2 ((lift ϖ TI).rel e) ((algIso K₀ lv ℓ').inv_R e H)

theorem tTo_inv {s : (𝕂).P} {Z : (𝔾I).V s} (w : (𝕋).V s Z) : (𝕋).R ((𝔾I).R_refl s Z) (tTo (tInv w)) w :=
  (𝕋).R_trans
    ((algIso K₀ lv ℓ').to_R ((𝔾I).R_refl s Z) (wTo_inv lv.2.2.2 ((algIso K₀ lv ℓ').inv s Z w)))
    ((algIso K₀ lv ℓ').to_inv s Z w)

theorem tInv_to {s : (𝕂).P} {Z : (𝔾I).V s} (x : El₁ (up (wCode lv.2.2.2 ((lift ϖ TI).map s Z)))) :
    Related ((ℂ).S s) (A := wCode lv.2.2.2 ((lift ϖ TI).map s Z)) (B := wCode lv.2.2.2 ((lift ϖ TI).map s Z))
      (tInv (tTo x)) x := by
  have H := wInv_R lv.2.2.2 ((ΓI).R_refl s ((lift ϖ TI).map s Z))
    ((algIso K₀ lv ℓ').inv_to s Z (wTo lv.2.2.2 x))
  exact Related.trans (ElAlong.related H) (wInv_to lv.2.2.2 x)

/-! ## The motive -/

/-- **The motive**, as a term of the universe over the trees. -/
noncomputable def algX : Tm (𝔾W) (Ty.U (𝔾W)) where
  V := fun _ Y => up (Y.1.1.M.M Y.1.1.h Y.1.2 (tInv Y.2))
  R := fun {_ _ k _ _} e => (codeAlong_iff k _ _).mp
    (MotiveSpan.along k e.fst.fst.2.1 (sigEdge_el ((lift ϖ TI).rel e.fst)) (tInv_R e.fst e.snd))

local notation "𝕩" => algX (K₀ := K₀) (lv := lv) (ℓ' := ℓ')
local notation "𝕏" => ElCode (algX (K₀ := K₀) (lv := lv) (ℓ' := ℓ'))

theorem X_along {s t : (𝕂).P} {k : (𝕂).le t s} {Z : (𝔾W).V s} {Z' : (𝔾W).V t} (e : (𝔾W).R k Z Z')
    {x : (𝕏).V s Z} {y : (𝕏).V t Z'} (H : (𝕏).R e x y) :
    ElAlong ℂ k (A := Z.1.1.M.M Z.1.1.h Z.1.2 (tInv Z.2)) (A₁ := Z'.1.1.M.M Z'.1.1.h Z'.1.2 (tInv Z'.2)) x y :=
  (elAlong_iff k (A := Z.1.1.M.M Z.1.1.h Z.1.2 (tInv Z.2)) (A₁ := Z'.1.1.M.M Z'.1.1.h Z'.1.2 (tInv Z'.2))
    x y).mpr ⟨(𝕩).R e, H⟩

theorem X_R {s t : (𝕂).P} {k : (𝕂).le t s} {Z : (𝔾W).V s} {Z' : (𝔾W).V t} (e : (𝔾W).R k Z Z')
    {x : (𝕏).V s Z} {y : (𝕏).V t Z'}
    (H : ElAlong ℂ k (A := Z.1.1.M.M Z.1.1.h Z.1.2 (tInv Z.2)) (A₁ := Z'.1.1.M.M Z'.1.1.h Z'.1.2 (tInv Z'.2))
      x y) : (𝕏).R e x y :=
  ((elAlong_iff k (A := Z.1.1.M.M Z.1.1.h Z.1.2 (tInv Z.2)) (A₁ := Z'.1.1.M.M Z'.1.1.h Z'.1.2 (tInv Z'.2))
    x y).mp H).2

theorem elB_R {s t : (𝕂).P} {k : (𝕂).le t s} {X : (ΓA).V s} {Y : (ΓA).V t} (e : (ΓA).R k X Y) {b : (TB).V s X}
    {b' : (TB).V t Y}
    (H : ElAlong ℂ k (A := X.1.1.D.B X.1.1.h X.1.2 X.2) (A₁ := Y.1.1.D.B Y.1.1.h Y.1.2 Y.2) b b') :
    (TB).R e b b' :=
  ((elAlong_iff k (A := X.1.1.D.B X.1.1.h X.1.2 X.2) (A₁ := Y.1.1.D.B Y.1.1.h Y.1.2 Y.2) b b').mp H).2

theorem algB_R {s t : (𝕂).P} {k : (𝕂).le t s} {X : (𝔾A).V s} {Y : (𝔾A).V t} (e : (𝔾A).R k X Y) {b : (𝔹).V s X}
    {b' : (𝔹).V t Y}
    (H : ElAlong ℂ k (A := X.1.1.D.B X.1.1.h X.1.2 X.2) (A₁ := Y.1.1.D.B Y.1.1.h Y.1.2 Y.2) b b') :
    (𝔹).R e b b' :=
  elB_R ((lift (lift ϖ TI) TA).rel e) H

/-! ## The subtrees and the induction hypotheses of a node of the model -/

section Node

variable {s : (BasePreorder.lift K₀).P} (Y : AlgPt K₀ lv ℓ' s)
  (i : ((presheafCore (BasePreorder.lift K₀)).S s).El ((presheafCore (BasePreorder.lift K₀)).resU Y.h Y.D.I))
  (a : ((presheafCore (BasePreorder.lift K₀)).S s).El (Y.D.A.fam Y.h i))

/-- A shape at an index. -/
abbrev aPt : (𝔾A).V s := ⟨⟨Y, i⟩, a⟩

/-- The restriction of a shape at an index, with the same signature, motive and algebra. -/
noncomputable abbrev cPt {s' : (𝕂).P} (k : (𝕂).le s' s) : (𝔾A).V s' :=
  ⟨⟨⟨Y.p, (𝕂).trans k Y.h, Y.D, Y.M, Y.g⟩, resR ℂ Y.h k i⟩, Y.D.resA Y.h k i a⟩

theorem cEdge {s' : (𝕂).P} (k : (𝕂).le s' s) : (𝔾A).R k (aPt Y i a) (cPt Y i a k) :=
  ⟨⟨(𝔾).res_R k Y, (canEdge Y.h Y.D i a k).fst.snd⟩, (canEdge Y.h Y.D i a k).snd⟩

/-- The restrictions of a shape to two stages are related. -/
theorem cDiv {s' t : (𝕂).P} (h' : (𝕂).le s' s) (h'' : (𝕂).le t s') :
    (𝔾A).R h'' (cPt Y i a h') (cPt Y i a ((𝕂).trans h'' h')) :=
  Ctx.R_div _ (cEdge Y i a h') (cEdge Y i a ((𝕂).trans h'' h'))

/-- **The subtrees of a node of the model.** -/
noncomputable def chOf (f : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V s (aPt Y i a)) : WChildren ℂ Y.D ((𝔽).w lv Y.D) Y.h i a where
  f := fun {s'} k b => tInv (f.1 s' k (cPt Y i a k) (cEdge Y i a k) b)
  coh := fun {s' t} h' h'' b b₂ rb =>
    tInv_R
      ((childIdx 𝕀 𝔸 𝔹 𝕤).rel (h := h'') (x := ⟨cPt Y i a h', b⟩) (y := ⟨cPt Y i a ((𝕂).trans h'' h'), b₂⟩)
        ⟨cDiv Y i a h' h'', algB_R (cDiv Y i a h' h'') rb⟩)
      (f.2 s' t h' h'' (cPt Y i a h') (cPt Y i a ((𝕂).trans h'' h')) (cEdge Y i a h')
        (cDiv Y i a h' h'') b b₂ (algB_R (cDiv Y i a h' h'') rb))

/-- The restriction of the arguments of a node. -/
noncomputable abbrev gPt (f : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V s (aPt Y i a)) {s' : (𝕂).P} (k : (𝕂).le s' s) :
    (argCtx 𝕀 𝔸 𝔹 𝕤 𝕋).V s' :=
  ⟨cPt Y i a k, (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).res (cEdge Y i a k) f⟩

theorem gEdge (f : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V s (aPt Y i a)) {s' : (𝕂).P} (k : (𝕂).le s' s) :
    (argCtx 𝕀 𝔸 𝔹 𝕤 𝕋).R k ⟨aPt Y i a, f⟩ (gPt Y i a f k) :=
  ⟨cEdge Y i a k, (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).res_R (cEdge Y i a k) f⟩

theorem gDiv (f : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V s (aPt Y i a)) {s' t : (𝕂).P} (h' : (𝕂).le s' s)
    (h'' : (𝕂).le t s') : (argCtx 𝕀 𝔸 𝔹 𝕤 𝕋).R h'' (gPt Y i a f h') (gPt Y i a f ((𝕂).trans h'' h')) :=
  Ctx.R_div _ (gEdge Y i a f h') (gEdge Y i a f ((𝕂).trans h'' h'))

/-- The induction hypothesis at a position. -/
noncomputable def hyVal (f : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V s (aPt Y i a)) (φ : (ihTy 𝕀 𝔸 𝔹 𝕤 𝕏).V s ⟨aPt Y i a, f⟩)
    {s' : (𝕂).P} (k : (𝕂).le s' s)
    (b : ((ℂ).S s').El (Y.D.B ((𝕂).trans k Y.h) (resR ℂ Y.h k i) (Y.D.resA Y.h k i a))) :
    ((ℂ).S s').El (Y.M.M ((𝕂).trans k Y.h)
      (Y.D.src ((𝕂).trans k Y.h) (resR ℂ Y.h k i) (Y.D.resA Y.h k i a) b) ((chOf Y i a f).f k b)) :=
  φ.1 s' k (gPt Y i a f k) (gEdge Y i a f k) b

/-- **The induction hypotheses of a node of the model.** -/
noncomputable def hyOf (f : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V s (aPt Y i a)) (φ : (ihTy 𝕀 𝔸 𝔹 𝕤 𝕏).V s ⟨aPt Y i a, f⟩) :
    WHyps ℂ 𝔽 lv Y.D Y.M Y.h i a (chOf Y i a f) where
  f := fun {_} k b => hyVal Y i a f φ k b
  coh := fun {s' t} h' h'' b b₂ rb =>
    X_along
      ((evalHom 𝕀 𝔸 𝔹 𝕤).rel (h := h'') (x := ⟨gPt Y i a f h', b⟩) (y := ⟨gPt Y i a f ((𝕂).trans h'' h'), b₂⟩)
        ⟨gDiv Y i a f h' h'', algB_R (gDiv Y i a f h' h'').fst rb⟩)
      (φ.2 s' t h' h'' (gPt Y i a f h') (gPt Y i a f ((𝕂).trans h'' h')) (gEdge Y i a f h')
        (gDiv Y i a f h' h'') b b₂ (algB_R (gDiv Y i a f h' h'').fst rb))

end Node

/-! ## Related nodes have related subtrees and induction hypotheses -/

theorem algI_el {s t : (𝕂).P} {k : (𝕂).le t s} {Z : (𝔾I).V s} {Z' : (𝔾I).V t} (e : (𝔾I).R k Z Z') :
    ElAlong ℂ k (A := (ℂ).resU Z.1.h Z.1.D.I) (A₁ := (ℂ).resU Z'.1.h Z'.1.D.I) Z.2 Z'.2 :=
  sigEdge_el ((lift ϖ TI).rel e)

theorem algA_el {s t : (𝕂).P} {k : (𝕂).le t s} {Z : (𝔾A).V s} {Z' : (𝔾A).V t} (e : (𝔾A).R k Z Z') :
    ElAlong ℂ k (A := Z.1.1.D.A.fam Z.1.1.h Z.1.2) (A₁ := Z'.1.1.D.A.fam Z'.1.1.h Z'.1.2) Z.2 Z'.2 :=
  elA_along ((lift ϖ TI).rel e.fst) e.snd

section Edge

variable {s t : (BasePreorder.lift K₀).P} {k : (BasePreorder.lift K₀).le t s} {Y : AlgPt K₀ lv ℓ' s}
  {Y' : AlgPt K₀ lv ℓ' t}
  {i : ((presheafCore (BasePreorder.lift K₀)).S s).El ((presheafCore (BasePreorder.lift K₀)).resU Y.h Y.D.I)}
  {a : ((presheafCore (BasePreorder.lift K₀)).S s).El (Y.D.A.fam Y.h i)}
  {i' : ((presheafCore (BasePreorder.lift K₀)).S t).El ((presheafCore (BasePreorder.lift K₀)).resU Y'.h Y'.D.I)}
  {a' : ((presheafCore (BasePreorder.lift K₀)).S t).El (Y'.D.A.fam Y'.h i')}

/-- The subtrees of nodes related along an arrow are related. -/
theorem chOf_rel {f : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V s (aPt Y i a)} {f' : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V t (aPt Y' i' a')}
    (E : (argCtx 𝕀 𝔸 𝔹 𝕤 𝕋).R k ⟨aPt Y i a, f⟩ ⟨aPt Y' i' a', f'⟩) {r : (𝕂).P} (k' : (𝕂).le r t)
    {b : ((ℂ).S r).El (Y.D.B ((𝕂).trans ((𝕂).trans k' k) Y.h) (resR ℂ Y.h ((𝕂).trans k' k) i)
      (Y.D.resA Y.h ((𝕂).trans k' k) i a))}
    {b' : ((ℂ).S r).El (Y'.D.B ((𝕂).trans k' Y'.h) (resR ℂ Y'.h k' i') (Y'.D.resA Y'.h k' i' a'))}
    (rb : Related ((ℂ).S r) b b') :
    Related ((ℂ).S r) ((chOf Y i a f).f ((𝕂).trans k' k) b) ((chOf Y' i' a' f').f k' b') := by
  have eA : (𝔾A).R ((𝕂).refl r) (cPt Y i a ((𝕂).trans k' k)) (cPt Y' i' a' k') :=
    Ctx.R_div _ (h' := (𝕂).refl r) (cEdge Y i a ((𝕂).trans k' k)) ((𝔾A).R_trans E.fst (cEdge Y' i' a' k'))
  have rB : (𝔹).R eA b b' := algB_R eA (ElAlong.of_related rb)
  have n := f.2 r r ((𝕂).trans k' k) ((𝕂).refl r) (cPt Y i a ((𝕂).trans k' k)) (cPt Y' i' a' k')
    (cEdge Y i a ((𝕂).trans k' k)) eA b b' rB
  have m := E.snd r k' (cPt Y' i' a' k') (cEdge Y' i' a' k') b'
  have e₁ : (𝔾I).R ((𝕂).refl r) ((childIdx 𝕀 𝔸 𝔹 𝕤).map r ⟨cPt Y i a ((𝕂).trans k' k), b⟩)
      ((childIdx 𝕀 𝔸 𝔹 𝕤).map r ⟨cPt Y' i' a' k', b'⟩) :=
    (childIdx 𝕀 𝔸 𝔹 𝕤).rel (h := (𝕂).refl r) (x := ⟨cPt Y i a ((𝕂).trans k' k), b⟩) (y := ⟨cPt Y' i' a' k', b'⟩)
      ⟨eA, rB⟩
  have e₂ := (𝔾I).R_refl r ((childIdx 𝕀 𝔸 𝔹 𝕤).map r ⟨cPt Y' i' a' k', b'⟩)
  exact ElAlong.related (tInv_R (k := (𝕂).refl r) e₁ ((𝕋).R_trans (r₁ := e₁) (r₂ := e₂) n m))

/-- The induction hypotheses of nodes related along an arrow are related. -/
theorem hyOf_rel {f : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V s (aPt Y i a)} {f' : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V t (aPt Y' i' a')}
    {φ : (ihTy 𝕀 𝔸 𝔹 𝕤 𝕏).V s ⟨aPt Y i a, f⟩} {φ' : (ihTy 𝕀 𝔸 𝔹 𝕤 𝕏).V t ⟨aPt Y' i' a', f'⟩}
    (E : (elimCtx 𝕀 𝔸 𝔹 𝕤 𝕏).R k ⟨⟨aPt Y i a, f⟩, φ⟩ ⟨⟨aPt Y' i' a', f'⟩, φ'⟩) {r : (𝕂).P} (k' : (𝕂).le r t)
    {b : ((ℂ).S r).El (Y.D.B ((𝕂).trans ((𝕂).trans k' k) Y.h) (resR ℂ Y.h ((𝕂).trans k' k) i)
      (Y.D.resA Y.h ((𝕂).trans k' k) i a))}
    {b' : ((ℂ).S r).El (Y'.D.B ((𝕂).trans k' Y'.h) (resR ℂ Y'.h k' i') (Y'.D.resA Y'.h k' i' a'))}
    (rb : Related ((ℂ).S r) b b') :
    Related ((ℂ).S r) ((hyOf Y i a f φ).f ((𝕂).trans k' k) b) ((hyOf Y' i' a' f' φ').f k' b') := by
  have eG : (argCtx 𝕀 𝔸 𝔹 𝕤 𝕋).R ((𝕂).refl r) (gPt Y i a f ((𝕂).trans k' k)) (gPt Y' i' a' f' k') :=
    Ctx.R_div _ (h' := (𝕂).refl r) (gEdge Y i a f ((𝕂).trans k' k))
      ((argCtx 𝕀 𝔸 𝔹 𝕤 𝕋).R_trans E.fst (gEdge Y' i' a' f' k'))
  have rB : (𝔹).R eG.fst b b' := algB_R eG.fst (ElAlong.of_related rb)
  have n := φ.2 r r ((𝕂).trans k' k) ((𝕂).refl r) (gPt Y i a f ((𝕂).trans k' k)) (gPt Y' i' a' f' k')
    (gEdge Y i a f ((𝕂).trans k' k)) eG b b' rB
  have m := E.snd r k' (gPt Y' i' a' f' k') (gEdge Y' i' a' f' k') b'
  have e₁ : (𝔾W).R ((𝕂).refl r) ((evalHom 𝕀 𝔸 𝔹 𝕤).map r ⟨gPt Y i a f ((𝕂).trans k' k), b⟩)
      ((evalHom 𝕀 𝔸 𝔹 𝕤).map r ⟨gPt Y' i' a' f' k', b'⟩) :=
    (evalHom 𝕀 𝔸 𝔹 𝕤).rel (h := (𝕂).refl r) (x := ⟨gPt Y i a f ((𝕂).trans k' k), b⟩)
      (y := ⟨gPt Y' i' a' f' k', b'⟩) ⟨eG, rB⟩
  have e₂ := (𝔾W).R_refl r ((evalHom 𝕀 𝔸 𝔹 𝕤).map r ⟨gPt Y' i' a' f' k', b'⟩)
  exact ElAlong.related (X_along (k := (𝕂).refl r) e₁ ((𝕏).R_trans (r₁ := e₁) (r₂ := e₂) n m))

/-- **The algebra respects the edges** of the context of the recursor: the values at related nodes with related
induction hypotheses are related along the arrow. -/
theorem node_R {f : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V s (aPt Y i a)} {f' : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V t (aPt Y' i' a')}
    {φ : (ihTy 𝕀 𝔸 𝔹 𝕤 𝕏).V s ⟨aPt Y i a, f⟩} {φ' : (ihTy 𝕀 𝔸 𝔹 𝕤 𝕏).V t ⟨aPt Y' i' a', f'⟩}
    (E : (elimCtx 𝕀 𝔸 𝔹 𝕤 𝕏).R k ⟨⟨aPt Y i a, f⟩, φ⟩ ⟨⟨aPt Y' i' a', f'⟩, φ'⟩) :
    ElAlong ℂ k (Y.g.f Y.h i a (chOf Y i a f) (hyOf Y i a f φ))
      (Y'.g.f Y'.h i' a' (chOf Y' i' a' f') (hyOf Y' i' a' f' φ')) := by
  have E₁ : (elimCtx 𝕀 𝔸 𝔹 𝕤 𝕏).R k ⟨⟨aPt Y i a, f⟩, φ⟩
      ⟨gPt Y i a f k, (ihTy 𝕀 𝔸 𝔹 𝕤 𝕏).res (gEdge Y i a f k) φ⟩ :=
    ⟨gEdge Y i a f k, (ihTy 𝕀 𝔸 𝔹 𝕤 𝕏).res_R (gEdge Y i a f k) φ⟩
  have E₂ : (elimCtx 𝕀 𝔸 𝔹 𝕤 𝕏).R ((𝕂).refl t)
      ⟨gPt Y i a f k, (ihTy 𝕀 𝔸 𝔹 𝕤 𝕏).res (gEdge Y i a f k) φ⟩ ⟨⟨aPt Y' i' a', f'⟩, φ'⟩ :=
    Ctx.R_div _ (h' := (𝕂).refl t) E₁ E
  have s1 := Y.g.coh Y.h k i a (chOf Y i a f) (hyOf Y i a f φ) (resR ℂ Y.h k i) (Y.D.resA Y.h k i a)
    (chOf ((𝔾).res k Y) (resR ℂ Y.h k i) (Y.D.resA Y.h k i a) ((childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).res (cEdge Y i a k) f))
    (hyOf ((𝔾).res k Y) (resR ℂ Y.h k i) (Y.D.resA Y.h k i a) ((childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).res (cEdge Y i a k) f)
      ((ihTy 𝕀 𝔸 𝔹 𝕤 𝕏).res (gEdge Y i a f k) φ))
    (Related.cast _ _) (Related.cast _ _)
    (fun h'' _ _ rb => ⟨chOf_rel (Y' := (𝔾).res k Y) E₁.fst h'' rb, hyOf_rel (Y' := (𝔾).res k Y) E₁ h'' rb⟩)
  have s2 := E₂.fst.fst.fst.fst.2.2 t ((𝕂).refl t) (resR ℂ Y.h k i) (Y.D.resA Y.h k i a)
    (chOf ((𝔾).res k Y) (resR ℂ Y.h k i) (Y.D.resA Y.h k i a) ((childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).res (cEdge Y i a k) f))
    (hyOf ((𝔾).res k Y) (resR ℂ Y.h k i) (Y.D.resA Y.h k i a) ((childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).res (cEdge Y i a k) f)
      ((ihTy 𝕀 𝔸 𝔹 𝕤 𝕏).res (gEdge Y i a f k) φ))
    i' a' (chOf Y' i' a' f') (hyOf Y' i' a' f' φ')
    (ElAlong.related (C := ℂ) (algI_el E₂.fst.fst.fst)) (ElAlong.related (C := ℂ) (algA_el E₂.fst.fst))
    (fun k' _ _ rb => ⟨chOf_rel (k := (𝕂).refl t) (Y := (𝔾).res k Y) E₂.fst k' rb,
      hyOf_rel (k := (𝕂).refl t) (Y := (𝔾).res k Y) E₂ k' rb⟩)
  exact Related.trans s1 s2

end Edge

/-- Casts along equalities of codes keep the relation along an arrow. -/
theorem elAlong_cast {s t : (𝕂).P} {k : (𝕂).le t s} {ℓ : Nat} {A A' : ((ℂ).S s).U ℓ} {B B' : ((ℂ).S t).U ℓ}
    (e : ((ℂ).S s).CodeEq A A') (e' : ((ℂ).S t).CodeEq B B') {x : ((ℂ).S s).El A} {y : ((ℂ).S t).El B}
    (H : ElAlong ℂ k x y) : ElAlong ℂ k (((ℂ).S s).cast e x) (((ℂ).S t).cast e' y) :=
  Related.trans ((ℂ).resEl_related k (Related.symm (Related.cast e x))) (Related.trans H (Related.cast e' y))

/-! ## The node of the subtrees of a node of the model -/

section Sup

variable {s : (BasePreorder.lift K₀).P} (Y : AlgPt K₀ lv ℓ' s)
  (i : ((presheafCore (BasePreorder.lift K₀)).S s).El ((presheafCore (BasePreorder.lift K₀)).resU Y.h Y.D.I))
  (a : ((presheafCore (BasePreorder.lift K₀)).S s).El (Y.D.A.fam Y.h i))

/-- **The node of the subtrees of a node of the model is that node**, as elements of the code of the W-type. -/
theorem sup_tInv (f : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V s (aPt Y i a)) :
    Related ((ℂ).S s) (A := (wFam lv Y.D).fam Y.h i) (B := wCode lv.2.2.2 ((lift ϖ TI).map s ⟨Y, i⟩))
      (wSup Y.h Y.D i a lv (chOf Y i a f)) (tInv ((supHom 𝕀 𝔸 𝔹 𝕤).map s ⟨aPt Y i a, f⟩).2) := by
  have eC : (argCtx TI TA TB tSrc 𝕎).R ((𝕂).refl s)
      ⟨shPt Y.h Y.D i a, mkChildren Y.h Y.D i a lv (chOf Y i a f)⟩
      ((subArgHom TI TA TB tSrc ϖ).map s ⟨aPt Y i a, f⟩) := by
    refine ⟨(ΓA).R_refl s _, ?_⟩
    intro s' k' γ'' r' b
    have E₁ := subPt_to (I := TI) ϖ k' (⟨Y, i⟩ : (𝔾I).V s) γ''.1 r'.fst
    have r0 := canBack Y.h Y.D i a k' r'
    have eP₁ : (𝔾A).R k' (aPt Y i a)
        ⟨subPt (I := TI) ϖ k' (⟨Y, i⟩ : (𝔾I).V s) γ''.1 r'.fst, (TA).res E₁ γ''.2⟩ :=
      ⟨subPt_R (I := TI) ϖ k' (⟨Y, i⟩ : (𝔾I).V s) γ''.1 r'.fst, (TA).R_trans r'.snd ((TA).res_R E₁ γ''.2)⟩
    have eP := Ctx.R_div (𝔾A) (h' := (𝕂).refl s') (cEdge Y i a k') eP₁
    have rb : (𝔹).R eP ((TB).res r0 b) ((TB).res (edge E₁ ((TA).res_R E₁ γ''.2)) b) :=
      (TB).R_trans ((TB).R_symm ((TB).res_R r0 b)) ((TB).res_R (edge E₁ ((TA).res_R E₁ γ''.2)) b)
    have eI := (childIdx 𝕀 𝔸 𝔹 𝕤).rel (h := (𝕂).refl s') (x := ⟨cPt Y i a k', (TB).res r0 b⟩)
      (y := ⟨⟨subPt (I := TI) ϖ k' (⟨Y, i⟩ : (𝔾I).V s) γ''.1 r'.fst, (TA).res E₁ γ''.2⟩,
        (TB).res (edge E₁ ((TA).res_R E₁ γ''.2)) b⟩) ⟨eP, rb⟩
    have N := f.2 s' s' k' ((𝕂).refl s') (cPt Y i a k') _ (cEdge Y i a k') eP _ _ rb
    have IN : (𝕎).R ((lift ϖ TI).rel eI)
        ((algIso K₀ lv ℓ').inv s' _ (f.1 s' k' (cPt Y i a k') (cEdge Y i a k') ((TB).res r0 b)))
        ((algIso K₀ lv ℓ').inv s' _ (f.1 s' k' _ eP₁ ((TB).res (edge E₁ ((TA).res_R E₁ γ''.2)) b))) :=
      (algIso K₀ lv ℓ').inv_R eI N
    have T := wTo_inv lv.2.2.2
      ((algIso K₀ lv ℓ').inv s' _ (f.1 s' k' (cPt Y i a k') (cEdge Y i a k') ((TB).res r0 b)))
    exact (𝕎).R_trans ((𝕎).R_trans ((𝕎).R_symm ((𝕎).res_R _ _)) ((𝕎).R_trans T IN))
      ((𝕎).res_R (subChild_edge (I := TI) (A := TA) (B := TB) (src := tSrc) ϖ E₁ γ''.2 b)
        ((algIso K₀ lv ℓ').inv s' _ (f.1 s' k' _ eP₁ ((TB).res (edge E₁ ((TA).res_R E₁ γ''.2)) b))))
  exact ElAlong.related (C := ℂ) (wInv_R lv.2.2.2 ((ΓI).R_refl s _) ((supHom TI TA TB tSrc).rel eC).snd)

/-- The codes of the motive at the node of the subtrees and at the node of the model are equal. -/
theorem supCode (f : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V s (aPt Y i a)) :
    ((ℂ).S s).CodeEq (Y.M.M Y.h i (wSup Y.h Y.D i a lv (chOf Y i a f)))
      (Y.M.M Y.h i (tInv ((supHom 𝕀 𝔸 𝔹 𝕤).map s ⟨aPt Y i a, f⟩).2)) :=
  MotiveSpan.refl Y.h Y.h Y.M s ((𝕂).refl s) i _ i _ (Related.refl i) (sup_tInv Y i a f)

end Sup

/-! ## The algebra and the recursor -/

/-- The value of the algebra at a node with its induction hypotheses. -/
noncomputable def algVal {s : (𝕂).P} (γ : (elimCtx 𝕀 𝔸 𝔹 𝕤 𝕏).V s) :
    ((𝕏).sub ((supHom 𝕀 𝔸 𝔹 𝕤).comp (wk (ihTy 𝕀 𝔸 𝔹 𝕤 𝕏)))).V s γ :=
  ((ℂ).S s).cast (supCode γ.1.1.1.1 γ.1.1.1.2 γ.1.1.2 γ.1.2)
    (γ.1.1.1.1.g.f γ.1.1.1.1.h γ.1.1.1.2 γ.1.1.2 (chOf γ.1.1.1.1 γ.1.1.1.2 γ.1.1.2 γ.1.2)
      (hyOf γ.1.1.1.1 γ.1.1.1.2 γ.1.1.2 γ.1.2 γ.2))

theorem algVal_R {s t : (𝕂).P} {k : (𝕂).le t s} {γ : (elimCtx 𝕀 𝔸 𝔹 𝕤 𝕏).V s} {γ' : (elimCtx 𝕀 𝔸 𝔹 𝕤 𝕏).V t}
    (E : (elimCtx 𝕀 𝔸 𝔹 𝕤 𝕏).R k γ γ') :
    ElAlong ℂ k (A := γ.1.1.1.1.M.M γ.1.1.1.1.h γ.1.1.1.2 (tInv ((supHom 𝕀 𝔸 𝔹 𝕤).map s γ.1).2))
      (A₁ := γ'.1.1.1.1.M.M γ'.1.1.1.1.h γ'.1.1.1.2 (tInv ((supHom 𝕀 𝔸 𝔹 𝕤).map t γ'.1).2))
      (algVal γ) (algVal γ') :=
  elAlong_cast (supCode γ.1.1.1.1 γ.1.1.1.2 γ.1.1.2 γ.1.2) (supCode γ'.1.1.1.1 γ'.1.1.1.2 γ'.1.1.2 γ'.1.2)
    (node_R (Y := γ.1.1.1.1) (i := γ.1.1.1.2) (a := γ.1.1.2) (f := γ.1.2) (φ := γ.2) (Y' := γ'.1.1.1.1)
      (i' := γ'.1.1.1.2) (a' := γ'.1.1.2) (f' := γ'.1.2) (φ' := γ'.2) E)

/-- **The algebra**, a term over the context of the recursor of the model. -/
noncomputable def algTm :
    Tm (elimCtx 𝕀 𝔸 𝔹 𝕤 𝕏) ((𝕏).sub ((supHom 𝕀 𝔸 𝔹 𝕤).comp (wk (ihTy 𝕀 𝔸 𝔹 𝕤 𝕏)))) where
  V := fun _ γ => algVal γ
  R := fun {_ _ _ _ _} E => X_R (((supHom 𝕀 𝔸 𝔹 𝕤).comp (wk (ihTy 𝕀 𝔸 𝔹 𝕤 𝕏))).rel E) (algVal_R E)

local notation "𝔼" => Tm.elim (I := AlgI K₀ lv ℓ') (A := AlgA K₀ lv ℓ') (B := AlgB K₀ lv ℓ') (src := algSrc K₀ lv ℓ')
  (ElCode (algX (K₀ := K₀) (lv := lv) (ℓ' := ℓ'))) (algTm (K₀ := K₀) (lv := lv) (ℓ' := ℓ'))
local notation "𝕙" => ihTm (I := AlgI K₀ lv ℓ') (A := AlgA K₀ lv ℓ') (B := AlgB K₀ lv ℓ') (src := algSrc K₀ lv ℓ')
  (ElCode (algX (K₀ := K₀) (lv := lv) (ℓ' := ℓ'))) (algTm (K₀ := K₀) (lv := lv) (ℓ' := ℓ'))

/-- The codes of the motive at an element and at the element of its tree are equal. -/
theorem elimCode {s : (𝕂).P} (Y : AlgPt K₀ lv ℓ' s) (i : ((ℂ).S s).El ((ℂ).resU Y.h Y.D.I))
    (x : ((ℂ).S s).El (((𝔽).w lv Y.D).fam Y.h i)) :
    ((ℂ).S s).CodeEq (Y.M.M Y.h i (tInv (tTo (Z := (⟨Y, i⟩ : (𝔾I).V s)) x))) (Y.M.M Y.h i x) :=
  MotiveSpan.refl Y.h Y.h Y.M s ((𝕂).refl s) i _ i x (Related.refl i) (tInv_to (Z := (⟨Y, i⟩ : (𝔾I).V s)) x)

/-- **The recursor** of a signature with a motive and an algebra, at an element of the family of the trees. -/
noncomputable def wElimY {s : (𝕂).P} (Y : AlgPt K₀ lv ℓ' s) (i : ((ℂ).S s).El ((ℂ).resU Y.h Y.D.I))
    (x : ((ℂ).S s).El (((𝔽).w lv Y.D).fam Y.h i)) : ((ℂ).S s).El (Y.M.M Y.h i x) :=
  ((ℂ).S s).cast (elimCode Y i x) ((𝔼).V s ⟨⟨Y, i⟩, tTo (Z := (⟨Y, i⟩ : (𝔾I).V s)) x⟩)

/-- **The recursor is natural**: for signatures, motives and algebras that agree below the later stage, the values
at related indices and trees are related along the arrow. -/
theorem wElimY_along {s t : (𝕂).P} {k : (𝕂).le t s} {Y : AlgPt K₀ lv ℓ' s} {Y' : AlgPt K₀ lv ℓ' t}
    (e : (𝔾).R k Y Y') {i : ((ℂ).S s).El ((ℂ).resU Y.h Y.D.I)} {i' : ((ℂ).S t).El ((ℂ).resU Y'.h Y'.D.I)}
    {x : ((ℂ).S s).El (((𝔽).w lv Y.D).fam Y.h i)} {x' : ((ℂ).S t).El (((𝔽).w lv Y'.D).fam Y'.h i')}
    (ri : ElAlong ℂ k i i') (rx : ElAlong ℂ k x x') : ElAlong ℂ k (wElimY Y i x) (wElimY Y' i' x') := by
  have eI : (𝔾I).R k ⟨Y, i⟩ ⟨Y', i'⟩ :=
    ⟨e, (sigEdge k (X := ⟨Y.p, Y.h, Y.D⟩) (Y := ⟨Y'.p, Y'.h, Y'.D⟩) e.1 ri).snd⟩
  have eW : (𝔾W).R k ⟨⟨Y, i⟩, tTo (Z := (⟨Y, i⟩ : (𝔾I).V s)) x⟩ ⟨⟨Y', i'⟩, tTo (Z := (⟨Y', i'⟩ : (𝔾I).V t)) x'⟩ :=
    ⟨eI, tTo_R eI rx⟩
  exact elAlong_cast (elimCode Y i x) (elimCode Y' i' x') (X_along eW ((𝔼).R eW))

/-- The recursor of the model at a tree is the recursor at the element of the tree. -/
theorem elim_tInv {s : (𝕂).P} (Z : (𝔾I).V s) (w : (𝕋).V s Z) :
    Related ((ℂ).S s) (A := Z.1.M.M Z.1.h Z.2 (tInv w)) (B := Z.1.M.M Z.1.h Z.2 (tInv w))
      ((𝔼).V s ⟨Z, w⟩) (wElimY Z.1 Z.2 (tInv w)) := by
  have e : (𝔾W).R ((𝕂).refl s) ⟨Z, w⟩ ⟨Z, tTo (tInv w)⟩ := ⟨(𝔾I).R_refl s Z, (𝕋).R_symm (tTo_inv w)⟩
  exact Related.trans (ElAlong.related (C := ℂ) (X_along e ((𝔼).R e)))
    (Related.cast (elimCode Z.1 Z.2 (tInv w)) ((𝔼).V s ⟨Z, tTo (tInv w)⟩))

/-! ## The computation rule -/

section Comp

variable {s : (BasePreorder.lift K₀).P} (Y : AlgPt K₀ lv ℓ' s)
  (i : ((presheafCore (BasePreorder.lift K₀)).S s).El ((presheafCore (BasePreorder.lift K₀)).resU Y.h Y.D.I))
  (a : ((presheafCore (BasePreorder.lift K₀)).S s).El (Y.D.A.fam Y.h i))
  (c : WChildren (presheafCore (BasePreorder.lift K₀)) Y.D ((presheafWFormer K₀).w lv Y.D) Y.h i a)

/-- A restriction of a shape is related to its restriction with the same signature, motive and algebra. -/
theorem cBack {s' : (𝕂).P} (k : (𝕂).le s' s) {γ' : (𝔾A).V s'} (r : (𝔾A).R k (aPt Y i a) γ') :
    (𝔾A).R ((𝕂).refl s') γ' (cPt Y i a k) :=
  Ctx.R_div (𝔾A) (h' := (𝕂).refl s') r (cEdge Y i a k)

/-- **The subtrees of a node as the children of a node of the model.** -/
noncomputable def fcOf : (childrenTy 𝕀 𝔸 𝔹 𝕤 𝕋).V s (aPt Y i a) :=
  ⟨fun s' k γ' r b =>
      (𝕋).res (h := (𝕂).refl s')
        (γ := (childIdx 𝕀 𝔸 𝔹 𝕤).map s' ⟨cPt Y i a k, (𝔹).res (cBack Y i a k r) b⟩)
        (γ' := (childIdx 𝕀 𝔸 𝔹 𝕤).map s' ⟨γ', b⟩)
        ((𝔾I).R_symm ((childIdx 𝕀 𝔸 𝔹 𝕤).rel (h := (𝕂).refl s') (x := ⟨γ', b⟩)
          (y := ⟨cPt Y i a k, (𝔹).res (cBack Y i a k r) b⟩) ⟨cBack Y i a k r, (𝔹).res_R (cBack Y i a k r) b⟩))
        (tTo (Z := (childIdx 𝕀 𝔸 𝔹 𝕤).map s' ⟨cPt Y i a k, (𝔹).res (cBack Y i a k r) b⟩)
          (c.f k ((𝔹).res (cBack Y i a k r) b))),
    fun s' t h₁ h₂ γ' γ'' r r' b b' rb => by
      have r0 := cBack Y i a h₁ r
      have r0' := cBack Y i a ((𝕂).trans h₂ h₁) ((𝔾A).R_trans r r')
      have eA : (𝔾A).R h₂ (cPt Y i a h₁) (cPt Y i a ((𝕂).trans h₂ h₁)) :=
        (𝔾A).R_trans ((𝔾A).R_trans ((𝔾A).R_symm r0) r') r0'
      have eb : (𝔹).R eA ((𝔹).res r0 b) ((𝔹).res r0' b') :=
        (𝔹).R_trans ((𝔹).R_trans ((𝔹).R_symm ((𝔹).res_R r0 b)) rb) ((𝔹).res_R r0' b')
      have eI := (childIdx 𝕀 𝔸 𝔹 𝕤).rel (h := h₂) (x := ⟨cPt Y i a h₁, (𝔹).res r0 b⟩)
        (y := ⟨cPt Y i a ((𝕂).trans h₂ h₁), (𝔹).res r0' b'⟩) ⟨eA, eb⟩
      exact (𝕋).R_trans ((𝕋).R_trans ((𝕋).R_symm ((𝕋).res_R _ _))
        (tTo_R eI (c.coh h₁ h₂ _ _ (elB_along ((lift (lift ϖ TI) TA).rel eA) eb))))
        ((𝕋).res_R _ _)⟩

/-- The subtrees of the node of the model of the subtrees of a node are these subtrees. -/
theorem chOf_fcOf {s' : (𝕂).P} (k : (𝕂).le s' s)
    (b : ((ℂ).S s').El (Y.D.B ((𝕂).trans k Y.h) (resR ℂ Y.h k i) (Y.D.resA Y.h k i a))) :
    Related ((ℂ).S s') ((chOf Y i a (fcOf Y i a c)).f k b) (c.f k b) := by
  have r0 := cBack Y i a k (cEdge Y i a k)
  have eI := (childIdx 𝕀 𝔸 𝔹 𝕤).rel (h := (𝕂).refl s') (x := ⟨cPt Y i a k, b⟩)
    (y := ⟨cPt Y i a k, (𝔹).res r0 b⟩) ⟨r0, (𝔹).res_R r0 b⟩
  have h1 := tInv_R eI ((𝕋).R_symm ((𝕋).res_R ((𝔾I).R_symm eI)
    (tTo (Z := (childIdx 𝕀 𝔸 𝔹 𝕤).map s' ⟨cPt Y i a k, (𝔹).res r0 b⟩) (c.f k ((𝔹).res r0 b)))))
  have h2 := tInv_to (Z := (childIdx 𝕀 𝔸 𝔹 𝕤).map s' ⟨cPt Y i a k, (𝔹).res r0 b⟩) (c.f k ((𝔹).res r0 b))
  have h3 : Related ((ℂ).S s') (c.f k ((𝔹).res r0 b)) (c.f k b) :=
    c.resp k (Related.symm (ElAlong.related (C := ℂ)
      (elB_along ((lift (lift ϖ TI) TA).rel r0) ((𝔹).res_R r0 b))))
  exact Related.trans (ElAlong.related (C := ℂ) h1) (Related.trans h2 h3)

/-- **The computation rule**: at a node the recursor is the algebra at induction hypotheses that are the recursive
calls. -/
theorem wElimY_sup (ih : WHyps ℂ 𝔽 lv Y.D Y.M Y.h i a c)
    (hih : ∀ {s' : (𝕂).P} (k : (𝕂).le s' s)
      (b : ((ℂ).S s').El (Y.D.B ((𝕂).trans k Y.h) (resR ℂ Y.h k i) (Y.D.resA Y.h k i a))),
      Related ((ℂ).S s') (ih.f k b)
        (wElimY ((𝔾).res k Y) (Y.D.src ((𝕂).trans k Y.h) (resR ℂ Y.h k i) (Y.D.resA Y.h k i a) b) (c.f k b))) :
    Related ((ℂ).S s) (wElimY Y i (wSup Y.h Y.D i a lv c)) (Y.g.f Y.h i a c ih) := by
  have w1 : Related ((ℂ).S s) (wSup Y.h Y.D i a lv c) (wSup Y.h Y.D i a lv (chOf Y i a (fcOf Y i a c))) :=
    ElAlong.related (C := ℂ) (wSup_rel lv ((𝕂).refl s) (SigSpan.refl _ _ Y.D)
      (ElAlong.of_related (Related.refl i)) (ElAlong.of_related (Related.refl a))
      (fun k' b b' rb => Related.symm (Related.trans (chOf_fcOf Y i a c k' b') (c.resp k' (Related.symm rb)))))
  have w2 := Related.trans w1 (sup_tInv Y i a (fcOf Y i a c))
  have T : (𝕋).R ((𝔾I).R_refl s ⟨Y, i⟩) (tTo (Z := (⟨Y, i⟩ : (𝔾I).V s)) (wSup Y.h Y.D i a lv c))
      ((supHom 𝕀 𝔸 𝔹 𝕤).map s ⟨aPt Y i a, fcOf Y i a c⟩).2 :=
    (𝕋).R_trans (tTo_R ((𝔾I).R_refl s ⟨Y, i⟩) (ElAlong.of_related w2)) (tTo_inv _)
  have eW : (𝔾W).R ((𝕂).refl s) ⟨⟨Y, i⟩, tTo (Z := (⟨Y, i⟩ : (𝔾I).V s)) (wSup Y.h Y.D i a lv c)⟩
      ((supHom 𝕀 𝔸 𝔹 𝕤).map s ⟨aPt Y i a, fcOf Y i a c⟩) := ⟨(𝔾I).R_refl s ⟨Y, i⟩, T⟩
  have s2 := ElAlong.related (C := ℂ) (X_along eW ((𝔼).R eW))
  have s3 := ElAlong.related (C := ℂ)
    (X_along ((𝔾W).R_refl s ((supHom 𝕀 𝔸 𝔹 𝕤).map s ⟨aPt Y i a, fcOf Y i a c⟩))
      (Tm.elim_sup (𝕏) algTm s ⟨aPt Y i a, fcOf Y i a c⟩))
  have hy : ∀ {r' : (𝕂).P} (k : (𝕂).le r' s)
      (b b' : ((ℂ).S r').El (Y.D.B ((𝕂).trans k Y.h) (resR ℂ Y.h k i) (Y.D.resA Y.h k i a))),
      Related ((ℂ).S r') b b' →
      Related ((ℂ).S r')
        ((hyOf Y i a (fcOf Y i a c) ((𝕙).V s ⟨aPt Y i a, fcOf Y i a c⟩)).f k b) (ih.f k b') := by
    intro r' k b b' rb
    have e1 := elim_tInv ((childIdx 𝕀 𝔸 𝔹 𝕤).map r' ⟨cPt Y i a k, b⟩)
      ((fcOf Y i a c).1 r' k (cPt Y i a k) (cEdge Y i a k) b)
    have e2 := ElAlong.related (C := ℂ) (wElimY_along ((𝔾).R_refl r' ((𝔾).res k Y))
      (ElAlong.of_related ((SigSpan.refl Y.h Y.h Y.D).2.2.2 k (resR ℂ Y.h k i) (Y.D.resA Y.h k i a) b
        (resR ℂ Y.h k i) (Y.D.resA Y.h k i a) b' (Related.refl _) (Related.refl _) rb))
      (ElAlong.of_related (Related.trans (chOf_fcOf Y i a c k b) (c.resp k rb))))
    exact Related.trans e1 (Related.trans e2 (Related.symm (hih k b')))
  have s5 := AlgSpan.refl Y.h Y.h Y.g s ((𝕂).refl s) i a (chOf Y i a (fcOf Y i a c))
    (hyOf Y i a (fcOf Y i a c) ((𝕙).V s ⟨aPt Y i a, fcOf Y i a c⟩)) i a c ih (Related.refl i) (Related.refl a)
    (fun k b b' rb => ⟨Related.trans (chOf_fcOf Y i a c k b) (c.resp k rb), hy k b b' rb⟩)
  have c1 := Related.cast (elimCode Y i (wSup Y.h Y.D i a lv c))
    ((𝔼).V s ⟨⟨Y, i⟩, tTo (Z := (⟨Y, i⟩ : (𝔾I).V s)) (wSup Y.h Y.D i a lv c)⟩)
  have c4 := Related.cast (supCode Y i a (fcOf Y i a c))
    (Y.g.f Y.h i a (chOf Y i a (fcOf Y i a c))
      (hyOf Y i a (fcOf Y i a c) ((𝕙).V s ⟨aPt Y i a, fcOf Y i a c⟩)))
  exact Related.trans (Related.symm c1) (Related.trans s2 (Related.trans s3 (Related.trans (Related.symm c4) s5)))

end Comp

end PresheafModel

open PresheafModel

/-- **Indexed W-types of the presheaf model with the recursor into every level**: the former and the constructor of
`presheafWFormer`, the recursor of a signature with a motive and an algebra, its naturality along the arrows of
stages, and its computation rule at a node. -/
noncomputable def presheafW (K₀ : BasePreorder.{u}) : FullW (presheafCore (BasePreorder.lift K₀)) where
  toWFormer := presheafWFormer K₀
  elim := fun {p _ _ _ _ ℓ'} lv D M g {q} h i x => wElimY (⟨p, h, D, M, g⟩ : AlgPt K₀ lv ℓ' q) i x
  elim_res := fun {p _ _ _ _ ℓ'} lv D M g {q _} h h' _ _ _ _ ri rx =>
    wElimY_along (Y := (⟨p, h, D, M, g⟩ : AlgPt K₀ lv ℓ' q))
      (Y' := ⟨p, (BasePreorder.lift K₀).trans h' h, D, M, g⟩)
      ((algCtx K₀ lv ℓ').res_R h' ⟨p, h, D, M, g⟩) ri rx
  elim_sup := fun {p _ _ _ _ ℓ'} lv D M g {q} h i a c ih H =>
    Related.eqv (wElimY_sup (⟨p, h, D, M, g⟩ : AlgPt K₀ lv ℓ' q) i a c ih (fun k b => Related.of_eqv (H k b)))
  elim_along := fun {p q} h {_ _ _ _ ℓ'} lv {D D₁ M M₁ g g₁} H HM HA {s} h' _ _ _ _ ri rx =>
    ElAlong.related (wElimY_along (k := (BasePreorder.lift K₀).refl s)
      (Y := (⟨p, (BasePreorder.lift K₀).trans h' h, D, M, g⟩ : AlgPt K₀ lv ℓ' s)) (Y' := ⟨q, h', D₁, M₁, g₁⟩)
      ⟨(SigSpan.ofAlong H).mono h', (MotiveSpan.ofAlong (h := h) HM).mono h',
        (AlgSpan.ofAlong (h := h) HA).mono h'⟩
      (ElAlong.of_related ri) (ElAlong.of_related rx))

end SheafModel
