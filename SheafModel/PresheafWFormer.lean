/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafWSig
import Sheaf.WSubstitution

/-!
# The former and the constructor of indexed W-types in the presheaf model

The elements of the code `wCode` of the W-type of a signature are, through the isomorphism `Sheaf.ElCode.codeWIso`, the
natural trees of the indexed W-type `Sheaf.Ty.W` over the context of the signatures (`wTo`, `wInv`).

* `mkChildren`: the subtrees of a node (`WChildren`) as an element of the type of the children of the W-type of the
  model. A child at any restriction of the shape in the context is the subtree at the restricted shape of the
  signature itself, at the transported position, restricted back.
* `wSup`: the node, the constructor `Sheaf.supHom` of the model through the isomorphism.
* `wSup_rel`: nodes of signatures that agree, with related shapes and subtrees, are related along an arrow.
* `presheafWFormer K₀ : WFormer (presheafCore (BasePreorder.lift K₀))`.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code)

namespace PresheafModel

variable {K₀ : BasePreorder.{u}} {ℓI ℓA ℓB : Nat}

/-- The indexed W-type of the model over the signatures with an index. -/
noncomputable abbrev WT (K₀ : BasePreorder.{u}) (ℓI ℓA ℓB : Nat) : Ty (SigICtx (BasePreorder.lift K₀) ℓI ℓA ℓB) :=
  Ty.W (ElCode (sigI (BasePreorder.lift K₀) ℓI ℓA ℓB)) (ElCode (sigA (BasePreorder.lift K₀) ℓI ℓA ℓB))
    (ElCode (sigB (BasePreorder.lift K₀) ℓI ℓA ℓB)) (sigSrc (BasePreorder.lift K₀) ℓI ℓA ℓB)

/-- The decoding of the code of the W-type is the W-type of the model. -/
noncomputable abbrev wIso (K₀ : BasePreorder.{u}) (ℓI ℓA ℓB : Nat) :
    Ty.Iso (ElCode (wTm K₀ ℓI ℓA ℓB)) (WT K₀ ℓI ℓA ℓB) :=
  ElCode.codeWIso (sigI (BasePreorder.lift K₀) ℓI ℓA ℓB) (sigA (BasePreorder.lift K₀) ℓI ℓA ℓB)
    (sigB (BasePreorder.lift K₀) ℓI ℓA ℓB) (sigSrc (BasePreorder.lift K₀) ℓI ℓA ℓB)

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

/-! ## The trees of a code -/

/-- The tree of an element of the code of the W-type. -/
noncomputable def wTo : {ℓW : Nat} → (lv : 1 ≤ ℓW) → {s : (𝕂).P} → {δ : (ΓI).V s} → El₁ (up (wCode lv δ)) → (𝕎).V s δ
  | 0, lv, _, _, _ => absurd lv (Nat.not_succ_le_zero 0)
  | _ + 1, _, s, δ, x => (wIso K₀ ℓI ℓA ℓB).to s δ x

/-- The element of the code of the W-type of a tree. -/
noncomputable def wInv : {ℓW : Nat} → (lv : 1 ≤ ℓW) → {s : (𝕂).P} → {δ : (ΓI).V s} → (𝕎).V s δ → El₁ (up (wCode lv δ))
  | 0, lv, _, _, _ => absurd lv (Nat.not_succ_le_zero 0)
  | _ + 1, _, s, δ, w => (wIso K₀ ℓI ℓA ℓB).inv s δ w

theorem wTo_R {ℓW : Nat} (lv : 1 ≤ ℓW) {s t : (𝕂).P} {k : (𝕂).le t s} {δ : (ΓI).V s} {δ' : (ΓI).V t} (e : (ΓI).R k δ δ')
    {x : El₁ (up (wCode lv δ))} {y : El₁ (up (wCode lv δ'))}
    (H : ElAlong ℂ k (A := wCode lv δ) (A₁ := wCode lv δ') x y) : (𝕎).R e (wTo lv x) (wTo lv y) := by
  cases ℓW with
  | zero => exact absurd lv (Nat.not_succ_le_zero 0)
  | succ n =>
    exact (wIso K₀ ℓI ℓA ℓB).to_R e ((elAlong_iff k (A := wCode lv δ) (A₁ := wCode lv δ') x y).mp H).2

theorem wInv_R {ℓW : Nat} (lv : 1 ≤ ℓW) {s t : (𝕂).P} {k : (𝕂).le t s} {δ : (ΓI).V s} {δ' : (ΓI).V t}
    (e : (ΓI).R k δ δ') {w : (𝕎).V s δ} {w' : (𝕎).V t δ'} (H : (𝕎).R e w w') :
    ElAlong ℂ k (A := wCode lv δ) (A₁ := wCode lv δ') (wInv lv w) (wInv lv w') := by
  cases ℓW with
  | zero => exact absurd lv (Nat.not_succ_le_zero 0)
  | succ n =>
    exact (elAlong_iff k (A := wCode lv δ) (A₁ := wCode lv δ') _ _).mpr
      ⟨(wTm K₀ ℓI ℓA ℓB).R e, (wIso K₀ ℓI ℓA ℓB).inv_R e H⟩

theorem wTo_inv {ℓW : Nat} (lv : 1 ≤ ℓW) {s : (𝕂).P} {δ : (ΓI).V s} (w : (𝕎).V s δ) :
    (𝕎).R ((ΓI).R_refl s δ) (wTo lv (wInv lv w)) w := by
  cases ℓW with
  | zero => exact absurd lv (Nat.not_succ_le_zero 0)
  | succ n => exact (wIso K₀ ℓI ℓA ℓB).to_inv s δ w

theorem wInv_to {ℓW : Nat} (lv : 1 ≤ ℓW) {s : (𝕂).P} {δ : (ΓI).V s} (x : El₁ (up (wCode lv δ))) :
    Related ((ℂ).S s) (A := wCode lv δ) (B := wCode lv δ) (wInv lv (wTo lv x)) x := by
  cases ℓW with
  | zero => exact absurd lv (Nat.not_succ_le_zero 0)
  | succ n =>
    have H : ElAlong ℂ ((𝕂).refl s) (ℓ := n + 1) (A := wCode lv δ) (A₁ := wCode lv δ) (wInv lv (wTo lv x)) x :=
      (elAlong_iff ((𝕂).refl s) (ℓ := n + 1) (A := wCode lv δ) (A₁ := wCode lv δ) _ _).mpr
        ⟨(wTm K₀ ℓI ℓA ℓB).R ((ΓI).R_refl s δ), (wIso K₀ ℓI ℓA ℓB).inv_to s δ x⟩
    exact ElAlong.related H

/-! ## Relations of the shapes and the positions along the edges -/

theorem elA_along {s t : (𝕂).P} {k : (𝕂).le t s} {X : (ΓI).V s} {Y : (ΓI).V t} (e : (ΓI).R k X Y) {a : (TA).V s X}
    {a' : (TA).V t Y} (ra : (TA).R e a a') :
    ElAlong ℂ k (A := X.1.D.A.fam X.1.h X.2) (A₁ := Y.1.D.A.fam Y.1.h Y.2) a a' :=
  (elAlong_iff k (A := X.1.D.A.fam X.1.h X.2) (A₁ := Y.1.D.A.fam Y.1.h Y.2) a a').mpr ⟨(sigA 𝕂 ℓI ℓA ℓB).R e, ra⟩

theorem elB_along {s t : (𝕂).P} {k : (𝕂).le t s} {X : (ΓA).V s} {Y : (ΓA).V t} (e : (ΓA).R k X Y) {b : (TB).V s X}
    {b' : (TB).V t Y} (rb : (TB).R e b b') :
    ElAlong ℂ k (A := X.1.1.D.B X.1.1.h X.1.2 X.2) (A₁ := Y.1.1.D.B Y.1.1.h Y.1.2 Y.2) b b' :=
  (elAlong_iff k (A := X.1.1.D.B X.1.1.h X.1.2 X.2) (A₁ := Y.1.1.D.B Y.1.1.h Y.1.2 Y.2) b b').mpr
    ⟨(sigB 𝕂 ℓI ℓA ℓB).R e, rb⟩

/-! ## The restrictions of a shape of a signature -/

section Node

variable {p q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
  (D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB)
  (i : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h D.I))
  (a : ((presheafCore (BasePreorder.lift K₀)).S q).El (D.A.fam h i))

/-- A shape at an index, as an element of the context. -/
abbrev shPt : (ΓA).V q := ⟨sigPt h D i, a⟩

/-- The restriction of a shape at an index to a later stage, with the same signature. -/
noncomputable abbrev canPt {q' : (𝕂).P} (h' : (𝕂).le q' q) : (ΓA).V q' :=
  ⟨sigPt ((𝕂).trans h' h) D (resR ℂ h h' i), D.resA h h' i a⟩

theorem canEdge {q' : (𝕂).P} (h' : (𝕂).le q' q) : (ΓA).R h' (shPt h D i a) (canPt h D i a h') :=
  ⟨sigEdge h' (X := ⟨p, h, D⟩) (Y := ⟨p, (𝕂).trans h' h, D⟩) (SigSpan.refl _ _ D) (Related.cast _ _),
    ((elAlong_iff h' (A := D.A.fam h i) (A₁ := D.A.fam ((𝕂).trans h' h) (resR ℂ h h' i)) a
      (D.resA h h' i a)).mp (Related.cast _ _)).2⟩

/-- A restriction of a shape in the context is related to its restriction with the same signature. -/
theorem canBack {q' : (𝕂).P} (h' : (𝕂).le q' q) {γ' : (ΓA).V q'} (r : (ΓA).R h' (shPt h D i a) γ') :
    (ΓA).R ((𝕂).refl q') γ' (canPt h D i a h') :=
  Ctx.R_div ΓA (h' := (𝕂).refl q') r (canEdge h D i a h')

variable {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)

/-- **The subtrees of a node as the children of a node of the W-type of the model.** -/
noncomputable def mkChildren (c : WChildren ℂ D (wFam lv D) h i a) :
    (childrenTy TI TA TB tSrc 𝕎).V q (shPt h D i a) :=
  ⟨fun q' h' γ' r b =>
      (𝕎).res (h := (𝕂).refl q')
        (γ := sigPt ((𝕂).trans h' h) D (D.src ((𝕂).trans h' h) (resR ℂ h h' i) (D.resA h h' i a)
          ((TB).res (canBack h D i a h' r) b)))
        (γ' := (childIdx TI TA TB tSrc).map q' ⟨γ', b⟩)
        ((ΓI).R_symm ((childIdx TI TA TB tSrc).rel (h := (𝕂).refl q') (x := ⟨γ', b⟩)
          (y := ⟨canPt h D i a h', (TB).res (canBack h D i a h' r) b⟩)
          ⟨canBack h D i a h' r, (TB).res_R (canBack h D i a h' r) b⟩))
        (wTo lv.2.2.2 (c.f h' ((TB).res (canBack h D i a h' r) b))),
    fun q' s h₁ h₂ γ' γ'' r r' b b' rb => by
      have r0 := canBack h D i a h₁ r
      have r0' := canBack h D i a ((𝕂).trans h₂ h₁) ((ΓA).R_trans r r')
      have eB : (ΓB).R h₂ ⟨canPt h D i a h₁, (TB).res r0 b⟩ ⟨canPt h D i a ((𝕂).trans h₂ h₁), (TB).res r0' b'⟩ :=
        ⟨(ΓA).R_trans ((ΓA).R_trans ((ΓA).R_symm r0) r') r0',
          (TB).R_trans ((TB).R_trans ((TB).R_symm ((TB).res_R r0 b)) rb) ((TB).res_R r0' b')⟩
      exact (𝕎).R_trans ((𝕎).R_trans ((𝕎).R_symm ((𝕎).res_R _ _))
        (wTo_R lv.2.2.2 ((childIdx TI TA TB tSrc).rel eB) (c.coh h₁ h₂ _ _ (elB_along eB.fst eB.snd))))
        ((𝕎).res_R _ _)⟩

/-- **The node** with a shape and its subtrees. -/
noncomputable def wSup (c : WChildren ℂ D (wFam lv D) h i a) : ((ℂ).S q).El ((wFam lv D).fam h i) :=
  wInv lv.2.2.2 ((supHom TI TA TB tSrc).map q ⟨shPt h D i a, mkChildren h D i a lv c⟩).2

end Node

/-- **Nodes are related along an arrow** when their signatures agree below the later stage and their indices,
shapes and subtrees are related. -/
theorem wSup_rel {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {p p' s t : (𝕂).P} (k : (𝕂).le t s) {D : WSig ℂ p ℓI ℓA ℓB}
    {D' : WSig ℂ p' ℓI ℓA ℓB} {h : (𝕂).le s p} {h' : (𝕂).le t p'} (H : SigSpan ((𝕂).trans k h) h' D D')
    {i : ((ℂ).S s).El ((ℂ).resU h D.I)} {a : ((ℂ).S s).El (D.A.fam h i)} {c : WChildren ℂ D (wFam lv D) h i a}
    {i' : ((ℂ).S t).El ((ℂ).resU h' D'.I)} {a' : ((ℂ).S t).El (D'.A.fam h' i')}
    {c' : WChildren ℂ D' (wFam lv D') h' i' a'} (ri : ElAlong ℂ k i i') (ra : ElAlong ℂ k a a')
    (hc : ∀ {r : (𝕂).P} (k' : (𝕂).le r t)
      (b : ((ℂ).S r).El (D.B ((𝕂).trans ((𝕂).trans k' k) h) (resR ℂ h ((𝕂).trans k' k) i)
        (D.resA h ((𝕂).trans k' k) i a)))
      (b' : ((ℂ).S r).El (D'.B ((𝕂).trans k' h') (resR ℂ h' k' i') (D'.resA h' k' i' a'))),
      Related ((ℂ).S r) b b' → Related ((ℂ).S r) (c.f ((𝕂).trans k' k) b) (c'.f k' b')) :
    ElAlong ℂ k (wSup h D i a lv c) (wSup h' D' i' a' lv c') := by
  have eI : (ΓI).R k (sigPt h D i) (sigPt h' D' i') := sigEdge k (X := ⟨p, h, D⟩) (Y := ⟨p', h', D'⟩) H ri
  have eA : (ΓA).R k (shPt h D i a) (shPt h' D' i' a') :=
    ⟨eI, ((elAlong_iff k (A := D.A.fam h i) (A₁ := D'.A.fam h' i') a a').mp ra).2⟩
  have eC : (argCtx TI TA TB tSrc 𝕎).R k ⟨shPt h D i a, mkChildren h D i a lv c⟩
      ⟨shPt h' D' i' a', mkChildren h' D' i' a' lv c'⟩ := by
    refine ⟨eA, ?_⟩
    intro s' k' γ'' r' b
    have r0 := canBack h D i a ((𝕂).trans k' k) ((ΓA).R_trans eA r')
    have r0' := canBack h' D' i' a' k' r'
    have eB : (ΓB).R ((𝕂).refl s') ⟨canPt h D i a ((𝕂).trans k' k), (TB).res r0 b⟩
        ⟨canPt h' D' i' a' k', (TB).res r0' b⟩ :=
      ⟨(ΓA).R_trans ((ΓA).R_symm r0) r0', (TB).R_trans ((TB).R_symm ((TB).res_R r0 b)) ((TB).res_R r0' b)⟩
    exact (𝕎).R_trans ((𝕎).R_trans ((𝕎).R_symm ((𝕎).res_R _ _))
      (wTo_R lv.2.2.2 ((childIdx TI TA TB tSrc).rel eB)
        (ElAlong.of_related (hc k' _ _ (ElAlong.related (elB_along eB.fst eB.snd))))))
      ((𝕎).res_R _ _)
  exact wInv_R lv.2.2.2 eI ((supHom TI TA TB tSrc).rel eC).snd

end PresheafModel

open PresheafModel

/-- **The former and the constructor of indexed W-types of the presheaf model**: the family of the trees of a
signature, the node of a shape and its subtrees, and their naturality along the arrows of stages. -/
noncomputable def presheafWFormer (K₀ : BasePreorder.{u}) : WFormer (presheafCore (BasePreorder.lift K₀)) where
  w := fun lv D => wFam lv D
  sup := fun {_ _ _ _ _} lv D {_} h i a c => wSup h D i a lv c
  w_along := fun {_ _} h {_ _ _ _} lv {_ _} H => wFam_along h lv H
  sup_res := fun {_ _ _ _ _} lv D {_ _} _ h' _ _ _ _ _ _ ri ra hc =>
    wSup_rel lv h' (SigSpan.refl _ _ D) ri ra (fun k' b b' r => hc k' b b' r)
  sup_along := fun {_ _} _ {_ _ _ _} lv {_ _} H {s} h' _ _ _ _ _ _ ri ra hc =>
    ElAlong.related (wSup_rel lv ((BasePreorder.lift K₀).refl s) ((SigSpan.ofAlong H).mono h')
      (ElAlong.of_related ri) (ElAlong.of_related ra) (fun k' b b' r => hc k' b b' r))

end SheafModel
