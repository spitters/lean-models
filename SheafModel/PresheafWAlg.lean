/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafWFormer

/-!
# Signatures with a motive and an algebra, as a context of presheaves

The recursor of the indexed W-types of the presheaf model is the recursor `Sheaf.Tm.elim` of the model over a context
whose elements carry the motive and the algebra. The context `algCtx` has as elements at a stage `s` the signatures at
a stage `p` with `s ≤ p`, with a motive over the trees and an algebra for it (`AlgPt`). Two elements are related when
the signatures, the motives and the algebras agree at all the stages below the later one.

* `MotiveSpan`, `AlgSpan`: the relations of the motives and of the algebras, with reflexivity, symmetry, transitivity
  and restriction to a later stage. The relations `MotiveAlong` and `AlgAlong` of `SheafModel.FullModel` are instances.
* `chTransport`, `hyTransport`: the subtrees and the induction hypotheses of a node transported to a signature that
  agrees; they give the transitivity of `AlgSpan`.
* `algCtx`: the context, and `algPi`: the substitution to the context of the signatures.
-/

set_option autoImplicit false

universe u v

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code)

/-! ## Restrictions of related elements -/

section Generic

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, v} K}

/-- The restrictions of related elements are related. -/
theorem resR_rel {p p' t s : K.P} {h₀ : K.le t p} {h₁ : K.le t p'} (k : K.le s t) {ℓ : Nat} {A : (C.S p).U ℓ}
    {A' : (C.S p').U ℓ} {x : (C.S t).El (C.resU h₀ A)} {x' : (C.S t).El (C.resU h₁ A')}
    (r : Related (C.S t) x x') : Related (C.S s) (resR C h₀ k x) (resR C h₁ k x') :=
  Related.trans (Related.symm (Related.cast _ _)) (Related.trans (C.resEl_related k r) (Related.cast _ _))

/-- The restrictions of related shapes are related. -/
theorem WSig.resA_rel {p p' t s : K.P} {ℓI ℓA ℓB : Nat} {D : WSig C p ℓI ℓA ℓB} {D' : WSig C p' ℓI ℓA ℓB}
    {h₀ : K.le t p} {h₁ : K.le t p'} (k : K.le s t) {i : (C.S t).El (C.resU h₀ D.I)}
    {i' : (C.S t).El (C.resU h₁ D'.I)} {a : (C.S t).El (D.A.fam h₀ i)} {a' : (C.S t).El (D'.A.fam h₁ i')}
    (r : Related (C.S t) a a') : Related (C.S s) (D.resA h₀ k i a) (D'.resA h₁ k i' a') :=
  Related.trans (Related.symm (Related.cast _ _)) (Related.trans (C.resEl_related k r) (Related.cast _ _))

/-- The subtrees at related positions of one stage are related. -/
theorem WChildren.resp {p q : K.P} {ℓI ℓA ℓB ℓW : Nat} {D : WSig C p ℓI ℓA ℓB} {W : KripkeFamily C D.I ℓW}
    {h : K.le q p} {i : (C.S q).El (C.resU h D.I)} {a : (C.S q).El (D.A.fam h i)} (c : WChildren C D W h i a)
    {s : K.P} (h' : K.le s q) {b b' : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i a))}
    (r : Related (C.S s) b b') : Related (C.S s) (c.f h' b) (c.f h' b') :=
  ElAlong.related (c.coh h' (K.refl s) b b' (ElAlong.of_related r))

/-- The induction hypotheses at related positions of one stage are related. -/
theorem WHyps.resp {F : WFormer C} {p q : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} {lv : WLevel ℓI ℓA ℓB ℓW}
    {D : WSig C p ℓI ℓA ℓB} {M : KripkeMotive C (F.w lv D) ℓ'} {h : K.le q p} {i : (C.S q).El (C.resU h D.I)}
    {a : (C.S q).El (D.A.fam h i)} {c : WChildren C D (F.w lv D) h i a} (ih : WHyps C F lv D M h i a c)
    {s : K.P} (h' : K.le s q) {b b' : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i a))}
    (r : Related (C.S s) b b') : Related (C.S s) (ih.f h' b) (ih.f h' b') :=
  ElAlong.related (ih.coh h' (K.refl s) b b' (ElAlong.of_related r))

end Generic

namespace PresheafModel

variable {K₀ : BasePreorder.{u}} {ℓI ℓA ℓB ℓW : Nat}

local notation "𝕂" => BasePreorder.lift K₀
local notation "ℂ" => presheafCore (BasePreorder.lift K₀)
local notation "𝔽" => presheafWFormer K₀

/-! ## Motives that agree below a stage -/

/-- **Two motives agree below a stage**: equal codes at related indices and related trees. -/
def MotiveSpan (lv : WLevel ℓI ℓA ℓB ℓW) {ℓ' : Nat} {p p' t : (BasePreorder.lift K₀).P}
    (h₀ : (BasePreorder.lift K₀).le t p) (h₁ : (BasePreorder.lift K₀).le t p')
    {D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB}
    {D' : WSig (presheafCore (BasePreorder.lift K₀)) p' ℓI ℓA ℓB}
    (M : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D) ℓ')
    (M' : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D') ℓ') : Prop :=
  ∀ (r : (𝕂).P) (k : (𝕂).le r t) (i : ((ℂ).S r).El ((ℂ).resU ((𝕂).trans k h₀) D.I))
    (x : ((ℂ).S r).El (((𝔽).w lv D).fam ((𝕂).trans k h₀) i))
    (i' : ((ℂ).S r).El ((ℂ).resU ((𝕂).trans k h₁) D'.I))
    (x' : ((ℂ).S r).El (((𝔽).w lv D').fam ((𝕂).trans k h₁) i')),
    Related ((ℂ).S r) i i' → Related ((ℂ).S r) x x' →
    ((ℂ).S r).CodeEq (M.M ((𝕂).trans k h₀) i x) (M'.M ((𝕂).trans k h₁) i' x')

namespace MotiveSpan

variable {lv : WLevel ℓI ℓA ℓB ℓW} {ℓ' : Nat} {p p' p'' t : (BasePreorder.lift K₀).P}
  {D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB}
  {D' : WSig (presheafCore (BasePreorder.lift K₀)) p' ℓI ℓA ℓB}
  {D'' : WSig (presheafCore (BasePreorder.lift K₀)) p'' ℓI ℓA ℓB}
  {M : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D) ℓ'}
  {M' : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D') ℓ'}
  {M'' : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D'') ℓ'}

theorem refl (h₀ h₁ : (𝕂).le t p) (M : KripkeMotive ℂ ((𝔽).w lv D) ℓ') : MotiveSpan lv h₀ h₁ M M :=
  fun r k i x i' x' ri rx => CodeAlong.codeEq (C := ℂ)
    (M.coh ((𝕂).trans k h₀) ((𝕂).refl r) i x i' x' (ElAlong.of_related ri) (ElAlong.of_related rx))

theorem symm {h₀ : (𝕂).le t p} {h₁ : (𝕂).le t p'} (H : MotiveSpan lv h₀ h₁ M M') : MotiveSpan lv h₁ h₀ M' M :=
  fun _ k i x i' x' ri rx => ceSymm (H _ k i' x' i x (Related.symm ri) (Related.symm rx))

theorem trans {h₀ : (𝕂).le t p} {h₁ : (𝕂).le t p'} {h₂ : (𝕂).le t p''} (HS : SigSpan h₀ h₁ D D')
    (H : MotiveSpan lv h₀ h₁ M M') (H' : MotiveSpan lv h₁ h₂ M' M'') : MotiveSpan lv h₀ h₂ M M'' := by
  intro r k i x i'' x'' ri rx
  have ri₁ : Related ((ℂ).S r) i (((ℂ).S r).cast (HS.1 k) i) := Related.cast _ _
  have rx₁ : Related ((ℂ).S r) x (((ℂ).S r).cast (wFam_span lv (HS.mono k) ri₁) x) := Related.cast _ _
  exact ceTrans (H _ k i x _ _ ri₁ rx₁)
    (H' _ k _ _ i'' x'' (Related.trans (Related.symm ri₁) ri) (Related.trans (Related.symm rx₁) rx))

theorem mono {h₀ : (𝕂).le t p} {h₁ : (𝕂).le t p'} (H : MotiveSpan lv h₀ h₁ M M') {s : (𝕂).P} (k : (𝕂).le s t) :
    MotiveSpan lv ((𝕂).trans k h₀) ((𝕂).trans k h₁) M M' :=
  fun _ k' i x i' x' ri rx => H _ ((𝕂).trans k' k) i x i' x' ri rx

theorem ofAlong {q : (𝕂).P} {h : (𝕂).le q p} {D₁ : WSig ℂ q ℓI ℓA ℓB} {M₁ : KripkeMotive ℂ ((𝔽).w lv D₁) ℓ'}
    (H : MotiveAlong ℂ h M M₁) : MotiveSpan lv h ((𝕂).refl q) M M₁ :=
  fun _ k i x i' x' ri rx => H k i x i' x' ri rx

/-- The motives at elements related along an arrow are related along the arrow. -/
theorem along {s : (𝕂).P} {h : (𝕂).le s p} {h' : (𝕂).le t p'} (k : (𝕂).le t s)
    (H : MotiveSpan lv ((𝕂).trans k h) h' M M') {i : ((ℂ).S s).El ((ℂ).resU h D.I)}
    {x : ((ℂ).S s).El (((𝔽).w lv D).fam h i)} {i' : ((ℂ).S t).El ((ℂ).resU h' D'.I)}
    {x' : ((ℂ).S t).El (((𝔽).w lv D').fam h' i')} (ri : ElAlong ℂ k i i') (rx : ElAlong ℂ k x x') :
    CodeAlong ℂ k (M.M h i x) (M'.M h' i' x') :=
  ceTrans
    (M.coh h k i x (resR ℂ h k i) (((ℂ).S t).cast (((𝔽).w lv D).nat h k i) ((ℂ).resEl k x)) (Related.cast _ _)
      (Related.cast _ _))
    (H _ ((𝕂).refl t) _ _ i' x' (Related.trans (Related.symm (Related.cast _ _)) ri)
      (Related.trans (Related.symm (Related.cast _ _)) rx))

end MotiveSpan

/-! ## Transport of the subtrees and of the induction hypotheses -/

section Transport

variable {lv : WLevel ℓI ℓA ℓB ℓW} {ℓ' : Nat} {p p' t : (BasePreorder.lift K₀).P}
  {h₀ : (BasePreorder.lift K₀).le t p} {h₁ : (BasePreorder.lift K₀).le t p'}
  {D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB}
  {D' : WSig (presheafCore (BasePreorder.lift K₀)) p' ℓI ℓA ℓB} (H : SigSpan h₀ h₁ D D')
  {i : ((presheafCore (BasePreorder.lift K₀)).S t).El ((presheafCore (BasePreorder.lift K₀)).resU h₀ D.I)}
  {i' : ((presheafCore (BasePreorder.lift K₀)).S t).El ((presheafCore (BasePreorder.lift K₀)).resU h₁ D'.I)}
  {a : ((presheafCore (BasePreorder.lift K₀)).S t).El (D.A.fam h₀ i)}
  {a' : ((presheafCore (BasePreorder.lift K₀)).S t).El (D'.A.fam h₁ i')}
  (ri : Related ((presheafCore (BasePreorder.lift K₀)).S t) i i')
  (ra : Related ((presheafCore (BasePreorder.lift K₀)).S t) a a')

include H ri ra in
/-- The positions of the restrictions of related shapes of signatures that agree are equal codes. -/
theorem transB {s : (𝕂).P} (k : (𝕂).le s t) :
    ((ℂ).S s).CodeEq (D'.B ((𝕂).trans k h₁) (resR ℂ h₁ k i') (D'.resA h₁ k i' a'))
      (D.B ((𝕂).trans k h₀) (resR ℂ h₀ k i) (D.resA h₀ k i a)) :=
  ceSymm (H.2.2.1 k _ _ _ _ (resR_rel k ri) (WSig.resA_rel k ra))

include H ri ra in
/-- The indices of the subtrees at a position and at the transported position are related. -/
theorem transSrc {s : (𝕂).P} (k : (𝕂).le s t)
    (b' : ((ℂ).S s).El (D'.B ((𝕂).trans k h₁) (resR ℂ h₁ k i') (D'.resA h₁ k i' a'))) :
    Related ((ℂ).S s)
      (D.src ((𝕂).trans k h₀) (resR ℂ h₀ k i) (D.resA h₀ k i a) (((ℂ).S s).cast (transB H ri ra k) b'))
      (D'.src ((𝕂).trans k h₁) (resR ℂ h₁ k i') (D'.resA h₁ k i' a') b') :=
  H.2.2.2 k _ _ _ _ _ _ (resR_rel k ri) (WSig.resA_rel k ra) (Related.symm (Related.cast (transB H ri ra k) b'))

include H ri ra in
/-- The codes of the trees at the two indices are equal. -/
theorem transW {s : (𝕂).P} (k : (𝕂).le s t)
    (b' : ((ℂ).S s).El (D'.B ((𝕂).trans k h₁) (resR ℂ h₁ k i') (D'.resA h₁ k i' a'))) :
    ((ℂ).S s).CodeEq
      (((𝔽).w lv D).fam ((𝕂).trans k h₀)
        (D.src ((𝕂).trans k h₀) (resR ℂ h₀ k i) (D.resA h₀ k i a) (((ℂ).S s).cast (transB H ri ra k) b')))
      (((𝔽).w lv D').fam ((𝕂).trans k h₁) (D'.src ((𝕂).trans k h₁) (resR ℂ h₁ k i') (D'.resA h₁ k i' a') b')) :=
  wFam_span lv (H.mono k) (transSrc H ri ra k b')

/-- The subtrees of a node, transported to a related shape of a signature that agrees. -/
noncomputable def chTransport (c : WChildren ℂ D ((𝔽).w lv D) h₀ i a) : WChildren ℂ D' ((𝔽).w lv D') h₁ i' a' where
  f := fun {s} k b' => ((ℂ).S s).cast (transW (lv := lv) H ri ra k b')
    (c.f k (((ℂ).S s).cast (transB H ri ra k) b'))
  coh := fun {_ _} h' h'' b b₂ rb =>
    Related.trans
      ((ℂ).resEl_related h'' (Related.symm (Related.cast (transW (lv := lv) H ri ra h' b)
        (c.f h' (((ℂ).S _).cast (transB H ri ra h') b)))))
      (Related.trans
        (c.coh h' h'' (((ℂ).S _).cast (transB H ri ra h') b)
          (((ℂ).S _).cast (transB H ri ra ((𝕂).trans h'' h')) b₂)
          (Related.trans ((ℂ).resEl_related h'' (Related.symm (Related.cast (transB H ri ra h') b)))
            (Related.trans rb (Related.cast (transB H ri ra ((𝕂).trans h'' h')) b₂))))
        (Related.cast (transW (lv := lv) H ri ra ((𝕂).trans h'' h') b₂)
          (c.f ((𝕂).trans h'' h') (((ℂ).S _).cast (transB H ri ra ((𝕂).trans h'' h')) b₂))))

theorem chTransport_rel (c : WChildren ℂ D ((𝔽).w lv D) h₀ i a) {s : (𝕂).P} (k : (𝕂).le s t)
    {b : ((ℂ).S s).El (D.B ((𝕂).trans k h₀) (resR ℂ h₀ k i) (D.resA h₀ k i a))}
    {b' : ((ℂ).S s).El (D'.B ((𝕂).trans k h₁) (resR ℂ h₁ k i') (D'.resA h₁ k i' a'))}
    (rb : Related ((ℂ).S s) b b') : Related ((ℂ).S s) (c.f k b) ((chTransport H ri ra c).f k b') :=
  Related.trans (c.resp k (Related.trans rb (Related.cast (transB H ri ra k) b')))
    (Related.cast (transW (lv := lv) H ri ra k b') (c.f k (((ℂ).S s).cast (transB H ri ra k) b')))

variable {M : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D) ℓ'}
  {M' : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D') ℓ'}
  (HM : MotiveSpan lv h₀ h₁ M M')

include HM in
/-- The codes of the motive at a subtree and at the transported subtree are equal. -/
theorem transM (c : WChildren ℂ D ((𝔽).w lv D) h₀ i a) {s : (𝕂).P} (k : (𝕂).le s t)
    (b' : ((ℂ).S s).El (D'.B ((𝕂).trans k h₁) (resR ℂ h₁ k i') (D'.resA h₁ k i' a'))) :
    ((ℂ).S s).CodeEq
      (M.M ((𝕂).trans k h₀)
        (D.src ((𝕂).trans k h₀) (resR ℂ h₀ k i) (D.resA h₀ k i a) (((ℂ).S s).cast (transB H ri ra k) b'))
        (c.f k (((ℂ).S s).cast (transB H ri ra k) b')))
      (M'.M ((𝕂).trans k h₁) (D'.src ((𝕂).trans k h₁) (resR ℂ h₁ k i') (D'.resA h₁ k i' a') b')
        ((chTransport H ri ra c).f k b')) :=
  HM _ k _ _ _ _ (transSrc H ri ra k b')
    (Related.cast (transW (lv := lv) H ri ra k b') (c.f k (((ℂ).S s).cast (transB H ri ra k) b')))

/-- The induction hypotheses of a node, transported with the subtrees. -/
noncomputable def hyTransport {c : WChildren ℂ D ((𝔽).w lv D) h₀ i a} (ih : WHyps ℂ 𝔽 lv D M h₀ i a c) :
    WHyps ℂ 𝔽 lv D' M' h₁ i' a' (chTransport H ri ra c) where
  f := fun {s} k b' => ((ℂ).S s).cast (transM H ri ra HM c k b') (ih.f k (((ℂ).S s).cast (transB H ri ra k) b'))
  coh := fun {_ _} h' h'' b b₂ rb =>
    Related.trans
      ((ℂ).resEl_related h'' (Related.symm (Related.cast (transM H ri ra HM c h' b)
        (ih.f h' (((ℂ).S _).cast (transB H ri ra h') b)))))
      (Related.trans
        (ih.coh h' h'' (((ℂ).S _).cast (transB H ri ra h') b)
          (((ℂ).S _).cast (transB H ri ra ((𝕂).trans h'' h')) b₂)
          (Related.trans ((ℂ).resEl_related h'' (Related.symm (Related.cast (transB H ri ra h') b)))
            (Related.trans rb (Related.cast (transB H ri ra ((𝕂).trans h'' h')) b₂))))
        (Related.cast (transM H ri ra HM c ((𝕂).trans h'' h') b₂)
          (ih.f ((𝕂).trans h'' h') (((ℂ).S _).cast (transB H ri ra ((𝕂).trans h'' h')) b₂))))

theorem hyTransport_rel {c : WChildren ℂ D ((𝔽).w lv D) h₀ i a} (ih : WHyps ℂ 𝔽 lv D M h₀ i a c) {s : (𝕂).P}
    (k : (𝕂).le s t) {b : ((ℂ).S s).El (D.B ((𝕂).trans k h₀) (resR ℂ h₀ k i) (D.resA h₀ k i a))}
    {b' : ((ℂ).S s).El (D'.B ((𝕂).trans k h₁) (resR ℂ h₁ k i') (D'.resA h₁ k i' a'))}
    (rb : Related ((ℂ).S s) b b') : Related ((ℂ).S s) (ih.f k b) ((hyTransport H ri ra HM ih).f k b') :=
  Related.trans (ih.resp k (Related.trans rb (Related.cast (transB H ri ra k) b')))
    (Related.cast (transM H ri ra HM c k b') (ih.f k (((ℂ).S s).cast (transB H ri ra k) b')))

end Transport

/-! ## Algebras that agree below a stage -/

/-- **Two algebras agree below a stage**: related values at related shapes, subtrees and induction hypotheses. -/
def AlgSpan (lv : WLevel ℓI ℓA ℓB ℓW) {ℓ' : Nat} {p p' t : (BasePreorder.lift K₀).P}
    (h₀ : (BasePreorder.lift K₀).le t p) (h₁ : (BasePreorder.lift K₀).le t p')
    {D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB}
    {D' : WSig (presheafCore (BasePreorder.lift K₀)) p' ℓI ℓA ℓB}
    {M : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D) ℓ'}
    {M' : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D') ℓ'}
    (g : WAlg (presheafCore (BasePreorder.lift K₀)) (presheafWFormer K₀) lv D M)
    (g' : WAlg (presheafCore (BasePreorder.lift K₀)) (presheafWFormer K₀) lv D' M') : Prop :=
  ∀ (r : (𝕂).P) (k : (𝕂).le r t) (i : ((ℂ).S r).El ((ℂ).resU ((𝕂).trans k h₀) D.I))
    (a : ((ℂ).S r).El (D.A.fam ((𝕂).trans k h₀) i)) (c : WChildren ℂ D ((𝔽).w lv D) ((𝕂).trans k h₀) i a)
    (ih : WHyps ℂ 𝔽 lv D M ((𝕂).trans k h₀) i a c) (i' : ((ℂ).S r).El ((ℂ).resU ((𝕂).trans k h₁) D'.I))
    (a' : ((ℂ).S r).El (D'.A.fam ((𝕂).trans k h₁) i'))
    (c' : WChildren ℂ D' ((𝔽).w lv D') ((𝕂).trans k h₁) i' a') (ih' : WHyps ℂ 𝔽 lv D' M' ((𝕂).trans k h₁) i' a' c'),
    Related ((ℂ).S r) i i' → Related ((ℂ).S r) a a' →
    (∀ {r' : (𝕂).P} (k' : (𝕂).le r' r)
      (b : ((ℂ).S r').El (D.B ((𝕂).trans k' ((𝕂).trans k h₀)) (resR ℂ ((𝕂).trans k h₀) k' i)
        (D.resA ((𝕂).trans k h₀) k' i a)))
      (b' : ((ℂ).S r').El (D'.B ((𝕂).trans k' ((𝕂).trans k h₁)) (resR ℂ ((𝕂).trans k h₁) k' i')
        (D'.resA ((𝕂).trans k h₁) k' i' a'))),
      Related ((ℂ).S r') b b' → Related ((ℂ).S r') (c.f k' b) (c'.f k' b') ∧
        Related ((ℂ).S r') (ih.f k' b) (ih'.f k' b')) →
    Related ((ℂ).S r) (g.f ((𝕂).trans k h₀) i a c ih) (g'.f ((𝕂).trans k h₁) i' a' c' ih')

namespace AlgSpan

variable {lv : WLevel ℓI ℓA ℓB ℓW} {ℓ' : Nat} {p p' p'' t : (BasePreorder.lift K₀).P}
  {D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB}
  {D' : WSig (presheafCore (BasePreorder.lift K₀)) p' ℓI ℓA ℓB}
  {D'' : WSig (presheafCore (BasePreorder.lift K₀)) p'' ℓI ℓA ℓB}
  {M : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D) ℓ'}
  {M' : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D') ℓ'}
  {M'' : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D'') ℓ'}
  {g : WAlg (presheafCore (BasePreorder.lift K₀)) (presheafWFormer K₀) lv D M}
  {g' : WAlg (presheafCore (BasePreorder.lift K₀)) (presheafWFormer K₀) lv D' M'}
  {g'' : WAlg (presheafCore (BasePreorder.lift K₀)) (presheafWFormer K₀) lv D'' M''}

theorem refl (h₀ h₁ : (𝕂).le t p) (g : WAlg ℂ 𝔽 lv D M) : AlgSpan lv h₀ h₁ g g :=
  fun r k i a c ih i' a' c' ih' ri ra hc => ElAlong.related (C := ℂ)
    (g.coh ((𝕂).trans k h₀) ((𝕂).refl r) i a c ih i' a' c' ih' (ElAlong.of_related ri) (ElAlong.of_related ra)
      (fun h'' b b' rb => hc h'' b b' rb))

theorem symm {h₀ : (𝕂).le t p} {h₁ : (𝕂).le t p'} (H : AlgSpan lv h₀ h₁ g g') : AlgSpan lv h₁ h₀ g' g :=
  fun _ k i a c ih i' a' c' ih' ri ra hc => Related.symm
    (H _ k i' a' c' ih' i a c ih (Related.symm ri) (Related.symm ra) (fun k' b b' rb =>
      ⟨Related.symm (hc k' b' b (Related.symm rb)).1, Related.symm (hc k' b' b (Related.symm rb)).2⟩))

theorem mono {h₀ : (𝕂).le t p} {h₁ : (𝕂).le t p'} (H : AlgSpan lv h₀ h₁ g g') {s : (𝕂).P} (k : (𝕂).le s t) :
    AlgSpan lv ((𝕂).trans k h₀) ((𝕂).trans k h₁) g g' :=
  fun _ k' i a c ih i' a' c' ih' ri ra hc =>
    H _ ((𝕂).trans k' k) i a c ih i' a' c' ih' ri ra (fun k'' b b' rb => hc k'' b b' rb)

theorem ofAlong {q : (𝕂).P} {h : (𝕂).le q p} {D₁ : WSig ℂ q ℓI ℓA ℓB} {M₁ : KripkeMotive ℂ ((𝔽).w lv D₁) ℓ'}
    {g₁ : WAlg ℂ 𝔽 lv D₁ M₁} (H : AlgAlong ℂ 𝔽 h lv g g₁) : AlgSpan lv h ((𝕂).refl q) g g₁ :=
  fun _ k i a c ih i' a' c' ih' ri ra hc => H k i a c ih i' a' c' ih' ri ra (fun k'' b b' rb => hc k'' b b' rb)

theorem trans {h₀ : (𝕂).le t p} {h₁ : (𝕂).le t p'} {h₂ : (𝕂).le t p''} (HS : SigSpan h₀ h₁ D D')
    (HM : MotiveSpan lv h₀ h₁ M M') (H : AlgSpan lv h₀ h₁ g g') (H' : AlgSpan lv h₁ h₂ g' g'') :
    AlgSpan lv h₀ h₂ g g'' := by
  intro r k i a c ih i'' a'' c'' ih'' ri ra hc
  have ri₁ : Related ((ℂ).S r) i (((ℂ).S r).cast (HS.1 k) i) := Related.cast _ _
  have ra₁ : Related ((ℂ).S r) a (((ℂ).S r).cast (HS.2.1 k i _ ri₁) a) := Related.cast _ _
  refine Related.trans
    (H _ k i a c ih _ _ (chTransport (HS.mono k) ri₁ ra₁ c) (hyTransport (HS.mono k) ri₁ ra₁ (HM.mono k) ih) ri₁ ra₁
      (fun k' b b' rb => ⟨chTransport_rel (HS.mono k) ri₁ ra₁ c k' rb,
        hyTransport_rel (HS.mono k) ri₁ ra₁ (HM.mono k) ih k' rb⟩))
    (H' _ k _ _ (chTransport (HS.mono k) ri₁ ra₁ c) (hyTransport (HS.mono k) ri₁ ra₁ (HM.mono k) ih) i'' a'' c'' ih''
      (Related.trans (Related.symm ri₁) ri) (Related.trans (Related.symm ra₁) ra) (fun {r'} k' b' b'' rb => ?_))
  have rb₁ : Related ((ℂ).S r') (((ℂ).S r').cast (transB (HS.mono k) ri₁ ra₁ k') b') b' :=
    Related.symm (Related.cast _ _)
  have e₁ := chTransport_rel (HS.mono k) ri₁ ra₁ c k' rb₁
  have e₂ := hyTransport_rel (HS.mono k) ri₁ ra₁ (HM.mono k) ih k' rb₁
  have e₃ := hc k' (((ℂ).S r').cast (transB (HS.mono k) ri₁ ra₁ k') b') b'' (Related.trans rb₁ rb)
  exact ⟨Related.trans (Related.symm e₁) e₃.1, Related.trans (Related.symm e₂) e₃.2⟩

end AlgSpan

/-! ## The context -/

/-- A signature at a stage `p` with a motive and an algebra, seen from a stage `s ≤ p`. -/
structure AlgPt (K₀ : BasePreorder.{u}) {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (ℓ' : Nat)
    (s : (BasePreorder.lift K₀).P) : Type (u + 1) where
  /-- The stage of the signature. -/
  p : (BasePreorder.lift K₀).P
  /-- The arrow from the stage of the point. -/
  h : (BasePreorder.lift K₀).le s p
  /-- The signature. -/
  D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB
  /-- The motive. -/
  M : KripkeMotive (presheafCore (BasePreorder.lift K₀)) ((presheafWFormer K₀).w lv D) ℓ'
  /-- The algebra. -/
  g : WAlg (presheafCore (BasePreorder.lift K₀)) (presheafWFormer K₀) lv D M

/-- **The context of the signatures with a motive and an algebra.** -/
noncomputable def algCtx (K₀ : BasePreorder.{u}) {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (ℓ' : Nat) :
    Ctx (BasePreorder.lift K₀) where
  V := AlgPt K₀ lv ℓ'
  R := fun k X Y => SigSpan ((BasePreorder.lift K₀).trans k X.h) Y.h X.D Y.D ∧
    MotiveSpan lv ((BasePreorder.lift K₀).trans k X.h) Y.h X.M Y.M ∧
    AlgSpan lv ((BasePreorder.lift K₀).trans k X.h) Y.h X.g Y.g
  R_refl := fun _ X => ⟨SigSpan.refl _ _ X.D, MotiveSpan.refl _ _ X.M, AlgSpan.refl _ _ X.g⟩
  R_symm := fun H => ⟨SigSpan.symm H.1, MotiveSpan.symm H.2.1, AlgSpan.symm H.2.2⟩
  R_trans := fun {_ _ _ _ h' _ _ _} H H' =>
    ⟨SigSpan.trans (SigSpan.mono H.1 h') H'.1,
      MotiveSpan.trans (SigSpan.mono H.1 h') (MotiveSpan.mono H.2.1 h') H'.2.1,
      AlgSpan.trans (SigSpan.mono H.1 h') (MotiveSpan.mono H.2.1 h') (AlgSpan.mono H.2.2 h') H'.2.2⟩
  res := fun k X => ⟨X.p, (BasePreorder.lift K₀).trans k X.h, X.D, X.M, X.g⟩
  res_R := fun _ X => ⟨SigSpan.refl _ _ X.D, MotiveSpan.refl _ _ X.M, AlgSpan.refl _ _ X.g⟩
  R_func := fun H H' =>
    ⟨SigSpan.trans (SigSpan.symm H.1) H'.1,
      MotiveSpan.trans (SigSpan.symm H.1) (MotiveSpan.symm H.2.1) H'.2.1,
      AlgSpan.trans (SigSpan.symm H.1) (MotiveSpan.symm H.2.1) (AlgSpan.symm H.2.2) H'.2.2⟩

/-- The substitution that forgets the motive and the algebra. -/
noncomputable def algPi (K₀ : BasePreorder.{u}) {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (ℓ' : Nat) :
    Hom (algCtx K₀ lv ℓ') (SigCtx (BasePreorder.lift K₀) ℓI ℓA ℓB) where
  map := fun _ X => ⟨X.p, X.h, X.D⟩
  rel := fun H => H.1

end PresheafModel

end SheafModel
