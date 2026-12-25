/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.StepIso
import SheafModel.FullOfInvW

/-!
# Indexed W-types of a core of named codes, from an isomorphism of families

Let `C` be a Kripke core with indexed W-types `N : FullW C` and `D : Deco C` names for its codes. A former `w` of
families of trees in the core `D.core` of named codes whose families of codes are isomorphic to those of `N`
(`WCmp N D`) has the node and the recursor of `N`, carried along the isomorphism (`WCmp.full`).

* `Deco.wsigFst`: the signature of the codes of a signature of named codes, with `Deco.wsigFst_along`;
* `FamIso C F F'`: an isomorphism of two families over one code, at the stages; `FamIso.Along`;
* `WChildren.congr`, `WHyps.congr`, `WFormer.sup_congr`, `WAlg.congr`, `FullW.elim_congr`: the data of the W-types
  respect the relation at one stage;
* `WCmp N D`: the former of the named codes with its isomorphism to the former of `N`;
* `WCmp.childTo`, `WCmp.childInv`: the subtrees of a node along the isomorphism; `WCmp.sup`, `WCmp.former`;
* `WCmp.motive`, `WCmp.hypsInv`, `WCmp.hypsTo`, `WCmp.alg`: a motive, induction hypotheses and an algebra along the
  isomorphism; `WCmp.elim`;
* `WCmp.full`: the indexed W-types of the named codes.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf Tower

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-! ## The signature of the codes -/

/-- **The signature of the codes of a signature of named codes**: the first components. -/
def Deco.wsigFst (D : Deco C) {p : K.P} {ℓI ℓA ℓB : Nat} (X : WSig D.core p ℓI ℓA ℓB) : WSig C p ℓI ℓA ℓB where
  I := X.I.1
  A := D.famFst X.A
  B := fun {_} h i a => (X.B h i a).1
  B_coh := fun {_ _} h h' i a i' a' ri ra => X.B_coh h h' i a i' a' ri ra
  src := fun {_} h i a b => X.src h i a b
  src_coh := fun {_ _} h h' i a b i' a' b' ri ra rb => X.src_coh h h' i a b i' a' b' ri ra rb

/-- Signatures of named codes that restrict to each other have signatures of codes that restrict to each other. -/
theorem Deco.wsigFst_along (D : Deco C) {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB : Nat} {X : WSig D.core p ℓI ℓA ℓB}
    {X₁ : WSig D.core q ℓI ℓA ℓB} (c : WSig.Along h X X₁) : WSig.Along h (D.wsigFst X) (D.wsigFst X₁) :=
  ⟨c.1, fun {_} h' y y₁ r => c.2.1 h' y y₁ r, fun {_} h' i a i₁ a₁ ri ra => c.2.2.1 h' i a i₁ a₁ ri ra,
    fun {_} h' i a b i₁ a₁ b₁ ri ra rb => c.2.2.2 h' i a b i₁ a₁ b₁ ri ra rb⟩

/-! ## Isomorphisms of families -/

/-- An isomorphism of two families over a code: maps of the values at every later stage, in both directions,
that respect the relation, commute with restriction, and are inverse to each other, up to the relation. -/
structure FamIso (C : KripkeCore.{v, w} K) {p : K.P} {ℓ ℓ' : Nat} {I : (C.S p).U ℓ} (F F' : KripkeFamily C I ℓ') :
    Type (max v w) where
  to : ∀ {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h I)), (C.S q).El (F.fam h i) → (C.S q).El (F'.fam h i)
  inv : ∀ {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h I)), (C.S q).El (F'.fam h i) → (C.S q).El (F.fam h i)
  to_res : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (i : (C.S q).El (C.resU h I)) (x : (C.S q).El (F.fam h i))
    (i' : (C.S s).El (C.resU (K.trans h' h) I)) (x' : (C.S s).El (F.fam (K.trans h' h) i')),
    Related (C.S s) (C.resEl h' i) i' → Related (C.S s) (C.resEl h' x) x' →
    Related (C.S s) (C.resEl h' (to h i x)) (to (K.trans h' h) i' x')
  inv_res : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (i : (C.S q).El (C.resU h I))
    (y : (C.S q).El (F'.fam h i)) (i' : (C.S s).El (C.resU (K.trans h' h) I))
    (y' : (C.S s).El (F'.fam (K.trans h' h) i')),
    Related (C.S s) (C.resEl h' i) i' → Related (C.S s) (C.resEl h' y) y' →
    Related (C.S s) (C.resEl h' (inv h i y)) (inv (K.trans h' h) i' y')
  to_rel : ∀ {q : K.P} (h : K.le q p) (i i' : (C.S q).El (C.resU h I)) (x : (C.S q).El (F.fam h i))
    (x' : (C.S q).El (F.fam h i')), Related (C.S q) i i' → Related (C.S q) x x' →
    Related (C.S q) (to h i x) (to h i' x')
  inv_rel : ∀ {q : K.P} (h : K.le q p) (i i' : (C.S q).El (C.resU h I)) (y : (C.S q).El (F'.fam h i))
    (y' : (C.S q).El (F'.fam h i')), Related (C.S q) i i' → Related (C.S q) y y' →
    Related (C.S q) (inv h i y) (inv h i' y')
  inv_to : ∀ {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h I)) (x : (C.S q).El (F.fam h i)),
    Related (C.S q) (inv h i (to h i x)) x
  to_inv : ∀ {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h I)) (y : (C.S q).El (F'.fam h i)),
    Related (C.S q) (to h i (inv h i y)) y

/-- **The isomorphism `f₁` of families at a later stage is the restriction of `f`**: related values at related
indices and elements, in both directions. -/
structure FamIso.Along {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {I : (C.S p).U ℓ} {I₁ : (C.S q).U ℓ}
    {F F' : KripkeFamily C I ℓ'} {F₁ F₁' : KripkeFamily C I₁ ℓ'} (f : FamIso C F F') (f₁ : FamIso C F₁ F₁') :
    Prop where
  to : ∀ {s : K.P} (h' : K.le s q) (i : (C.S s).El (C.resU (K.trans h' h) I))
    (x : (C.S s).El (F.fam (K.trans h' h) i)) (i₁ : (C.S s).El (C.resU h' I₁)) (x₁ : (C.S s).El (F₁.fam h' i₁)),
    Related (C.S s) i i₁ → Related (C.S s) x x₁ → Related (C.S s) (f.to (K.trans h' h) i x) (f₁.to h' i₁ x₁)
  inv : ∀ {s : K.P} (h' : K.le s q) (i : (C.S s).El (C.resU (K.trans h' h) I))
    (y : (C.S s).El (F'.fam (K.trans h' h) i)) (i₁ : (C.S s).El (C.resU h' I₁)) (y₁ : (C.S s).El (F₁'.fam h' i₁)),
    Related (C.S s) i i₁ → Related (C.S s) y y₁ → Related (C.S s) (f.inv (K.trans h' h) i y) (f₁.inv h' i₁ y₁)

/-! ## The data of the W-types respect the relation at one stage -/

/-- Related elements of restrictions of two codes have related restrictions along a further arrow. -/
theorem resR_hrel {p p₁ s t : K.P} (h : K.le s p) (h₁ : K.le s p₁) (h'' : K.le t s) {ℓ : Nat} {A : (C.S p).U ℓ}
    {A₁ : (C.S p₁).U ℓ} {x : (C.S s).El (C.resU h A)} {x₁ : (C.S s).El (C.resU h₁ A₁)}
    (r : Related (C.S s) x x₁) : Related (C.S t) (resR C h h'' x) (resR C h₁ h'' x₁) :=
  Related.trans (Related.symm (resR_related h h'' x)) (Related.trans (C.resEl_related h'' r) (resR_related h₁ h'' x₁))

/-- Related shapes of two signatures have related restrictions. -/
theorem WSig.resA_hrel {p p₁ s t : K.P} {ℓI ℓA ℓB : Nat} (D : WSig C p ℓI ℓA ℓB) (D₁ : WSig C p₁ ℓI ℓA ℓB)
    (h : K.le s p) (h₁ : K.le s p₁) (h'' : K.le t s) {i : (C.S s).El (C.resU h D.I)}
    {a : (C.S s).El (D.A.fam h i)} {i₁ : (C.S s).El (C.resU h₁ D₁.I)} {a₁ : (C.S s).El (D₁.A.fam h₁ i₁)}
    (r : Related (C.S s) a a₁) : Related (C.S t) (D.resA h h'' i a) (D₁.resA h₁ h'' i₁ a₁) :=
  Related.trans (D.resA_related h h'' i a)
    (Related.trans (C.resEl_related h'' r) (Related.symm (D₁.resA_related h₁ h'' i₁ a₁)))

/-- The restriction of the index of a subtree is the index of the subtree at every position related to the
restriction. -/
theorem WSig.src_child {p : K.P} {ℓI ℓA ℓB : Nat} (D : WSig C p ℓI ℓA ℓB) {q s t : K.P} (h : K.le q p)
    (h' : K.le s q) (h'' : K.le t s) (i : (C.S q).El (C.resU h D.I)) (a : (C.S q).El (D.A.fam h i))
    (b : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i a)))
    (b' : (C.S t).El (D.B (K.trans (K.trans h'' h') h) (resR C h (K.trans h'' h') i)
      (D.resA h (K.trans h'' h') i a)))
    (r : Related (C.S t) (C.resEl h'' b) b') :
    Related (C.S t) (C.resEl h'' (D.src (K.trans h' h) (resR C h h' i) (D.resA h h' i a) b))
      (D.src (K.trans (K.trans h'' h') h) (resR C h (K.trans h'' h') i) (D.resA h (K.trans h'' h') i a) b') :=
  D.src_coh (K.trans h' h) h'' (resR C h h' i) (D.resA h h' i a) b (resR C h (K.trans h'' h') i)
    (D.resA h (K.trans h'' h') i a) b'
    (Related.trans (C.resEl_related h'' (Related.symm (resR_related h h' i)))
      (Related.trans (C.resEl_trans_related h' h'' i) (resR_related h (K.trans h'' h') i)))
    (D.resA_res h h' h'' i a) r

/-- The subtrees at related positions of one stage are related. -/
theorem WChildren.congr {p : K.P} {ℓI ℓA ℓB ℓW : Nat} {D : WSig C p ℓI ℓA ℓB} {W : KripkeFamily C D.I ℓW}
    {q : K.P} {h : K.le q p} {i : (C.S q).El (C.resU h D.I)} {a : (C.S q).El (D.A.fam h i)}
    (c : WChildren C D W h i a) {s : K.P} (h' : K.le s q)
    {b b' : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i a))} (r : Related (C.S s) b b') :
    Related (C.S s) (c.f h' b) (c.f h' b') :=
  Related.trans (Related.symm (C.resEl_refl_related _))
    (c.coh h' (K.refl s) b b' (Related.trans (C.resEl_refl_related b) r))

/-- The induction hypotheses at related positions of one stage are related. -/
theorem WHyps.congr {F : WFormer C} {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} {lv : WLevel ℓI ℓA ℓB ℓW}
    {D : WSig C p ℓI ℓA ℓB} {M : KripkeMotive C (F.w lv D) ℓ'} {q : K.P} {h : K.le q p}
    {i : (C.S q).El (C.resU h D.I)} {a : (C.S q).El (D.A.fam h i)} {c : WChildren C D (F.w lv D) h i a}
    (ih : WHyps C F lv D M h i a c) {s : K.P} (h' : K.le s q)
    {b b' : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i a))} (r : Related (C.S s) b b') :
    Related (C.S s) (ih.f h' b) (ih.f h' b') :=
  Related.trans (Related.symm (C.resEl_refl_related _))
    (ih.coh h' (K.refl s) b b' (Related.trans (C.resEl_refl_related b) r))

/-- The nodes of related shapes and subtrees of one stage are related. -/
theorem WFormer.sup_congr (F : WFormer C) {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    (D : WSig C p ℓI ℓA ℓB) {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h D.I))
    (a : (C.S q).El (D.A.fam h i)) (c : WChildren C D (F.w lv D) h i a) (i' : (C.S q).El (C.resU h D.I))
    (a' : (C.S q).El (D.A.fam h i')) (c' : WChildren C D (F.w lv D) h i' a') (ri : Related (C.S q) i i')
    (ra : Related (C.S q) a a')
    (H : ∀ {t : K.P} (h'' : K.le t q)
      (b : (C.S t).El (D.B (K.trans h'' h) (resR C h h'' i) (D.resA h h'' i a)))
      (b' : (C.S t).El (D.B (K.trans h'' h) (resR C h h'' i') (D.resA h h'' i' a'))),
      Related (C.S t) b b' → Related (C.S t) (c.f h'' b) (c'.f h'' b')) :
    Related (C.S q) (F.sup lv D h i a c) (F.sup lv D h i' a' c') :=
  Related.trans (Related.symm (C.resEl_refl_related _))
    (F.sup_res lv D h (K.refl q) i a c i' a' c' (Related.trans (C.resEl_refl_related i) ri)
      (Related.trans (C.resEl_refl_related a) ra) (fun {_} h'' b b' r => H h'' b b' r))

/-- The values of an algebra at related shapes, subtrees and induction hypotheses of one stage are related. -/
theorem WAlg.congr {F : WFormer C} {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} {lv : WLevel ℓI ℓA ℓB ℓW}
    {D : WSig C p ℓI ℓA ℓB} {M : KripkeMotive C (F.w lv D) ℓ'} (g : WAlg C F lv D M) {q : K.P} (h : K.le q p)
    (i : (C.S q).El (C.resU h D.I)) (a : (C.S q).El (D.A.fam h i)) (c : WChildren C D (F.w lv D) h i a)
    (ih : WHyps C F lv D M h i a c) (i' : (C.S q).El (C.resU h D.I)) (a' : (C.S q).El (D.A.fam h i'))
    (c' : WChildren C D (F.w lv D) h i' a') (ih' : WHyps C F lv D M h i' a' c') (ri : Related (C.S q) i i')
    (ra : Related (C.S q) a a')
    (H : ∀ {t : K.P} (h'' : K.le t q)
      (b : (C.S t).El (D.B (K.trans h'' h) (resR C h h'' i) (D.resA h h'' i a)))
      (b' : (C.S t).El (D.B (K.trans h'' h) (resR C h h'' i') (D.resA h h'' i' a'))),
      Related (C.S t) b b' → Related (C.S t) (c.f h'' b) (c'.f h'' b') ∧
        Related (C.S t) (ih.f h'' b) (ih'.f h'' b')) :
    Related (C.S q) (g.f h i a c ih) (g.f h i' a' c' ih') :=
  Related.trans (Related.symm (C.resEl_refl_related _))
    (g.coh h (K.refl q) i a c ih i' a' c' ih' (Related.trans (C.resEl_refl_related i) ri)
      (Related.trans (C.resEl_refl_related a) ra) (fun {_} h'' b b' r => H h'' b b' r))

/-- The values of the recursor at related trees of one stage are related. -/
theorem FullW.elim_congr (N : FullW C) {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    (D : WSig C p ℓI ℓA ℓB) (M : KripkeMotive C (N.w lv D) ℓ') (g : WAlg C N.toWFormer lv D M) {q : K.P}
    (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((N.w lv D).fam h i))
    (i' : (C.S q).El (C.resU h D.I)) (x' : (C.S q).El ((N.w lv D).fam h i')) (ri : Related (C.S q) i i')
    (rx : Related (C.S q) x x') : Related (C.S q) (N.elim lv D M g h i x) (N.elim lv D M g h i' x') :=
  Related.trans (Related.symm (C.resEl_refl_related _))
    (N.elim_res lv D M g h (K.refl q) i x i' x' (Related.trans (C.resEl_refl_related i) ri)
      (Related.trans (C.resEl_refl_related x) rx))

/-! ## The comparison -/

/-- **A former of indexed W-types of the named codes with an isomorphism to the W-types of the codes.** -/
structure WCmp (N : FullW C) (D : Deco C) : Type (max v w) where
  w : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat}, WLevel ℓI ℓA ℓB ℓW → (X : WSig D.core p ℓI ℓA ℓB) →
    KripkeFamily D.core X.I ℓW
  w_along : ∀ {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    {X : WSig D.core p ℓI ℓA ℓB} {X₁ : WSig D.core q ℓI ℓA ℓB}, WSig.Along h X X₁ →
    FamilyAlong D.core h (w lv X) (w lv X₁)
  iso : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (X : WSig D.core p ℓI ℓA ℓB),
    FamIso C (D.famFst (w lv X)) (N.w lv (D.wsigFst X))
  iso_along : ∀ {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    {X : WSig D.core p ℓI ℓA ℓB} {X₁ : WSig D.core q ℓI ℓA ℓB}, WSig.Along h X X₁ →
    FamIso.Along h (iso lv X) (iso lv X₁)

namespace WCmp

variable {N : FullW C} {D : Deco C} (X : WCmp N D)

/-! ### The subtrees and the node -/

section Node

variable {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (Sg : WSig D.core p ℓI ℓA ℓB)

/-- The subtrees of a node of the named codes, as trees of `N`. -/
def childTo {q : K.P} (h : K.le q p) (i : (D.core.S q).El (D.core.resU h Sg.I))
    (a : (D.core.S q).El (Sg.A.fam h i)) (c : WChildren D.core Sg (X.w lv Sg) h i a) :
    WChildren C (D.wsigFst Sg) (N.w lv (D.wsigFst Sg)) h i a where
  f := fun {_} h' b => (X.iso lv Sg).to (K.trans h' h) _ (c.f h' b)
  coh := fun {_ _} h' h'' b b' r => (X.iso lv Sg).to_res (K.trans h' h) h'' _ (c.f h' b) _
    (c.f (K.trans h'' h') b') ((D.wsigFst Sg).src_child h h' h'' i a b b' r) (c.coh h' h'' b b' r)

/-- The subtrees of a node of `N`, as trees of the named codes. -/
def childInv {q : K.P} (h : K.le q p) (i : (D.core.S q).El (D.core.resU h Sg.I))
    (a : (D.core.S q).El (Sg.A.fam h i)) (c : WChildren C (D.wsigFst Sg) (N.w lv (D.wsigFst Sg)) h i a) :
    WChildren D.core Sg (X.w lv Sg) h i a where
  f := fun {_} h' b => (X.iso lv Sg).inv (K.trans h' h) _ (c.f h' b)
  coh := fun {_ _} h' h'' b b' r => (X.iso lv Sg).inv_res (K.trans h' h) h'' _ (c.f h' b) _
    (c.f (K.trans h'' h') b') ((D.wsigFst Sg).src_child h h' h'' i a b b' r) (c.coh h' h'' b b' r)

/-- **The node of the named codes**: the node of `N` at the subtrees, along the isomorphism. -/
def sup {q : K.P} (h : K.le q p) (i : (D.core.S q).El (D.core.resU h Sg.I))
    (a : (D.core.S q).El (Sg.A.fam h i)) (c : WChildren D.core Sg (X.w lv Sg) h i a) :
    (D.core.S q).El ((X.w lv Sg).fam h i) :=
  (X.iso lv Sg).inv h i (N.sup lv (D.wsigFst Sg) h i a (X.childTo lv Sg h i a c))

theorem sup_res {q s : K.P} (h : K.le q p) (h' : K.le s q) (i : (D.core.S q).El (D.core.resU h Sg.I))
    (a : (D.core.S q).El (Sg.A.fam h i)) (c : WChildren D.core Sg (X.w lv Sg) h i a)
    (i' : (D.core.S s).El (D.core.resU (K.trans h' h) Sg.I)) (a' : (D.core.S s).El (Sg.A.fam (K.trans h' h) i'))
    (c' : WChildren D.core Sg (X.w lv Sg) (K.trans h' h) i' a')
    (ri : Related (D.core.S s) (D.core.resEl h' i) i') (ra : Related (D.core.S s) (D.core.resEl h' a) a')
    (H : ∀ {t : K.P} (h'' : K.le t s) (b : (D.core.S t).El (Sg.B (K.trans (K.trans h'' h') h)
        (resR D.core h (K.trans h'' h') i) (Sg.resA h (K.trans h'' h') i a)))
      (b' : (D.core.S t).El (Sg.B (K.trans h'' (K.trans h' h)) (resR D.core (K.trans h' h) h'' i')
        (Sg.resA (K.trans h' h) h'' i' a'))),
      Related (D.core.S t) b b' → Related (D.core.S t) (c.f (K.trans h'' h') b) (c'.f h'' b')) :
    Related (D.core.S s) (D.core.resEl h' (X.sup lv Sg h i a c)) (X.sup lv Sg (K.trans h' h) i' a' c') :=
  (X.iso lv Sg).inv_res h h' i _ i' _ ri
    (N.sup_res lv (D.wsigFst Sg) h h' i a (X.childTo lv Sg h i a c) i' a' (X.childTo lv Sg (K.trans h' h) i' a' c')
      ri ra (fun {_} h'' b b' r => (X.iso lv Sg).to_rel (K.trans h'' (K.trans h' h)) _ _ _ _
        ((D.wsigFst Sg).src_congr (K.trans h'' (K.trans h' h)) (resR_of_res h h' h'' ri)
          ((D.wsigFst Sg).resA_of_res h h' h'' i a i' a' ra) r)
        (H h'' b b' r)))

theorem sup_along {q : K.P} (h : K.le q p) {Sg₁ : WSig D.core q ℓI ℓA ℓB} (hS : WSig.Along h Sg Sg₁) {s : K.P}
    (h' : K.le s q) (i : (D.core.S s).El (D.core.resU (K.trans h' h) Sg.I))
    (a : (D.core.S s).El (Sg.A.fam (K.trans h' h) i)) (c : WChildren D.core Sg (X.w lv Sg) (K.trans h' h) i a)
    (i₁ : (D.core.S s).El (D.core.resU h' Sg₁.I)) (a₁ : (D.core.S s).El (Sg₁.A.fam h' i₁))
    (c₁ : WChildren D.core Sg₁ (X.w lv Sg₁) h' i₁ a₁) (ri : Related (D.core.S s) i i₁)
    (ra : Related (D.core.S s) a a₁)
    (H : ∀ {t : K.P} (h'' : K.le t s) (b : (D.core.S t).El (Sg.B (K.trans h'' (K.trans h' h))
        (resR D.core (K.trans h' h) h'' i) (Sg.resA (K.trans h' h) h'' i a)))
      (b₁ : (D.core.S t).El (Sg₁.B (K.trans h'' h') (resR D.core h' h'' i₁) (Sg₁.resA h' h'' i₁ a₁))),
      Related (D.core.S t) b b₁ → Related (D.core.S t) (c.f h'' b) (c₁.f h'' b₁)) :
    Related (D.core.S s) (X.sup lv Sg (K.trans h' h) i a c) (X.sup lv Sg₁ h' i₁ a₁ c₁) :=
  (X.iso_along h lv hS).inv h' i _ i₁ _ ri
    (N.sup_along h lv (D.wsigFst_along h hS) h' i a (X.childTo lv Sg (K.trans h' h) i a c) i₁ a₁
      (X.childTo lv Sg₁ h' i₁ a₁ c₁) ri ra (fun {_} h'' b b₁ r => (X.iso_along h lv hS).to (K.trans h'' h') _ _ _ _
        (hS.2.2.2 (K.trans h'' h') _ _ b _ _ b₁ (resR_hrel (K.trans h' h) h' h'' ri)
          (WSig.resA_hrel Sg Sg₁ (K.trans h' h) h' h'' ra) r)
        (H h'' b b₁ r)))

end Node

/-- **The former and the node of the named codes.** -/
def former : WFormer D.core where
  w := X.w
  sup := fun {_ _ _ _ _} lv Sg {_} h i a c => X.sup lv Sg h i a c
  w_along := X.w_along
  sup_res := fun {_ _ _ _ _} lv Sg {_ _} h h' i a c i' a' c' ri ra H =>
    X.sup_res lv Sg h h' i a c i' a' c' ri ra H
  sup_along := fun {_ _} h {_ _ _ _} lv {_ _} hS {_} h' i a c i₁ a₁ c₁ ri ra H =>
    X.sup_along lv _ h hS h' i a c i₁ a₁ c₁ ri ra H

/-! ### Motives, induction hypotheses and algebras -/

section Elim

variable {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (Sg : WSig D.core p ℓI ℓA ℓB)

/-- The motive over the trees of `N` of a motive over the trees of the named codes. -/
def motive (M : KripkeMotive D.core (X.w lv Sg) ℓ') : KripkeMotive C (N.w lv (D.wsigFst Sg)) ℓ' where
  M := fun {_} h i y => (M.M h i ((X.iso lv Sg).inv h i y)).1
  coh := fun {_ _} h h' i y i' y' ri ry => M.coh h h' i _ i' _ ri ((X.iso lv Sg).inv_res h h' i y i' y' ri ry)

/-- Motives that restrict to each other have motives over the trees of `N` that restrict to each other. -/
theorem motive_along {q : K.P} (h : K.le q p) {Sg₁ : WSig D.core q ℓI ℓA ℓB} (hS : WSig.Along h Sg Sg₁)
    {M : KripkeMotive D.core (X.w lv Sg) ℓ'} {M₁ : KripkeMotive D.core (X.w lv Sg₁) ℓ'}
    (hM : MotiveAlong D.core h M M₁) : MotiveAlong C h (X.motive lv Sg M) (X.motive lv Sg₁ M₁) :=
  fun {_} h' i y i₁ y₁ ri ry => hM h' i _ i₁ _ ri ((X.iso_along h lv hS).inv h' i y i₁ y₁ ri ry)

variable {M : KripkeMotive D.core (X.w lv Sg) ℓ'}

/-- Induction hypotheses at subtrees of `N` are induction hypotheses at the subtrees of the named codes. -/
def hypsInv {q : K.P} {h : K.le q p} {i : (D.core.S q).El (D.core.resU h Sg.I)}
    {a : (D.core.S q).El (Sg.A.fam h i)} {c : WChildren C (D.wsigFst Sg) (N.w lv (D.wsigFst Sg)) h i a}
    (ih : WHyps C N.toWFormer lv (D.wsigFst Sg) (X.motive lv Sg M) h i a c) :
    WHyps D.core X.former lv Sg M h i a (X.childInv lv Sg h i a c) where
  f := fun {_} h' b => ih.f h' b
  coh := fun {_ _} h' h'' b b' r => ih.coh h' h'' b b' r

/-- Induction hypotheses at subtrees of the named codes, as induction hypotheses at the subtrees of `N`. -/
def hypsTo {q : K.P} {h : K.le q p} {i : (D.core.S q).El (D.core.resU h Sg.I)}
    {a : (D.core.S q).El (Sg.A.fam h i)} {c : WChildren D.core Sg (X.w lv Sg) h i a}
    (ih : WHyps D.core X.former lv Sg M h i a c) :
    WHyps C N.toWFormer lv (D.wsigFst Sg) (X.motive lv Sg M) h i a (X.childTo lv Sg h i a c) where
  f := fun {s} h' b => (C.S s).cast (M.congr (K.trans h' h) (Related.refl _)
    (Related.symm ((X.iso lv Sg).inv_to (K.trans h' h) _ (c.f h' b)))) (ih.f h' b)
  coh := fun {_ _} h' h'' b b' r => Related.trans (C.resEl_related h'' (Related.symm (Related.cast _ _)))
    (Related.trans (ih.coh h' h'' b b' r) (Related.cast _ _))

theorem hypsTo_related {q : K.P} {h : K.le q p} {i : (D.core.S q).El (D.core.resU h Sg.I)}
    {a : (D.core.S q).El (Sg.A.fam h i)} {c : WChildren D.core Sg (X.w lv Sg) h i a}
    (ih : WHyps D.core X.former lv Sg M h i a c) {s : K.P} (h' : K.le s q)
    (b : (D.core.S s).El (Sg.B (K.trans h' h) (resR D.core h h' i) (Sg.resA h h' i a))) :
    Related (C.S s) ((X.hypsTo lv Sg ih).f h' b) (ih.f h' b) :=
  Related.symm (Related.cast _ _)

/-- The node of the named codes at the subtrees of a node of `N` is the tree of that node. -/
theorem sup_childInv {q : K.P} (h : K.le q p) (i : (D.core.S q).El (D.core.resU h Sg.I))
    (a : (D.core.S q).El (Sg.A.fam h i)) (c : WChildren C (D.wsigFst Sg) (N.w lv (D.wsigFst Sg)) h i a) :
    Related (C.S q) (X.sup lv Sg h i a (X.childInv lv Sg h i a c))
      ((X.iso lv Sg).inv h i (N.sup lv (D.wsigFst Sg) h i a c)) :=
  (X.iso lv Sg).inv_rel h i i _ _ (Related.refl i)
    (N.toWFormer.sup_congr lv (D.wsigFst Sg) h i a _ i a c (Related.refl i) (Related.refl a)
      (fun {_} h'' b _ r => Related.trans ((X.iso lv Sg).to_inv (K.trans h'' h) _ (c.f h'' b)) (c.congr h'' r)))

/-- **The algebra over the trees of `N`** of an algebra over the trees of the named codes. -/
def alg (g : WAlg D.core X.former lv Sg M) : WAlg C N.toWFormer lv (D.wsigFst Sg) (X.motive lv Sg M) where
  f := fun {q} h i a c ih => (C.S q).cast (M.congr h (Related.refl i) (X.sup_childInv lv Sg h i a c))
    (g.f h i a (X.childInv lv Sg h i a c) (X.hypsInv lv Sg ih))
  coh := fun {_ _} h h' i a c ih i' a' c' ih' ri ra H =>
    Related.trans (C.resEl_related h' (Related.symm (Related.cast _ _)))
      (Related.trans (g.coh h h' i a (X.childInv lv Sg h i a c) (X.hypsInv lv Sg ih) i' a'
        (X.childInv lv Sg (K.trans h' h) i' a' c') (X.hypsInv lv Sg ih') ri ra
        (fun {_} h'' b b' r => ⟨(X.iso lv Sg).inv_rel (K.trans h'' (K.trans h' h)) _ _ _ _
          ((D.wsigFst Sg).src_congr (K.trans h'' (K.trans h' h)) (resR_of_res h h' h'' ri)
            ((D.wsigFst Sg).resA_of_res h h' h'' i a i' a' ra) r) (H h'' b b' r).1, (H h'' b b' r).2⟩))
        (Related.cast _ _))

theorem alg_related (g : WAlg D.core X.former lv Sg M) {q : K.P} (h : K.le q p)
    (i : (D.core.S q).El (D.core.resU h Sg.I)) (a : (D.core.S q).El (Sg.A.fam h i))
    (c : WChildren C (D.wsigFst Sg) (N.w lv (D.wsigFst Sg)) h i a)
    (ih : WHyps C N.toWFormer lv (D.wsigFst Sg) (X.motive lv Sg M) h i a c) :
    Related (C.S q) ((X.alg lv Sg g).f h i a c ih)
      (g.f h i a (X.childInv lv Sg h i a c) (X.hypsInv lv Sg ih)) :=
  Related.symm (Related.cast _ _)

/-- Algebras that restrict to each other have algebras over the trees of `N` that restrict to each other. -/
theorem alg_along {q : K.P} (h : K.le q p) {Sg₁ : WSig D.core q ℓI ℓA ℓB} (hS : WSig.Along h Sg Sg₁)
    {M₁ : KripkeMotive D.core (X.w lv Sg₁) ℓ'} {g : WAlg D.core X.former lv Sg M}
    {g₁ : WAlg D.core X.former lv Sg₁ M₁} (hg : AlgAlong D.core X.former h lv g g₁) :
    AlgAlong C N.toWFormer h lv (X.alg lv Sg g) (X.alg lv Sg₁ g₁) :=
  fun {_} h' i a c ih i₁ a₁ c₁ ih₁ ri ra H =>
    Related.trans (X.alg_related lv Sg g (K.trans h' h) i a c ih)
      (Related.trans (hg h' i a (X.childInv lv Sg (K.trans h' h) i a c) (X.hypsInv lv Sg ih) i₁ a₁
        (X.childInv lv Sg₁ h' i₁ a₁ c₁) (X.hypsInv lv Sg₁ ih₁) ri ra
        (fun {_} h'' b b₁ r => ⟨(X.iso_along h lv hS).inv (K.trans h'' h') _ _ _ _
          (hS.2.2.2 (K.trans h'' h') _ _ b _ _ b₁ (resR_hrel (K.trans h' h) h' h'' ri)
            (WSig.resA_hrel Sg Sg₁ (K.trans h' h) h' h'' ra) r) (H h'' b b₁ r).1, (H h'' b b₁ r).2⟩))
        (Related.symm (X.alg_related lv Sg₁ g₁ h' i₁ a₁ c₁ ih₁)))

/-! ### The recursor -/

/-- **The recursor of the named codes**: the recursor of `N` at the tree of `N`, along the isomorphism. -/
def elim (M : KripkeMotive D.core (X.w lv Sg) ℓ') (g : WAlg D.core X.former lv Sg M) {q : K.P} (h : K.le q p)
    (i : (D.core.S q).El (D.core.resU h Sg.I)) (x : (D.core.S q).El ((X.w lv Sg).fam h i)) :
    (D.core.S q).El (M.M h i x) :=
  (C.S q).cast (M.congr h (Related.refl i) ((X.iso lv Sg).inv_to h i x))
    (N.elim lv (D.wsigFst Sg) (X.motive lv Sg M) (X.alg lv Sg g) h i ((X.iso lv Sg).to h i x))

theorem elim_related (g : WAlg D.core X.former lv Sg M) {q : K.P} (h : K.le q p)
    (i : (D.core.S q).El (D.core.resU h Sg.I)) (x : (D.core.S q).El ((X.w lv Sg).fam h i)) :
    Related (C.S q) (X.elim lv Sg M g h i x)
      (N.elim lv (D.wsigFst Sg) (X.motive lv Sg M) (X.alg lv Sg g) h i ((X.iso lv Sg).to h i x)) :=
  Related.symm (Related.cast _ _)

theorem elim_res (g : WAlg D.core X.former lv Sg M) {q s : K.P} (h : K.le q p) (h' : K.le s q)
    (i : (D.core.S q).El (D.core.resU h Sg.I)) (x : (D.core.S q).El ((X.w lv Sg).fam h i))
    (i' : (D.core.S s).El (D.core.resU (K.trans h' h) Sg.I))
    (x' : (D.core.S s).El ((X.w lv Sg).fam (K.trans h' h) i'))
    (ri : Related (D.core.S s) (D.core.resEl h' i) i') (rx : Related (D.core.S s) (D.core.resEl h' x) x') :
    Related (D.core.S s) (D.core.resEl h' (X.elim lv Sg M g h i x)) (X.elim lv Sg M g (K.trans h' h) i' x') :=
  (D.related_iff _ _).mpr (Related.trans (C.resEl_related h' (X.elim_related lv Sg g h i x))
    (Related.trans (N.elim_res lv (D.wsigFst Sg) (X.motive lv Sg M) (X.alg lv Sg g) h h' i _ i' _ ri
        ((X.iso lv Sg).to_res h h' i x i' x' ri rx))
      (Related.symm (X.elim_related lv Sg g (K.trans h' h) i' x'))))

theorem elim_along {q : K.P} (h : K.le q p) {Sg₁ : WSig D.core q ℓI ℓA ℓB} (hS : WSig.Along h Sg Sg₁)
    {M₁ : KripkeMotive D.core (X.w lv Sg₁) ℓ'} {g : WAlg D.core X.former lv Sg M}
    {g₁ : WAlg D.core X.former lv Sg₁ M₁} (hM : MotiveAlong D.core h M M₁)
    (hg : AlgAlong D.core X.former h lv g g₁) {s : K.P} (h' : K.le s q)
    (i : (D.core.S s).El (D.core.resU (K.trans h' h) Sg.I))
    (x : (D.core.S s).El ((X.w lv Sg).fam (K.trans h' h) i)) (i₁ : (D.core.S s).El (D.core.resU h' Sg₁.I))
    (x₁ : (D.core.S s).El ((X.w lv Sg₁).fam h' i₁)) (ri : Related (D.core.S s) i i₁)
    (rx : Related (D.core.S s) x x₁) :
    Related (D.core.S s) (X.elim lv Sg M g (K.trans h' h) i x) (X.elim lv Sg₁ M₁ g₁ h' i₁ x₁) :=
  (D.related_iff _ _).mpr (Related.trans (X.elim_related lv Sg g (K.trans h' h) i x)
    (Related.trans (N.elim_along h lv (D.wsigFst_along h hS) (X.motive_along lv Sg h hS hM)
        (X.alg_along lv Sg h hS hg) h' i _ i₁ _ ri ((X.iso_along h lv hS).to h' i x i₁ x₁ ri rx))
      (Related.symm (X.elim_related lv Sg₁ g₁ h' i₁ x₁))))

/-- The recursor of `N` at the tree of a node of the named codes is the algebra of `N` at its subtrees. -/
theorem elim_sup_N (g : WAlg D.core X.former lv Sg M) {q : K.P} (h : K.le q p)
    (i : (D.core.S q).El (D.core.resU h Sg.I)) (a : (D.core.S q).El (Sg.A.fam h i))
    (c : WChildren D.core Sg (X.w lv Sg) h i a) (ih : WHyps D.core X.former lv Sg M h i a c)
    (H : ∀ {s : K.P} (h' : K.le s q)
      (b : (D.core.S s).El (Sg.B (K.trans h' h) (resR D.core h h' i) (Sg.resA h h' i a))),
      (D.core.S s).Eqv _ (ih.f h' b)
        (X.elim lv Sg M g (K.trans h' h) (Sg.src (K.trans h' h) (resR D.core h h' i) (Sg.resA h h' i a) b)
          (c.f h' b))) :
    Related (C.S q) (N.elim lv (D.wsigFst Sg) (X.motive lv Sg M) (X.alg lv Sg g) h i
        ((X.iso lv Sg).to h i (X.sup lv Sg h i a c)))
      ((X.alg lv Sg g).f h i a (X.childTo lv Sg h i a c) (X.hypsTo lv Sg ih)) :=
  Related.trans
    (N.elim_congr lv (D.wsigFst Sg) (X.motive lv Sg M) (X.alg lv Sg g) h i _ i _ (Related.refl i)
      ((X.iso lv Sg).to_inv h i (N.sup lv (D.wsigFst Sg) h i a (X.childTo lv Sg h i a c))))
    (Related.of_eqv (N.elim_sup lv (D.wsigFst Sg) (X.motive lv Sg M) (X.alg lv Sg g) h i a
      (X.childTo lv Sg h i a c) (X.hypsTo lv Sg ih) (fun {_} h' b => Related.eqv
        (Related.trans (X.hypsTo_related lv Sg ih h' b) (Related.trans (Related.of_eqv (H h' b))
          (X.elim_related lv Sg g (K.trans h' h) _ (c.f h' b)))))))

/-- The algebra at the subtrees carried to `N` and back is the algebra at the subtrees. -/
theorem alg_childTo (g : WAlg D.core X.former lv Sg M) {q : K.P} (h : K.le q p)
    (i : (D.core.S q).El (D.core.resU h Sg.I)) (a : (D.core.S q).El (Sg.A.fam h i))
    (c : WChildren D.core Sg (X.w lv Sg) h i a) (ih : WHyps D.core X.former lv Sg M h i a c) :
    Related (C.S q) ((X.alg lv Sg g).f h i a (X.childTo lv Sg h i a c) (X.hypsTo lv Sg ih)) (g.f h i a c ih) :=
  Related.trans (X.alg_related lv Sg g h i a (X.childTo lv Sg h i a c) (X.hypsTo lv Sg ih))
    (g.congr h i a _ (X.hypsInv lv Sg (X.hypsTo lv Sg ih)) i a c ih (Related.refl i) (Related.refl a)
      (fun {_} h'' b _ r => ⟨(D.related_iff _ _).mpr
          (Related.trans ((X.iso lv Sg).inv_to (K.trans h'' h) _ (c.f h'' b)) (c.congr h'' r)),
        (D.related_iff _ _).mpr (Related.trans (X.hypsTo_related lv Sg ih h'' b) (ih.congr h'' r))⟩))

theorem elim_sup (g : WAlg D.core X.former lv Sg M) {q : K.P} (h : K.le q p)
    (i : (D.core.S q).El (D.core.resU h Sg.I)) (a : (D.core.S q).El (Sg.A.fam h i))
    (c : WChildren D.core Sg (X.w lv Sg) h i a) (ih : WHyps D.core X.former lv Sg M h i a c)
    (H : ∀ {s : K.P} (h' : K.le s q)
      (b : (D.core.S s).El (Sg.B (K.trans h' h) (resR D.core h h' i) (Sg.resA h h' i a))),
      (D.core.S s).Eqv _ (ih.f h' b)
        (X.elim lv Sg M g (K.trans h' h) (Sg.src (K.trans h' h) (resR D.core h h' i) (Sg.resA h h' i a) b)
          (c.f h' b))) :
    (D.core.S q).Eqv _ (X.elim lv Sg M g h i (X.sup lv Sg h i a c)) (g.f h i a c ih) :=
  Related.eqv (S := C.S q) (Related.trans (X.elim_related lv Sg g h i (X.sup lv Sg h i a c))
    (Related.trans (X.elim_sup_N lv Sg g h i a c ih H) (X.alg_childTo lv Sg g h i a c ih)))

end Elim

/-- **The indexed W-types of the named codes**: the former `w`, with the node and the recursor of the core carried
along the isomorphism. -/
def full : FullW D.core where
  toWFormer := X.former
  elim := fun {_ _ _ _ _ _} lv Sg M g {_} h i x => X.elim lv Sg M g h i x
  elim_res := fun {_ _ _ _ _ _} lv Sg _ g {_ _} h h' i x i' x' ri rx => X.elim_res lv Sg g h h' i x i' x' ri rx
  elim_sup := fun {_ _ _ _ _ _} lv Sg _ g {_} h i a c ih H => X.elim_sup lv Sg g h i a c ih H
  elim_along := fun {_ _} h {_ _ _ _ _} lv {_ _ _ _ _ _} hS hM hg {_} h' i x i₁ x₁ ri rx =>
    X.elim_along lv _ h hS hM hg h' i x i₁ x₁ ri rx

/-- The former of the indexed W-types of the named codes is the given one. -/
theorem full_w {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (Sg : WSig D.core p ℓI ℓA ℓB) :
    X.full.w lv Sg = X.w lv Sg :=
  rfl

end WCmp

end SheafModel
