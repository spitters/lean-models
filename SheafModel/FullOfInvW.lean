/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullFormers

/-!
# The recursor of indexed W-types from the inversion of the trees

A former of indexed W-types (`WFormer`) with an inversion of its trees (`WInv`: the shape and the subtrees of a
tree, natural along restriction, and every tree well-founded) has the recursor into every level (`FullW`).

* `WGraph F I g h i x v`: the element `v` is a value of the recursor with algebra `g` at the tree `x`: it is
  related to the algebra at the shape and the subtrees of `x` and at induction hypotheses whose values are values
  of the recursor at the subtrees.
* The values at a tree and at a tree related to its restriction are related (`WGraph.nat`), so the graph is
  functional up to the relations (`WGraph.unique`). The values for two algebras related along an arrow of stages
  are related (`WGraph.along`).
* `wVal`: a value of the recursor, by recursion on the proof that the tree is well-founded (`WAcc`). The
  induction hypotheses are coherent by `WGraph.nat`.
* `fullWOf F I`: the `FullW` of the former `F`.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-! ## Restrictions along composites -/

/-- The restriction along a composite is the restriction of every element related to the restriction. -/
theorem resEl_comp_related {q s t : K.P} (h' : K.le s q) (h'' : K.le t s) {ℓ : Nat} {A : (C.S q).U ℓ}
    {A' : (C.S s).U ℓ} {x : (C.S q).El A} {x' : (C.S s).El A'} (r : Related (C.S s) (C.resEl h' x) x') :
    Related (C.S t) (C.resEl (K.trans h'' h') x) (C.resEl h'' x') :=
  Related.trans (Related.symm (C.resEl_trans_related h' h'' x)) (C.resEl_related h'' r)

/-- The restriction of an index along a composite is the restriction of an index related to its restriction. -/
theorem resR_of_res {p q s t : K.P} (h : K.le q p) (h' : K.le s q) (h'' : K.le t s) {ℓ : Nat} {A : (C.S p).U ℓ}
    {x : (C.S q).El (C.resU h A)} {x' : (C.S s).El (C.resU (K.trans h' h) A)}
    (r : Related (C.S s) (C.resEl h' x) x') :
    Related (C.S t) (resR C h (K.trans h'' h') x) (resR C (K.trans h' h) h'' x') :=
  Related.trans (Related.symm (Related.cast _ _)) (Related.trans (resEl_comp_related h' h'' r) (Related.cast _ _))

namespace WSig

variable {p : K.P} {ℓI ℓA ℓB : Nat} (D : WSig C p ℓI ℓA ℓB)

/-- The restricted shape is related to the restriction of the shape. -/
theorem resA_related {q s : K.P} (h : K.le q p) (h' : K.le s q) (i : (C.S q).El (C.resU h D.I))
    (a : (C.S q).El (D.A.fam h i)) : Related (C.S s) (D.resA h h' i a) (C.resEl h' a) :=
  Related.symm (Related.cast (D.A.nat h h' i) (C.resEl h' a))

/-- The restriction of a restricted shape is the shape restricted along the composite. -/
theorem resA_res {q s t : K.P} (h : K.le q p) (h' : K.le s q) (h'' : K.le t s) (i : (C.S q).El (C.resU h D.I))
    (a : (C.S q).El (D.A.fam h i)) :
    Related (C.S t) (C.resEl h'' (D.resA h h' i a)) (D.resA h (K.trans h'' h') i a) :=
  Related.trans (C.resEl_related h'' (D.resA_related h h' i a))
    (Related.trans (C.resEl_trans_related h' h'' a) (Related.symm (D.resA_related h (K.trans h'' h') i a)))

/-- The restriction of a shape along a composite is the restriction of a shape related to its restriction. -/
theorem resA_of_res {q s t : K.P} (h : K.le q p) (h' : K.le s q) (h'' : K.le t s)
    (i : (C.S q).El (C.resU h D.I)) (a : (C.S q).El (D.A.fam h i))
    (i' : (C.S s).El (C.resU (K.trans h' h) D.I)) (a' : (C.S s).El (D.A.fam (K.trans h' h) i'))
    (r : Related (C.S s) (C.resEl h' a) a') :
    Related (C.S t) (D.resA h (K.trans h'' h') i a) (D.resA (K.trans h' h) h'' i' a') :=
  Related.trans (D.resA_related h (K.trans h'' h') i a)
    (Related.trans (resEl_comp_related h' h'' r) (Related.symm (D.resA_related (K.trans h' h) h'' i' a')))

/-- The restrictions of related shapes of one stage are related. -/
theorem resA_congr {q s : K.P} (h : K.le q p) (h' : K.le s q) {i i' : (C.S q).El (C.resU h D.I)}
    {a : (C.S q).El (D.A.fam h i)} {a' : (C.S q).El (D.A.fam h i')} (r : Related (C.S q) a a') :
    Related (C.S s) (D.resA h h' i a) (D.resA h h' i' a') :=
  Related.trans (D.resA_related h h' i a)
    (Related.trans (C.resEl_related h' r) (Related.symm (D.resA_related h h' i' a')))

/-- The indices of the subtrees at related positions of related shapes of one stage are related. -/
theorem src_congr {q : K.P} (h : K.le q p) {i i' : (C.S q).El (C.resU h D.I)} {a : (C.S q).El (D.A.fam h i)}
    {a' : (C.S q).El (D.A.fam h i')} {b : (C.S q).El (D.B h i a)} {b' : (C.S q).El (D.B h i' a')}
    (ri : Related (C.S q) i i') (ra : Related (C.S q) a a') (rb : Related (C.S q) b b') :
    Related (C.S q) (D.src h i a b) (D.src h i' a' b') :=
  Related.trans (Related.symm (C.resEl_refl_related _))
    (D.src_coh h (K.refl q) i a b i' a' b' (Related.trans (C.resEl_refl_related i) ri)
      (Related.trans (C.resEl_refl_related a) ra) (Related.trans (C.resEl_refl_related b) rb))

end WSig

/-- A motive has equal codes at related elements of one stage. -/
theorem KripkeMotive.congr {p : K.P} {ℓ ℓ₀ ℓ' : Nat} {A : (C.S p).U ℓ} {F : KripkeFamily C A ℓ₀}
    (M : KripkeMotive C F ℓ') {q : K.P} (h : K.le q p) {i i' : (C.S q).El (C.resU h A)}
    {x : (C.S q).El (F.fam h i)} {x' : (C.S q).El (F.fam h i')} (ri : Related (C.S q) i i')
    (rx : Related (C.S q) x x') : (C.S q).CodeEq (M.M h i x) (M.M h i' x') :=
  (C.S q).codeEq_equiv ℓ' |>.trans ((C.S q).codeEq_equiv ℓ' |>.symm (C.resU_refl _))
    (M.coh h (K.refl q) i x i' x' (Related.trans (C.resEl_refl_related i) ri)
      (Related.trans (C.resEl_refl_related x) rx))

/-! ## The recursor -/

section Recursor

variable (F : WFormer C) (I : WInv C F) {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} {lv : WLevel ℓI ℓA ℓB ℓW}
  {D : WSig C p ℓI ℓA ℓB} {M : KripkeMotive C (F.w lv D) ℓ'} (g : WAlg C F lv D M)

/-- **The graph of the recursor of the trees**: a value at a tree is related to the algebra at the shape and the
subtrees of the tree, at induction hypotheses whose values are values at the subtrees. -/
inductive WGraph : ∀ {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h D.I))
    (x : (C.S q).El ((F.w lv D).fam h i)), (C.S q).El (M.M h i x) → Prop where
  | intro {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((F.w lv D).fam h i))
      (ih : WHyps C F lv D M h i (I.shape lv D h i x) (I.children lv D h i x)) (v : (C.S q).El (M.M h i x)) :
      (∀ {s : K.P} (h' : K.le s q)
        (b : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i (I.shape lv D h i x)))),
        WGraph (K.trans h' h) (D.src (K.trans h' h) (resR C h h' i) (D.resA h h' i (I.shape lv D h i x)) b)
          ((I.children lv D h i x).f h' b) (ih.f h' b)) →
      Related (C.S q) v (g.f h i (I.shape lv D h i x) (I.children lv D h i x) ih) → WGraph h i x v

variable {F I g}

/-- The values of the recursor at a tree and at a tree related to its restriction are related. -/
theorem WGraph.nat {q : K.P} {h : K.le q p} {i : (C.S q).El (C.resU h D.I)}
    {x : (C.S q).El ((F.w lv D).fam h i)} {v : (C.S q).El (M.M h i x)} (H : WGraph F I g h i x v) :
    ∀ {s : K.P} (h' : K.le s q) (k : K.le s p) (i' : (C.S s).El (C.resU k D.I))
      (x' : (C.S s).El ((F.w lv D).fam k i')) (v' : (C.S s).El (M.M k i' x')), WGraph F I g k i' x' v' →
      Related (C.S s) (C.resEl h' i) i' → Related (C.S s) (C.resEl h' x) x' →
      Related (C.S s) (C.resEl h' v) v' := by
  induction H with
  | intro h i x ih v _ rv IH =>
    intro s h' k i' x' v' H' ri rx
    cases H' with
    | intro _ _ _ ih' _ hih' rv' =>
      have R := I.res lv D h h' i x i' x' ri rx
      refine Related.trans (C.resEl_related h' rv) (Related.trans
        (g.coh h h' i _ _ ih i' _ _ ih' ri R.1 (fun {t} h'' b b' rb => ⟨R.2 h'' b b' rb, ?_⟩))
        (Related.symm rv'))
      exact Related.trans (Related.symm (C.resEl_refl_related _))
        (IH (K.trans h'' h') b (K.refl t) _ _ _ _ (hih' h'' b')
          (Related.trans (C.resEl_refl_related _)
            (D.src_congr _ (resR_of_res h h' h'' ri) (D.resA_of_res h h' h'' i _ i' _ R.1) rb))
          (Related.trans (C.resEl_refl_related _) (R.2 h'' b b' rb)))

/-- Two values of the recursor at related trees of one stage are related. -/
theorem WGraph.unique {q : K.P} {h : K.le q p} {i i' : (C.S q).El (C.resU h D.I)}
    {x : (C.S q).El ((F.w lv D).fam h i)} {x' : (C.S q).El ((F.w lv D).fam h i')}
    {v : (C.S q).El (M.M h i x)} {v' : (C.S q).El (M.M h i' x')} (H : WGraph F I g h i x v)
    (H' : WGraph F I g h i' x' v') (ri : Related (C.S q) i i') (rx : Related (C.S q) x x') :
    Related (C.S q) v v' :=
  Related.trans (Related.symm (C.resEl_refl_related v))
    (H.nat (K.refl q) h i' x' v' H' (Related.trans (C.resEl_refl_related i) ri)
      (Related.trans (C.resEl_refl_related x) rx))

/-- A value of the recursor at a node is related to the algebra at induction hypotheses that are related to the
values of the recursor. -/
theorem WGraph.step {q : K.P} {h : K.le q p} {i : (C.S q).El (C.resU h D.I)} {a : (C.S q).El (D.A.fam h i)}
    {c : WChildren C D (F.w lv D) h i a} {v : (C.S q).El (M.M h i (F.sup lv D h i a c))}
    (H : WGraph F I g h i (F.sup lv D h i a c) v) (ih : WHyps C F lv D M h i a c)
    (hih : ∀ {s : K.P} (h' : K.le s q)
      (b : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i a))),
      ∃ u : (C.S s).El (M.M (K.trans h' h) (D.src (K.trans h' h) (resR C h h' i) (D.resA h h' i a) b)
        (c.f h' b)),
        WGraph F I g (K.trans h' h) (D.src (K.trans h' h) (resR C h h' i) (D.resA h h' i a) b) (c.f h' b) u ∧
        Related (C.S s) (ih.f h' b) u) :
    Related (C.S q) v (g.f h i a c ih) := by
  cases H with
  | intro _ _ _ ih₀ _ hih₀ rv =>
    have ra := Related.of_eqv (I.shape_sup lv D h i a c)
    refine Related.trans rv (Related.trans (Related.symm (C.resEl_refl_related _))
      (g.coh h (K.refl q) i _ _ ih₀ i a c ih (C.resEl_refl_related i)
        (Related.trans (C.resEl_refl_related _) ra) (fun {t} h'' b b' rb => ?_)))
    have rc := I.children_sup lv D h i a c h'' b b' rb
    exact (hih h'' b').elim fun u hu => ⟨rc, Related.trans
      (WGraph.unique (hih₀ h'' b) hu.1 (D.src_congr _ (Related.refl _) (D.resA_congr h h'' ra) rb) rc)
      (Related.symm hu.2)⟩

variable (F I g)

/-- The values of the recursor at a tree. -/
def WVal {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((F.w lv D).fam h i)) :
    Type w :=
  {v : (C.S q).El (M.M h i x) // WGraph F I g h i x v}

/-- The induction hypotheses from values of the recursor at the subtrees. -/
def wHypsOf {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((F.w lv D).fam h i))
    (IH : ∀ {s : K.P} (h' : K.le s q)
      (b : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i (I.shape lv D h i x)))),
      WVal F I g (K.trans h' h)
        (D.src (K.trans h' h) (resR C h h' i) (D.resA h h' i (I.shape lv D h i x)) b)
        ((I.children lv D h i x).f h' b)) :
    WHyps C F lv D M h i (I.shape lv D h i x) (I.children lv D h i x) where
  f := fun h' b => (IH h' b).1
  coh := fun h' h'' b b' rb =>
    (IH h' b).2.nat h'' _ _ _ _ (IH (K.trans h'' h') b').2
      (D.src_coh (K.trans h' h) h'' _ _ b _ _ b' (resEl_resR C h h' h'' i) (D.resA_res h h' h'' i _) rb)
      ((I.children lv D h i x).coh h' h'' b b' rb)

/-- **The recursor of the trees**, by recursion on the proof that the tree is well-founded. -/
noncomputable def wVal {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h D.I))
    (x : (C.S q).El ((F.w lv D).fam h i)) (a : WAcc C I.toWInvData lv D h i x) : WVal F I g h i x :=
  WAcc.rec (motive := fun {_} h i x _ => WVal F I g h i x)
    (fun h i x _ IH =>
      ⟨(C.S _).cast (M.congr h (Related.refl i) (Related.symm (Related.of_eqv (I.spec lv D h i x))))
          (g.f h i _ _ (wHypsOf F I g h i x IH)),
        WGraph.intro h i x (wHypsOf F I g h i x IH) _ (fun h' b => (IH h' b).2)
          (Related.symm (Related.cast _ _))⟩) a

end Recursor

/-- The values of the recursors with two algebras related along an arrow of stages, at related trees, are
related. -/
theorem WGraph.along {F : WFormer C} {I : WInv C F} {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB ℓW ℓ' : Nat}
    {lv : WLevel ℓI ℓA ℓB ℓW} {D : WSig C p ℓI ℓA ℓB} {D₁ : WSig C q ℓI ℓA ℓB}
    {M : KripkeMotive C (F.w lv D) ℓ'} {M₁ : KripkeMotive C (F.w lv D₁) ℓ'} {g : WAlg C F lv D M}
    {g₁ : WAlg C F lv D₁ M₁} (hD : WSig.Along h D D₁) (hg : AlgAlong C F h lv g g₁) {s : K.P} {k : K.le s p}
    {i : (C.S s).El (C.resU k D.I)} {x : (C.S s).El ((F.w lv D).fam k i)} {v : (C.S s).El (M.M k i x)}
    (H : WGraph F I g k i x v) :
    ∀ (h' : K.le s q) (i₁ : (C.S s).El (C.resU h' D₁.I)) (x₁ : (C.S s).El ((F.w lv D₁).fam h' i₁))
      (v₁ : (C.S s).El (M₁.M h' i₁ x₁)), WGraph F I g₁ h' i₁ x₁ v₁ → Related (C.S s) i i₁ →
      Related (C.S s) x x₁ → Related (C.S s) v v₁ := by
  induction H with
  | intro k i x ih v _ rv IH =>
    intro h' i₁ x₁ v₁ H₁ ri rx
    cases H₁ with
    | intro _ _ _ ih₁ _ hih₁ rv₁ =>
      have R := I.along h lv hD h' i x i₁ x₁ ri rx
      refine Related.trans rv (Related.trans
        (hg h' i _ _ ih i₁ _ _ ih₁ ri R.1 (fun {t} h'' b b₁ rb => ⟨R.2 h'' b b₁ rb, ?_⟩)) (Related.symm rv₁))
      exact IH h'' b (K.trans h'' h') _ _ _ (hih₁ h'' b₁)
        (hD.2.2.2 (K.trans h'' h') _ _ b _ _ b₁ (resR_congr C h'' ri)
          (Related.trans (D.resA_related _ h'' i _)
            (Related.trans (C.resEl_related h'' R.1) (Related.symm (D₁.resA_related h' h'' i₁ _)))) rb)
        (R.2 h'' b b₁ rb)

/-- **The recursor of the trees into every level**, for a former of indexed W-types with an inversion of its
trees. -/
noncomputable def fullWOf {C : KripkeCore.{v, w} K} (F : WFormer C) (I : WInv C F) : FullW C where
  toWFormer := F
  elim := fun {_ _ _ _ _ _} lv D _ g {_} h i x => (wVal F I g h i x (I.wf lv D h i x)).1
  elim_res := fun {_ _ _ _ _ _} lv D _ g {_ _} h h' i x i' x' ri rx =>
    (wVal F I g h i x (I.wf lv D h i x)).2.nat h' _ i' x' _
      (wVal F I g (K.trans h' h) i' x' (I.wf lv D (K.trans h' h) i' x')).2 ri rx
  elim_sup := fun {_ _ _ _ _ _} lv D _ g {_} h i a c ih hih =>
    Related.eqv ((wVal F I g h i _ (I.wf lv D h i (F.sup lv D h i a c))).2.step ih (fun h' b =>
      ⟨_, (wVal F I g _ _ _ (I.wf lv D _ _ (c.f h' b))).2, Related.of_eqv (hih h' b)⟩))
  elim_along := fun {_ _} h {_ _ _ _ _} lv {D D₁ _ _ g g₁} hD _ hg {_} h' i x i₁ x₁ ri rx =>
    WGraph.along h hD hg (wVal F I g (K.trans h' h) i x (I.wf lv D (K.trans h' h) i x)).2 h' i₁ x₁ _
      (wVal F I g₁ h' i₁ x₁ (I.wf lv D₁ h' i₁ x₁)).2 ri rx

end SheafModel
