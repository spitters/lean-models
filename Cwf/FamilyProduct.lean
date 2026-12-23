/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Model
import Cwf.Formers
import Cwf.Quot
import Cwf.ModelHom

/-!
# The product of a family of models

For a family of categories `C : I → Cat` and a family of models `M i : Model (C i)`, `familyModel M`
is a model in the product category `familyCat C`: contexts, types and terms are families indexed by
`I`, and every former is computed at each index. When every `C i` is the category of sets, the
product category is the topos `Set^I` (Johnstone, *Sketches of an Elephant*).

The classifier is the only former that needs an argument: a subsingleton of the product is a family
of subsingletons (`isSubsingleton_familyCwF`). A type is a subsingleton when its two generic terms
over the two-variable context are equal (`isSubsingleton_iff_generic`), and the product computes this
equation at each index. No decidable equality on `I` is used.
-/

namespace Cwf

open Cat

universe uI u v w

namespace Cat

/-- **The product of a family of categories**: families of objects and families of morphisms. -/
@[reducible] def familyCat {I : Type uI} (C : I → Cat.{u, v}) : Cat.{max uI u, max uI v} where
  Obj := ∀ i, (C i).Obj
  Hom X Y := ∀ i, (C i).Hom (X i) (Y i)
  id X := fun i => (C i).id (X i)
  comp f g := fun i => (C i).comp (f i) (g i)
  id_comp f := funext fun i => (C i).id_comp (f i)
  comp_id f := funext fun i => (C i).comp_id (f i)
  assoc f g h := funext fun i => (C i).assoc (f i) (g i) (h i)

end Cat

namespace CwF

/-! ## Subsingletons through the generic pair -/

section Generic

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C)

theorem tp_subTm_p_wkSelf_q {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    M.tp (M.subTm (M.p (M.wkSelf A)) (M.q A)) =
      M.subTy (C.comp (M.p (M.wkSelf A)) (M.p A)) A := by
  rw [M.tp_subTm, M.tp_q, M.subTy_comp]

/-- **A type is a subsingleton iff its two generic terms over `ext2 Γ A` are equal** (the display
map is a monomorphism iff its kernel pair is trivial). -/
theorem isSubsingleton_iff_generic {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    M.IsSubsingleton A ↔ M.subTm (M.p (M.wkSelf A)) (M.q A) = M.q (M.wkSelf A) := by
  constructor
  · intro h
    refine h (C.comp (M.p (M.wkSelf A)) (M.p A)) _ _ (M.tp_subTm_p_wkSelf_q A) ?_
    rw [M.tp_q, wkSelf, ← M.subTy_comp]
  · intro h Δ σ s t hs ht
    have ht' : M.tp t = M.subTy (M.pair σ s hs) (M.wkSelf A) := by
      rw [ht, wkSelf, ← M.subTy_comp, M.p_pair]
    have e1 : M.subTm (M.pair (M.pair σ s hs) t ht') (M.subTm (M.p (M.wkSelf A)) (M.q A)) = s := by
      rw [← M.subTm_comp, M.p_pair, M.q_pair]
    have e2 : M.subTm (M.pair (M.pair σ s hs) t ht') (M.q (M.wkSelf A)) = t := M.q_pair _ _ _
    exact e1.symm.trans ((congrArg (M.subTm (M.pair (M.pair σ s hs) t ht')) h).trans e2)

end Generic

/-! ## The product of a family of natural models -/

variable {I : Type uI} {C : I → Cat.{u, v}}

/-- **The product of a family of natural models**, over the product category. -/
@[reducible] def familyCwF (M : ∀ i, CwF.{u, v, w} (C i)) :
    CwF.{max uI u, max uI v, max uI w} (familyCat C) where
  one := fun i => (M i).one
  bang X := fun i => (M i).bang (X i)
  bang_unique f := funext fun i => (M i).bang_unique (f i)
  Ty ℓ Γ := ∀ i, (M i).Ty ℓ (Γ i)
  subTy σ A := fun i => (M i).subTy (σ i) (A i)
  subTy_id A := funext fun i => (M i).subTy_id (A i)
  subTy_comp σ τ A := funext fun i => (M i).subTy_comp (σ i) (τ i) (A i)
  Tm ℓ Γ := ∀ i, (M i).Tm ℓ (Γ i)
  subTm σ t := fun i => (M i).subTm (σ i) (t i)
  subTm_id t := funext fun i => (M i).subTm_id (t i)
  subTm_comp σ τ t := funext fun i => (M i).subTm_comp (σ i) (τ i) (t i)
  tp t := fun i => (M i).tp (t i)
  tp_subTm σ t := funext fun i => (M i).tp_subTm (σ i) (t i)
  ext Γ A := fun i => (M i).ext (Γ i) (A i)
  p A := fun i => (M i).p (A i)
  q A := fun i => (M i).q (A i)
  tp_q A := funext fun i => (M i).tp_q (A i)
  pair σ a h := fun i => (M i).pair (σ i) (a i) (congrFun h i)
  p_pair σ a h := funext fun i => (M i).p_pair (σ i) (a i) (congrFun h i)
  q_pair σ a h := funext fun i => (M i).q_pair (σ i) (a i) (congrFun h i)
  hom_ext τ τ' h1 h2 := funext fun i => (M i).hom_ext (τ i) (τ' i) (congrFun h1 i) (congrFun h2 i)

variable {M : ∀ i, CwF.{u, v, w} (C i)}

/-- **A subsingleton of the product is a family of subsingletons**, through the generic pair
(`isSubsingleton_iff_generic`), which the product computes componentwise. -/
theorem isSubsingleton_familyCwF {ℓ : Nat} {Γ : (familyCat C).Obj} {A : (familyCwF M).Ty ℓ Γ}
    (h : (familyCwF M).IsSubsingleton A) (i : I) : (M i).IsSubsingleton (A i) :=
  ((M i).isSubsingleton_iff_generic (A i)).mpr
    (congrFun (((familyCwF M).isSubsingleton_iff_generic A).mp h) i)

end CwF

namespace Model

variable {I : Type uI} {C : I → Cat.{u, v}}

/-- **The product of a family of `Model`s**: every former componentwise. -/
@[reducible] def familyModel (M : ∀ i, Model.{u, v, w} (C i)) :
    Model.{max uI u, max uI v, max uI w} (familyCat C) where
  toCwF := CwF.familyCwF fun i => (M i).toCwF
  univ :=
    { U := fun ℓ Γ i => (M i).univ.U ℓ (Γ i)
      subTy_U := fun ℓ {_ _} σ => funext fun i => (M i).univ.subTy_U ℓ (σ i)
      code := fun A i => (M i).univ.code (A i)
      tp_code := fun A => funext fun i => (M i).univ.tp_code (A i)
      subTm_code := fun σ A => funext fun i => (M i).univ.subTm_code (σ i) (A i)
      el := fun a h i => (M i).univ.el (a i) (congrFun h i)
      el_code := fun A _ => funext fun i => (M i).univ.el_code (A i) _
      code_el := fun a _ => funext fun i => (M i).univ.code_el (a i) _ }
  omega :=
    { prop_irrel := fun s t h => funext fun i => (M i).omega.prop_irrel (s i) (t i) (congrFun h i)
      NoContent := fun A => ∀ i, (M i).omega.NoContent (A i)
      noContent_subTy := fun σ A h i => (M i).omega.noContent_subTy (σ i) (A i) (h i)
      noContent_prop := fun P i => (M i).omega.noContent_prop (P i)
      classify := fun A h hI i => (M i).omega.classify (A i) (CwF.isSubsingleton_familyCwF h i) (hI i)
      classifyIn := fun A h hI i =>
        (M i).omega.classifyIn (A i) (CwF.isSubsingleton_familyCwF h i) (hI i)
      tp_classifyIn := fun A _ _ => funext fun i => (M i).omega.tp_classifyIn (A i) _ _
      classifyOut := fun A h hI i =>
        (M i).omega.classifyOut (A i) (CwF.isSubsingleton_familyCwF h i) (hI i)
      tp_classifyOut := fun A _ _ => funext fun i => (M i).omega.tp_classifyOut (A i) _ _
      prop_ext := fun P Q f g hf hg => funext fun i =>
        (M i).omega.prop_ext (P i) (Q i) (f i) (g i) (congrFun hf i) (congrFun hg i) }
  pi :=
    { Pi := fun A B i => (M i).pi.Pi (A i) (B i)
      subTy_Pi := fun σ A B => funext fun i => (M i).pi.subTy_Pi (σ i) (A i) (B i)
      lam := fun A b i => (M i).pi.lam (A i) (b i)
      tp_lam := fun A b => funext fun i => (M i).pi.tp_lam (A i) (b i)
      subTm_lam := fun σ A b => funext fun i => (M i).pi.subTm_lam (σ i) (A i) (b i)
      unlam := fun A B f h i => (M i).pi.unlam (A i) (B i) (f i) (congrFun h i)
      tp_unlam := fun A B f _ => funext fun i => (M i).pi.tp_unlam (A i) (B i) (f i) _
      unlam_lam := fun A b _ => funext fun i => (M i).pi.unlam_lam (A i) (b i) _
      lam_unlam := fun A B f _ => funext fun i => (M i).pi.lam_unlam (A i) (B i) (f i) _ }
  sig :=
    { Sig := fun A B i => (M i).sig.Sig (A i) (B i)
      subTy_Sig := fun σ A B => funext fun i => (M i).sig.subTy_Sig (σ i) (A i) (B i)
      pr := fun A B a ha b hb i => (M i).sig.pr (A i) (B i) (a i) (congrFun ha i) (b i)
        (congrFun hb i)
      tp_pr := fun A B a _ b _ => funext fun i => (M i).sig.tp_pr (A i) (B i) (a i) _ (b i) _
      fst := fun A B s hs i => (M i).sig.fst (A i) (B i) (s i) (congrFun hs i)
      tp_fst := fun A B s _ => funext fun i => (M i).sig.tp_fst (A i) (B i) (s i) _
      snd := fun A B s hs i => (M i).sig.snd (A i) (B i) (s i) (congrFun hs i)
      tp_snd := fun A B s _ => funext fun i => (M i).sig.tp_snd (A i) (B i) (s i) _
      fst_pr := fun A B a _ b _ _ => funext fun i =>
        (M i).sig.fst_pr (A i) (B i) (a i) _ (b i) _ _
      snd_pr := fun A B a _ b _ _ => funext fun i =>
        (M i).sig.snd_pr (A i) (B i) (a i) _ (b i) _ _
      pr_fst_snd := fun A B s _ => funext fun i => (M i).sig.pr_fst_snd (A i) (B i) (s i) _
      subTm_fst := fun σ A B s _ _ => funext fun i =>
        (M i).sig.subTm_fst (σ i) (A i) (B i) (s i) _ _
      subTm_snd := fun σ A B s _ _ => funext fun i =>
        (M i).sig.subTm_snd (σ i) (A i) (B i) (s i) _ _ }
  id :=
    { Id := fun A a b i => (M i).id.Id (A i) (a i) (b i)
      subTy_Id := fun σ A a b => funext fun i => (M i).id.subTy_Id (σ i) (A i) (a i) (b i)
      refl := fun A a i => (M i).id.refl (A i) (a i)
      tp_refl := fun A a h => funext fun i => (M i).id.tp_refl (A i) (a i) (congrFun h i)
      eq_of_id := fun A a b e ha hb he => funext fun i =>
        (M i).id.eq_of_id (A i) (a i) (b i) (e i) (congrFun ha i) (congrFun hb i)
          (congrFun he i) }
  empty :=
    { Empty := fun Γ i => (M i).empty.Empty (Γ i)
      subTy_Empty := fun σ => funext fun i => (M i).empty.subTy_Empty (σ i)
      absurd := fun A e he i => (M i).empty.absurd (A i) (e i) (congrFun he i)
      tp_absurd := fun A e _ => funext fun i => (M i).empty.tp_absurd (A i) (e i) _
      absurd_unique := fun A e _ t ht => funext fun i =>
        (M i).empty.absurd_unique (A i) (e i) _ (t i) (congrFun ht i) }
  quot :=
    { Quot := fun A R i => (M i).quot.Quot (A i) (R i)
      subTy_Quot := fun σ A R => funext fun i => (M i).quot.subTy_Quot (σ i) (A i) (R i)
      mkHom := fun A R i => (M i).quot.mkHom (A i) (R i)
      mkHom_p := fun A R => funext fun i => (M i).quot.mkHom_p (A i) (R i)
      sound := fun A R => funext fun i => (M i).quot.sound (A i) (R i)
      lift := fun A R X f hf hr i => (M i).quot.lift (A i) (R i) (X i) (f i) (congrFun hf i)
        (congrFun hr i)
      tp_lift := fun A R X f _ _ => funext fun i =>
        (M i).quot.tp_lift (A i) (R i) (X i) (f i) _ _
      lift_mk := fun A R X f _ _ => funext fun i =>
        (M i).quot.lift_mk (A i) (R i) (X i) (f i) _ _
      ind := fun A R P h hh i => (M i).quot.ind (A i) (R i) (P i) (h i) (congrFun hh i)
      tp_ind := fun A R P h _ => funext fun i => (M i).quot.tp_ind (A i) (R i) (P i) (h i) _
      mkHom_wk := fun σ A R => funext fun i => (M i).quot.mkHom_wk (σ i) (A i) (R i)
      subTm_lift := fun σ A R X f _ _ hf' hr' => funext fun i =>
        (M i).quot.subTm_lift (σ i) (A i) (R i) (X i) (f i) _ _ (congrFun hf' i)
          (congrFun hr' i) }
  boolF :=
    { B := fun Γ i => (M i).boolF.B (Γ i)
      subTy_B := fun σ => funext fun i => (M i).boolF.subTy_B (σ i)
      tt := fun Γ i => (M i).boolF.tt (Γ i)
      tp_tt := fun Γ => funext fun i => (M i).boolF.tp_tt (Γ i)
      subTm_tt := fun σ => funext fun i => (M i).boolF.subTm_tt (σ i)
      ff := fun Γ i => (M i).boolF.ff (Γ i)
      tp_ff := fun Γ => funext fun i => (M i).boolF.tp_ff (Γ i)
      subTm_ff := fun σ => funext fun i => (M i).boolF.subTm_ff (σ i)
      elim := fun P t f ht hf i => (M i).boolF.elim (P i) (t i) (f i) (congrFun ht i)
        (congrFun hf i)
      tp_elim := fun P t f _ _ => funext fun i => (M i).boolF.tp_elim (P i) (t i) (f i) _ _
      elim_tt := fun P t f _ _ => funext fun i => (M i).boolF.elim_tt (P i) (t i) (f i) _ _
      elim_ff := fun P t f _ _ => funext fun i => (M i).boolF.elim_ff (P i) (t i) (f i) _ _
      elim_unique := fun P s hs ht hf => funext fun i =>
        (M i).boolF.elim_unique (P i) (s i) (congrFun hs i) (congrFun ht i) (congrFun hf i) }

end Model

end Cwf
