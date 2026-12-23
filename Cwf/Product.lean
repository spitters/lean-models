/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.HomFormers

/-!
# The product of two natural models

`CwF.prod M N` is a natural model in the product category `prodCat C D`: contexts, types and
terms are pairs. When both factors have one of the following formers, so has the product, computed
componentwise: `Univ.prod`, `OmegaF.prod`, `PiF.prod` (at the same rule), `SigF.prod`, `ExtIdAll.prod`,
`EmptyF.prod`, `QuotF.prod`, `BoolF.prod`. The only step
that is not a pair of the two components' steps is the classifier: a subsingleton type of the
product is a pair of subsingletons (`isSubsingleton_fst`, `isSubsingleton_snd`; the other
component supplies a term over its own context extension).

The projections `prodFst`, `prodSnd` are morphisms of natural models. They preserve the universes,
`Π`, `Σ`, the identity types `ExtIdAll`, the empty proposition, the booleans and quotients
(`prodFst_pi`, …).
-/

namespace Cwf

open Cat

universe u₁ v₁ u₂ v₂ w₁ w₂

namespace CwF

variable {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}}

/-- **The product of two natural models**, over the product category. -/
@[reducible] def prod (M : CwF.{u₁, v₁, w₁} C) (N : CwF.{u₂, v₂, w₂} D) :
    CwF.{max u₁ u₂, max v₁ v₂, max w₁ w₂} (prodCat C D) where
  one := (M.one, N.one)
  bang X := (M.bang X.1, N.bang X.2)
  bang_unique f := Prod.ext (M.bang_unique f.1) (N.bang_unique f.2)
  Ty ℓ Γ := M.Ty ℓ Γ.1 × N.Ty ℓ Γ.2
  subTy σ A := (M.subTy σ.1 A.1, N.subTy σ.2 A.2)
  subTy_id A := Prod.ext (M.subTy_id A.1) (N.subTy_id A.2)
  subTy_comp σ τ A := Prod.ext (M.subTy_comp σ.1 τ.1 A.1) (N.subTy_comp σ.2 τ.2 A.2)
  Tm ℓ Γ := M.Tm ℓ Γ.1 × N.Tm ℓ Γ.2
  subTm σ t := (M.subTm σ.1 t.1, N.subTm σ.2 t.2)
  subTm_id t := Prod.ext (M.subTm_id t.1) (N.subTm_id t.2)
  subTm_comp σ τ t := Prod.ext (M.subTm_comp σ.1 τ.1 t.1) (N.subTm_comp σ.2 τ.2 t.2)
  tp t := (M.tp t.1, N.tp t.2)
  tp_subTm σ t := Prod.ext (M.tp_subTm σ.1 t.1) (N.tp_subTm σ.2 t.2)
  ext Γ A := (M.ext Γ.1 A.1, N.ext Γ.2 A.2)
  p A := (M.p A.1, N.p A.2)
  q A := (M.q A.1, N.q A.2)
  tp_q A := Prod.ext (M.tp_q A.1) (N.tp_q A.2)
  pair σ a h := (M.pair σ.1 a.1 (congrArg Prod.fst h), N.pair σ.2 a.2 (congrArg Prod.snd h))
  p_pair _ _ _ := Prod.ext (M.p_pair _ _ _) (N.p_pair _ _ _)
  q_pair _ _ _ := Prod.ext (M.q_pair _ _ _) (N.q_pair _ _ _)
  hom_ext _ _ h1 h2 := Prod.ext (M.hom_ext _ _ (congrArg Prod.fst h1) (congrArg Prod.fst h2))
    (N.hom_ext _ _ (congrArg Prod.snd h1) (congrArg Prod.snd h2))

section Formers

variable {M : CwF.{u₁, v₁, w₁} C} {N : CwF.{u₂, v₂, w₂} D}

/-- The first component of a subsingleton of the product is a subsingleton. -/
theorem isSubsingleton_fst {ℓ : Nat} {Γ : (prodCat C D).Obj} {A : (M.prod N).Ty ℓ Γ}
    (h : (M.prod N).IsSubsingleton A) : M.IsSubsingleton A.1 := by
  intro Δ σ s t hs ht
  have := @h (Δ, N.ext Γ.2 A.2) (σ, N.p A.2) (s, N.q A.2) (t, N.q A.2)
    (Prod.ext hs (N.tp_q A.2)) (Prod.ext ht (N.tp_q A.2))
  exact congrArg Prod.fst this

/-- The second component of a subsingleton of the product is a subsingleton. -/
theorem isSubsingleton_snd {ℓ : Nat} {Γ : (prodCat C D).Obj} {A : (M.prod N).Ty ℓ Γ}
    (h : (M.prod N).IsSubsingleton A) : N.IsSubsingleton A.2 := by
  intro Δ σ s t hs ht
  have := @h (M.ext Γ.1 A.1, Δ) (M.p A.1, σ) (M.q A.1, s) (M.q A.1, t)
    (Prod.ext (M.tp_q A.1) hs) (Prod.ext (M.tp_q A.1) ht)
  exact congrArg Prod.snd this

/-- The universes of the product. -/
@[reducible] def Univ.prod (VM : M.Univ) (VN : N.Univ) : (M.prod N).Univ where
  U := fun ℓ Γ => (VM.U ℓ Γ.1, VN.U ℓ Γ.2)
  subTy_U := fun ℓ {_ _} σ => Prod.ext (VM.subTy_U ℓ σ.1) (VN.subTy_U ℓ σ.2)
  code := fun A => (VM.code A.1, VN.code A.2)
  tp_code := fun A => Prod.ext (VM.tp_code A.1) (VN.tp_code A.2)
  subTm_code := fun σ A => Prod.ext (VM.subTm_code σ.1 A.1) (VN.subTm_code σ.2 A.2)
  el := fun a h => (VM.el a.1 (congrArg Prod.fst h), VN.el a.2 (congrArg Prod.snd h))
  el_code := fun A _ => Prod.ext (VM.el_code A.1 _) (VN.el_code A.2 _)
  code_el := fun a _ => Prod.ext (VM.code_el a.1 _) (VN.code_el a.2 _)

/-- `Ω` of the product. -/
@[reducible] def OmegaF.prod (OM : M.OmegaF) (ON : N.OmegaF) : (M.prod N).OmegaF where
  prop_irrel := fun s t h => Prod.ext (OM.prop_irrel s.1 t.1 (congrArg Prod.fst h))
    (ON.prop_irrel s.2 t.2 (congrArg Prod.snd h))
  NoContent := fun A => OM.NoContent A.1 ∧ ON.NoContent A.2
  noContent_subTy := fun σ A h => ⟨OM.noContent_subTy σ.1 A.1 h.1, ON.noContent_subTy σ.2 A.2 h.2⟩
  noContent_prop := fun P => ⟨OM.noContent_prop P.1, ON.noContent_prop P.2⟩
  classify := fun A h hI => (OM.classify A.1 (isSubsingleton_fst h) hI.1,
    ON.classify A.2 (isSubsingleton_snd h) hI.2)
  classifyIn := fun A h hI => (OM.classifyIn A.1 (isSubsingleton_fst h) hI.1,
    ON.classifyIn A.2 (isSubsingleton_snd h) hI.2)
  tp_classifyIn := fun A _ _ => Prod.ext (OM.tp_classifyIn A.1 _ _) (ON.tp_classifyIn A.2 _ _)
  classifyOut := fun A h hI => (OM.classifyOut A.1 (isSubsingleton_fst h) hI.1,
    ON.classifyOut A.2 (isSubsingleton_snd h) hI.2)
  tp_classifyOut := fun A _ _ => Prod.ext (OM.tp_classifyOut A.1 _ _)
    (ON.tp_classifyOut A.2 _ _)
  prop_ext := fun P Q f g hf hg => Prod.ext
    (OM.prop_ext P.1 Q.1 f.1 g.1 (congrArg Prod.fst hf) (congrArg Prod.fst hg))
    (ON.prop_ext P.2 Q.2 f.2 g.2 (congrArg Prod.snd hf) (congrArg Prod.snd hg))

/-- `Π`-types of the product. -/
@[reducible] def PiF.prod {r : Nat → Nat → Nat} (PM : M.PiF r) (PN : N.PiF r) :
    (M.prod N).PiF r where
  Pi := fun A B => (PM.Pi A.1 B.1, PN.Pi A.2 B.2)
  subTy_Pi := fun σ A B => Prod.ext (PM.subTy_Pi σ.1 A.1 B.1) (PN.subTy_Pi σ.2 A.2 B.2)
  lam := fun A b => (PM.lam A.1 b.1, PN.lam A.2 b.2)
  tp_lam := fun A b => Prod.ext (PM.tp_lam A.1 b.1) (PN.tp_lam A.2 b.2)
  subTm_lam := fun σ A b => Prod.ext (PM.subTm_lam σ.1 A.1 b.1) (PN.subTm_lam σ.2 A.2 b.2)
  unlam := fun A B f h => (PM.unlam A.1 B.1 f.1 (congrArg Prod.fst h),
    PN.unlam A.2 B.2 f.2 (congrArg Prod.snd h))
  tp_unlam := fun A B f _ => Prod.ext (PM.tp_unlam A.1 B.1 f.1 _) (PN.tp_unlam A.2 B.2 f.2 _)
  unlam_lam := fun A b _ => Prod.ext (PM.unlam_lam A.1 b.1 _) (PN.unlam_lam A.2 b.2 _)
  lam_unlam := fun A B f _ => Prod.ext (PM.lam_unlam A.1 B.1 f.1 _) (PN.lam_unlam A.2 B.2 f.2 _)

/-- `Σ`-types of the product. -/
@[reducible] def SigF.prod (SM : M.SigF) (SN : N.SigF) : (M.prod N).SigF where
  Sig := fun A B => (SM.Sig A.1 B.1, SN.Sig A.2 B.2)
  subTy_Sig := fun σ A B => Prod.ext (SM.subTy_Sig σ.1 A.1 B.1) (SN.subTy_Sig σ.2 A.2 B.2)
  pr := fun A B a ha b hb => (SM.pr A.1 B.1 a.1 (congrArg Prod.fst ha) b.1
      (congrArg Prod.fst hb),
    SN.pr A.2 B.2 a.2 (congrArg Prod.snd ha) b.2 (congrArg Prod.snd hb))
  tp_pr := fun A B a _ b _ => Prod.ext (SM.tp_pr A.1 B.1 a.1 _ b.1 _)
    (SN.tp_pr A.2 B.2 a.2 _ b.2 _)
  fst := fun A B s hs => (SM.fst A.1 B.1 s.1 (congrArg Prod.fst hs),
    SN.fst A.2 B.2 s.2 (congrArg Prod.snd hs))
  tp_fst := fun A B s _ => Prod.ext (SM.tp_fst A.1 B.1 s.1 _) (SN.tp_fst A.2 B.2 s.2 _)
  snd := fun A B s hs => (SM.snd A.1 B.1 s.1 (congrArg Prod.fst hs),
    SN.snd A.2 B.2 s.2 (congrArg Prod.snd hs))
  tp_snd := fun A B s _ => Prod.ext (SM.tp_snd A.1 B.1 s.1 _) (SN.tp_snd A.2 B.2 s.2 _)
  fst_pr := fun A B a _ b _ _ => Prod.ext (SM.fst_pr A.1 B.1 a.1 _ b.1 _ _)
    (SN.fst_pr A.2 B.2 a.2 _ b.2 _ _)
  snd_pr := fun A B a _ b _ _ => Prod.ext (SM.snd_pr A.1 B.1 a.1 _ b.1 _ _)
    (SN.snd_pr A.2 B.2 a.2 _ b.2 _ _)
  pr_fst_snd := fun A B s _ => Prod.ext (SM.pr_fst_snd A.1 B.1 s.1 _)
    (SN.pr_fst_snd A.2 B.2 s.2 _)
  subTm_fst := fun σ A B s _ _ => Prod.ext (SM.subTm_fst σ.1 A.1 B.1 s.1 _ _)
    (SN.subTm_fst σ.2 A.2 B.2 s.2 _ _)
  subTm_snd := fun σ A B s _ _ => Prod.ext (SM.subTm_snd σ.1 A.1 B.1 s.1 _ _)
    (SN.subTm_snd σ.2 A.2 B.2 s.2 _ _)

/-- Identity types of the product. -/
@[reducible] def ExtIdAll.prod (IM : M.ExtIdAll) (IN : N.ExtIdAll) : (M.prod N).ExtIdAll where
  Id := fun A a b => (IM.Id A.1 a.1 b.1, IN.Id A.2 a.2 b.2)
  subTy_Id := fun σ A a b => Prod.ext (IM.subTy_Id σ.1 A.1 a.1 b.1)
    (IN.subTy_Id σ.2 A.2 a.2 b.2)
  refl := fun A a => (IM.refl A.1 a.1, IN.refl A.2 a.2)
  tp_refl := fun A a h => Prod.ext (IM.tp_refl A.1 a.1 (congrArg Prod.fst h))
    (IN.tp_refl A.2 a.2 (congrArg Prod.snd h))
  eq_of_id := fun A a b e ha hb he => Prod.ext
    (IM.eq_of_id A.1 a.1 b.1 e.1 (congrArg Prod.fst ha) (congrArg Prod.fst hb)
      (congrArg Prod.fst he))
    (IN.eq_of_id A.2 a.2 b.2 e.2 (congrArg Prod.snd ha) (congrArg Prod.snd hb)
      (congrArg Prod.snd he))

/-- The empty proposition of the product. -/
@[reducible] def EmptyF.prod (EM : M.EmptyF) (EN : N.EmptyF) : (M.prod N).EmptyF where
  Empty := fun Γ => (EM.Empty Γ.1, EN.Empty Γ.2)
  subTy_Empty := fun σ => Prod.ext (EM.subTy_Empty σ.1) (EN.subTy_Empty σ.2)
  absurd := fun A e he => (EM.absurd A.1 e.1 (congrArg Prod.fst he),
    EN.absurd A.2 e.2 (congrArg Prod.snd he))
  tp_absurd := fun A e _ => Prod.ext (EM.tp_absurd A.1 e.1 _) (EN.tp_absurd A.2 e.2 _)
  absurd_unique := fun A e _ t ht => Prod.ext
    (EM.absurd_unique A.1 e.1 _ t.1 (congrArg Prod.fst ht))
    (EN.absurd_unique A.2 e.2 _ t.2 (congrArg Prod.snd ht))

/-- Quotients of the product. -/
@[reducible] def QuotF.prod (QM : M.QuotF) (QN : N.QuotF) : (M.prod N).QuotF where
  Quot := fun A R => (QM.Quot A.1 R.1, QN.Quot A.2 R.2)
  subTy_Quot := fun σ A R => Prod.ext (QM.subTy_Quot σ.1 A.1 R.1) (QN.subTy_Quot σ.2 A.2 R.2)
  mkHom := fun A R => (QM.mkHom A.1 R.1, QN.mkHom A.2 R.2)
  mkHom_p := fun A R => Prod.ext (QM.mkHom_p A.1 R.1) (QN.mkHom_p A.2 R.2)
  sound := fun A R => Prod.ext (QM.sound A.1 R.1) (QN.sound A.2 R.2)
  lift := fun A R X f hf hr => (QM.lift A.1 R.1 X.1 f.1 (congrArg Prod.fst hf)
      (congrArg Prod.fst hr),
    QN.lift A.2 R.2 X.2 f.2 (congrArg Prod.snd hf) (congrArg Prod.snd hr))
  tp_lift := fun A R X f _ _ => Prod.ext (QM.tp_lift A.1 R.1 X.1 f.1 _ _)
    (QN.tp_lift A.2 R.2 X.2 f.2 _ _)
  lift_mk := fun A R X f _ _ => Prod.ext (QM.lift_mk A.1 R.1 X.1 f.1 _ _)
    (QN.lift_mk A.2 R.2 X.2 f.2 _ _)
  ind := fun A R P h hh => (QM.ind A.1 R.1 P.1 h.1 (congrArg Prod.fst hh),
    QN.ind A.2 R.2 P.2 h.2 (congrArg Prod.snd hh))
  tp_ind := fun A R P h _ => Prod.ext (QM.tp_ind A.1 R.1 P.1 h.1 _)
    (QN.tp_ind A.2 R.2 P.2 h.2 _)
  mkHom_wk := fun σ A R => Prod.ext (QM.mkHom_wk σ.1 A.1 R.1) (QN.mkHom_wk σ.2 A.2 R.2)
  subTm_lift := fun σ A R X f _ _ hf' hr' => Prod.ext
    (QM.subTm_lift σ.1 A.1 R.1 X.1 f.1 _ _ (congrArg Prod.fst hf') (congrArg Prod.fst hr'))
    (QN.subTm_lift σ.2 A.2 R.2 X.2 f.2 _ _ (congrArg Prod.snd hf') (congrArg Prod.snd hr'))

/-- The type of two elements of the product. -/
@[reducible] def BoolF.prod (BM : M.BoolF) (BN : N.BoolF) : (M.prod N).BoolF where
  B := fun Γ => (BM.B Γ.1, BN.B Γ.2)
  subTy_B := fun σ => Prod.ext (BM.subTy_B σ.1) (BN.subTy_B σ.2)
  tt := fun Γ => (BM.tt Γ.1, BN.tt Γ.2)
  tp_tt := fun Γ => Prod.ext (BM.tp_tt Γ.1) (BN.tp_tt Γ.2)
  subTm_tt := fun σ => Prod.ext (BM.subTm_tt σ.1) (BN.subTm_tt σ.2)
  ff := fun Γ => (BM.ff Γ.1, BN.ff Γ.2)
  tp_ff := fun Γ => Prod.ext (BM.tp_ff Γ.1) (BN.tp_ff Γ.2)
  subTm_ff := fun σ => Prod.ext (BM.subTm_ff σ.1) (BN.subTm_ff σ.2)
  elim := fun P t f ht hf => (BM.elim P.1 t.1 f.1 (congrArg Prod.fst ht) (congrArg Prod.fst hf),
    BN.elim P.2 t.2 f.2 (congrArg Prod.snd ht) (congrArg Prod.snd hf))
  tp_elim := fun P t f _ _ => Prod.ext (BM.tp_elim P.1 t.1 f.1 _ _) (BN.tp_elim P.2 t.2 f.2 _ _)
  elim_tt := fun P t f _ _ => Prod.ext (BM.elim_tt P.1 t.1 f.1 _ _) (BN.elim_tt P.2 t.2 f.2 _ _)
  elim_ff := fun P t f _ _ => Prod.ext (BM.elim_ff P.1 t.1 f.1 _ _) (BN.elim_ff P.2 t.2 f.2 _ _)
  elim_unique := fun P s hs ht hf => Prod.ext
    (BM.elim_unique P.1 s.1 (congrArg Prod.fst hs) (congrArg Prod.fst ht) (congrArg Prod.fst hf))
    (BN.elim_unique P.2 s.2 (congrArg Prod.snd hs) (congrArg Prod.snd ht) (congrArg Prod.snd hf))

end Formers

/-! ## The projections -/

variable (M : CwF.{u₁, v₁, w₁} C) (N : CwF.{u₂, v₂, w₂} D)

/-- **The first projection of the product.** -/
@[reducible] def prodFst : (M.prod N).Hom M where
  F := fstFunctor
  ty A := A.1
  tm t := t.1
  ty_sub _ _ := rfl
  tm_sub _ _ := rfl
  tp_tm _ := rfl
  oneInv := C.id M.one
  oneInv_bang := (M.bang_unique _).trans (M.bang_unique _).symm
  bang_oneInv := (M.bang_unique _).trans (M.bang_unique _).symm
  extInv A := C.id (M.ext _ A.1)
  extInv_cmp A := (C.id_comp _).trans (M.pair_p_q A.1)
  cmp_extInv A := (C.comp_id _).trans (M.pair_p_q A.1)

/-- **The second projection of the product.** -/
@[reducible] def prodSnd : (M.prod N).Hom N where
  F := sndFunctor
  ty A := A.2
  tm t := t.2
  ty_sub _ _ := rfl
  tm_sub _ _ := rfl
  tp_tm _ := rfl
  oneInv := D.id N.one
  oneInv_bang := (N.bang_unique _).trans (N.bang_unique _).symm
  bang_oneInv := (N.bang_unique _).trans (N.bang_unique _).symm
  extInv A := D.id (N.ext _ A.2)
  extInv_cmp A := (D.id_comp _).trans (N.pair_p_q A.2)
  cmp_extInv A := (D.comp_id _).trans (N.pair_p_q A.2)

variable {M N}

theorem prodFst_univ (VM : M.Univ) (VN : N.Univ) : (prodFst M N).PresUniv (VM.prod VN) VM :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem prodSnd_univ (VM : M.Univ) (VN : N.Univ) : (prodSnd M N).PresUniv (VM.prod VN) VN :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem prodFst_pi {r : Nat → Nat → Nat} (PM : M.PiF r) (PN : N.PiF r) :
    (prodFst M N).PresPi (PM.prod PN) PM where
  ty_Pi A B := congrArg (PM.Pi A.1) (M.subTy_id B.1).symm
  tm_lam A b := congrArg (PM.lam A.1) (M.subTm_id b.1).symm

theorem prodSnd_pi {r : Nat → Nat → Nat} (PM : M.PiF r) (PN : N.PiF r) :
    (prodSnd M N).PresPi (PM.prod PN) PN where
  ty_Pi A B := congrArg (PN.Pi A.2) (N.subTy_id B.2).symm
  tm_lam A b := congrArg (PN.lam A.2) (N.subTm_id b.2).symm

theorem prodFst_sig (SM : M.SigF) (SN : N.SigF) : (prodFst M N).PresSig (SM.prod SN) SM where
  ty_Sig A B := congrArg (SM.Sig A.1) (M.subTy_id B.1).symm
  tm_fst A B s _ hs' := SM.fst_congr A.1 (M.subTy_id B.1).symm s.1 _ hs'
  tm_snd A B s _ hs' := SM.snd_congr A.1 (M.subTy_id B.1).symm s.1 _ hs'

theorem prodSnd_sig (SM : M.SigF) (SN : N.SigF) : (prodSnd M N).PresSig (SM.prod SN) SN where
  ty_Sig A B := congrArg (SN.Sig A.2) (N.subTy_id B.2).symm
  tm_fst A B s _ hs' := SN.fst_congr A.2 (N.subTy_id B.2).symm s.2 _ hs'
  tm_snd A B s _ hs' := SN.snd_congr A.2 (N.subTy_id B.2).symm s.2 _ hs'

theorem prodFst_id (IM : M.ExtIdAll) (IN : N.ExtIdAll) : (prodFst M N).PresId (IM.prod IN) IM :=
  ⟨fun _ _ _ => rfl⟩

theorem prodSnd_id (IM : M.ExtIdAll) (IN : N.ExtIdAll) : (prodSnd M N).PresId (IM.prod IN) IN :=
  ⟨fun _ _ _ => rfl⟩

theorem prodFst_empty (EM : M.EmptyF) (EN : N.EmptyF) :
    (prodFst M N).PresEmpty (EM.prod EN) EM := ⟨fun _ => rfl⟩

theorem prodSnd_empty (EM : M.EmptyF) (EN : N.EmptyF) :
    (prodSnd M N).PresEmpty (EM.prod EN) EN := ⟨fun _ => rfl⟩

theorem prodFst_bool (BM : M.BoolF) (BN : N.BoolF) : (prodFst M N).PresBool (BM.prod BN) BM :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem prodSnd_bool (BM : M.BoolF) (BN : N.BoolF) : (prodSnd M N).PresBool (BM.prod BN) BN :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Substitution along the inverse comparison `extInv2` of the first projection fixes the first
component of a relation. -/
theorem prodFst_rel {ℓ : Nat} {Γ : (prodCat C D).Obj} (A : (M.prod N).Ty ℓ Γ)
    (R : (M.prod N).Ty 0 ((M.prod N).ext2 Γ A)) :
    R.1 = M.subTy ((prodFst M N).extInv2 A) R.1 :=
  (M.subTy_id R.1).symm.trans (congrArg (M.subTy · R.1)
    ((reext_wk_id (M := M) (M.wkSelf A.1)).symm.trans
      (congrArg (C.comp _) (C.comp_id _).symm)))

/-- Substitution along the inverse comparison `extInv2` of the second projection fixes the second
component of a relation. -/
theorem prodSnd_rel {ℓ : Nat} {Γ : (prodCat C D).Obj} (A : (M.prod N).Ty ℓ Γ)
    (R : (M.prod N).Ty 0 ((M.prod N).ext2 Γ A)) :
    R.2 = N.subTy ((prodSnd M N).extInv2 A) R.2 :=
  (N.subTy_id R.2).symm.trans (congrArg (N.subTy · R.2)
    ((reext_wk_id (M := N) (N.wkSelf A.2)).symm.trans
      (congrArg (D.comp _) (D.comp_id _).symm)))

theorem prodFst_quot (QM : M.QuotF) (QN : N.QuotF) :
    (prodFst M N).PresQuot (QM.prod QN) QM where
  ty_Quot A R := congrArg (QM.Quot A.1) (prodFst_rel A R)
  map_mkHom A R :=
    (C.id_comp _).trans ((C.comp_id _).symm.trans
      ((congrArg (C.comp _) (M.reext_rfl _).symm).trans
        ((QM.mkHom_reext A.1 (prodFst_rel A R) _ _).trans
          (congrArg (C.comp _) (C.comp_id _).symm))))
  map_lift A R X g hg hr hg' := by
    refine (congrArg (fun σ => M.subTm σ _) (C.comp_id _)).trans ?_
    exact QM.lift_reext A.1 (prodFst_rel A R) _ rfl (M.subTm_id g.1).symm _ _ _ _

theorem prodSnd_quot (QM : M.QuotF) (QN : N.QuotF) :
    (prodSnd M N).PresQuot (QM.prod QN) QN where
  ty_Quot A R := congrArg (QN.Quot A.2) (prodSnd_rel A R)
  map_mkHom A R :=
    (D.id_comp _).trans ((D.comp_id _).symm.trans
      ((congrArg (D.comp _) (N.reext_rfl _).symm).trans
        ((QN.mkHom_reext A.2 (prodSnd_rel A R) _ _).trans
          (congrArg (D.comp _) (D.comp_id _).symm))))
  map_lift A R X g hg hr hg' := by
    refine (congrArg (fun σ => N.subTm σ _) (D.comp_id _)).trans ?_
    exact QN.lift_reext A.2 (prodSnd_rel A R) _ rfl (N.subTm_id g.2).symm _ _ _ _

end CwF

end Cwf
