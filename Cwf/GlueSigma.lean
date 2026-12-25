/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.GluePi
import Cwf.Formers2

/-!
# `Σ` in the glued model

Let `B` be a natural model with `Σ`-types. The glued `Σ` (`glueSigTy`) has the `Σ` of `B` as its type of
`B`. A witness for a global element `p` is a pair: a witness for the first projection of `p`, and a
witness for the second projection over it. This is the relation of a dependent sum in the relational
model of Atkey, Ghani and Johann (POPL 2014, §3).

The type former is natural (`gsubTy_glueSigTy`). Pairing and the projections are `gluePair`, `glueFst`
and `glueSnd`; the two `β` rules are `glueFst_gluePair` and `glueSnd_gluePair`, and the `η` rule is
`gluePair_fst_snd`.
-/

namespace Cwf

open Cwf

universe u v w

variable {D : Cat.{u, v}} {B : CwF.{u, v, w} D} (SB : B.SigF)

/-- The first projection of a global element of a `Σ`-type. -/
def globalFst {ℓ ℓ' : Nat} {Γ : D.Obj} {A : B.Ty ℓ Γ} {Bt : B.Ty ℓ' (B.ext Γ A)} {γ : GlobalPt B Γ}
    (p : GlobalElt B (SB.Sig A Bt) γ) : GlobalElt B A γ :=
  ⟨SB.fst (B.subTy γ A) (B.subTy (B.wk γ A) Bt) p.1 (p.2.trans (SB.subTy_Sig γ A Bt)),
    SB.tp_fst _ _ _ _⟩

/-- The second projection, at the point of the first. -/
def globalSnd {ℓ ℓ' : Nat} {Γ : D.Obj} {A : B.Ty ℓ Γ} {Bt : B.Ty ℓ' (B.ext Γ A)} {γ : GlobalPt B Γ}
    (p : GlobalElt B (SB.Sig A Bt) γ) : GlobalElt B Bt (ptExt γ (globalFst SB p)) :=
  ⟨SB.snd (B.subTy γ A) (B.subTy (B.wk γ A) Bt) p.1 (p.2.trans (SB.subTy_Sig γ A Bt)),
    (by
      rw [SB.tp_snd, ← B.subTy_comp]
      exact congrArg (fun τ => B.subTy τ Bt) (sec_wk_ptExt γ (globalFst SB p)))⟩

/-- **The glued `Σ` type former.** -/
def glueSigTy {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (Bt : GTy B ℓ' (gext Γ A)) :
    GTy B (max 1 (max ℓ ℓ')) Γ where
  base := SB.Sig A.base Bt.base
  rel γ r p := Σ s : A.rel γ r (globalFst SB p),
    Bt.rel (ptExt γ (globalFst SB p)) (extWit A r (globalFst SB p) s) (globalSnd SB p)
  rel_prop h := absurd h (Nat.ne_of_gt (Nat.le_max_left 1 _))

theorem fst_congr {ℓ ℓ' : Nat} {T T' : B.Ty ℓ B.one} (e : T = T') {U : B.Ty ℓ' (B.ext B.one T)}
    {U' : B.Ty ℓ' (B.ext B.one T')} (hU : HEq U U') (p : B.Tm (max 1 (max ℓ ℓ')) B.one)
    (h : B.tp p = SB.Sig T U) (h' : B.tp p = SB.Sig T' U') :
    SB.fst T U p h = SB.fst T' U' p h' ∧ SB.snd T U p h = SB.snd T' U' p h' := by
  subst e
  cases hU
  exact ⟨rfl, rfl⟩

theorem sigma_congr_heq {α α' : Type w} (e : α = α') {X : α → Type w} {X' : α' → Type w}
    (h : ∀ x x', HEq x x' → X x = X' x') : (Σ x, X x) = (Σ x', X' x') := by
  subst e
  have : X = X' := funext fun x => h x x HEq.rfl
  subst this
  rfl

/-- **The glued `Σ` is natural** (`SigF.subTy_Sig` for `glueSigTy`). -/
theorem gsubTy_glueSigTy {ℓ ℓ' : Nat} {Δ Γ : GCtx B} (σ : GHom B Δ Γ) (A : GTy B ℓ Γ)
    (Bt : GTy B ℓ' (gext Γ A)) :
    gsubTy σ (glueSigTy SB A Bt) = glueSigTy SB (gsubTy σ A) (gsubTy ((glueCwF B).wk σ A) Bt) := by
  refine GTy.ext' (SB.subTy_Sig _ _ _) fun δ r p p' hp => ?_
  obtain ⟨p₁, hp₁⟩ := p
  obtain ⟨p₂, hp₂⟩ := p'
  change p₁ = p₂ at hp
  subst hp
  have hU : HEq (B.subTy (B.wk (D.comp δ σ.base) A.base) Bt.base)
      (B.subTy (B.wk δ (B.subTy σ.base A.base)) (B.subTy (B.wk σ.base A.base) Bt.base)) :=
    (heq_subTy_reext (B.subTy_comp δ σ.base A.base).symm
      (B.subTy (B.wk (D.comp δ σ.base) A.base) Bt.base)).symm.trans
      (heq_of_eq (((B.subTy_comp _ _ (Bt.base : B.Ty ℓ' (B.ext Γ.base A.base))).symm.trans
        (congrArg (fun τ => B.subTy τ (Bt.base : B.Ty ℓ' (B.ext Γ.base A.base)))
          (wk_comp_wkB δ σ.base A.base).symm)).trans (B.subTy_comp _ _ _)))
  obtain ⟨efst, esnd⟩ := fst_congr SB (B.subTy_comp δ σ.base A.base) hU p₁ _ _
  refine sigma_congr_heq (A.rel_congr rfl HEq.rfl efst) fun s s' hs => ?_
  have hpt := ptExt_wk σ.base δ
    (globalFst SB (⟨p₁, hp₁.trans (B.subTy_comp _ _ _).symm⟩ :
      GlobalElt B (SB.Sig A.base Bt.base) (D.comp δ σ.base))) (globalFst SB ⟨p₁, hp₂⟩) efst
  refine Bt.rel_congr hpt (gext_rel_heq hpt ?_ ?_) esnd
  · exact (castWitness_heq _ _ _).trans (((castWitness_heq _ _ _).trans ((castWitness_heq _ _ _).trans
      (rel_app_heq σ (ptExt_p δ _) (castWitness_heq _ _ _)))).symm)
  · exact (cast_heq _ _).trans (hs.trans ((cast_heq _ _).trans (cast_heq _ _)).symm)

/-! ## The first projection -/

/-- **The glued first projection**: the base projection, with the first component of the
witness of the pair. -/
def glueFst {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (Bt : GTy B ℓ' (gext Γ A))
    (s : GTm B (max 1 (max ℓ ℓ')) Γ) (hs : s.ty = glueSigTy SB A Bt) : GTm B ℓ Γ where
  ty := A
  base := SB.fst A.base Bt.base s.base (s.tp_base.trans (congrArg GTy.base hs))
  tp_base := SB.tp_fst _ _ _ _
  rel γ r := castRel A (SB.subTm_fst γ _ _ _ _ _).symm
    (cast (GTy.rel_eq hs γ r (a' := ⟨B.subTm γ s.base, by
      rw [B.tp_subTm, s.tp_base]
      exact congrArg (fun T => B.subTy γ (GTy.base T)) hs⟩) rfl) (s.rel γ r)).1

theorem tp_glueFst {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (Bt : GTy B ℓ' (gext Γ A))
    (s : GTm B (max 1 (max ℓ ℓ')) Γ) (hs : s.ty = glueSigTy SB A Bt) : (glueFst SB A Bt s hs).ty = A :=
  rfl

/-! ## The second projection -/

section Snd

variable {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (Bt : GTy B ℓ' (gext Γ A))
  (s : GTm B (max 1 (max ℓ ℓ')) Γ) (hs : s.ty = glueSigTy SB A Bt)

/-- The pair seen at a point. -/
def globalSelf (γ : GlobalPt B Γ.base) : GlobalElt B (SB.Sig A.base Bt.base) γ :=
  ⟨B.subTm γ s.base, by
    rw [B.tp_subTm, s.tp_base]
    exact congrArg (fun T => B.subTy γ (GTy.base T)) hs⟩

theorem globalSnd_pt (γ : GlobalPt B Γ.base) :
    ptExt γ (globalFst SB (globalSelf SB A Bt s hs γ)) =
      D.comp γ ((glueCwF B).sec (glueFst SB A Bt s hs) (tp_glueFst SB A Bt s hs)).base := by
  apply B.hom_ext
  · rw [ptExt_p]
    exact ((D.assoc _ _ _).trans ((congrArg (D.comp γ) (B.p_pair _ _ _)).trans
      (D.comp_id γ))).symm
  · rw [ptExt_q]
    exact (SB.subTm_fst γ _ _ _ _ _).symm.trans ((congrArg (B.subTm γ) (B.q_pair _ _ _)).symm.trans
      (B.subTm_comp _ _ _).symm)

/-- **The glued second projection.** -/
def glueSnd : GTm B ℓ' Γ where
  ty := (glueCwF B).subTy ((glueCwF B).sec (glueFst SB A Bt s hs) (tp_glueFst SB A Bt s hs)) Bt
  base := SB.snd A.base Bt.base s.base (s.tp_base.trans (congrArg GTy.base hs))
  tp_base := SB.tp_snd _ _ _ _
  rel γ r := cast (Bt.rel_congr (globalSnd_pt SB A Bt s hs γ)
      (gext_rel_heq (globalSnd_pt SB A Bt s hs γ)
        ((castWitness_heq _ _ _).trans (((castWitness_heq _ _ _).trans (castWitness_heq _ _ _)).symm))
        ((cast_heq _ _).trans (((cast_heq _ _).trans
          (castRel_heq _ (SB.subTm_fst γ _ _ _ _ _).symm _)).symm)))
      (SB.subTm_snd γ _ _ _ _ _).symm)
    (cast (GTy.rel_eq hs γ r (a' := globalSelf SB A Bt s hs γ) rfl) (s.rel γ r)).2

end Snd

/-! ## Pairing -/

section Pr

variable {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (Bt : GTy B ℓ' (gext Γ A))
  (a : GTm B ℓ Γ) (ha : a.ty = A)
  (b : GTm B ℓ' Γ) (hb : b.ty = (glueCwF B).subTy ((glueCwF B).sec a ha) Bt)

include ha in
theorem gluePair_tpa : B.tp a.base = A.base := a.tp_base.trans (congrArg GTy.base ha)

include hb in
theorem gluePair_tpb : B.tp b.base = B.subTy (B.sec a.base (gluePair_tpa A a ha)) Bt.base :=
  b.tp_base.trans (congrArg GTy.base hb)

/-- The pair at a point. -/
def globalPair (γ : GlobalPt B Γ.base) : GlobalElt B (SB.Sig A.base Bt.base) γ :=
  ⟨B.subTm γ (SB.pr A.base Bt.base a.base (gluePair_tpa A a ha) b.base (gluePair_tpb A Bt a ha b hb)),
    by rw [B.tp_subTm]; exact congrArg (B.subTy γ) (SB.tp_pr _ _ _ _ _ _)⟩

include hb in
theorem globalFst_globalPair (γ : GlobalPt B Γ.base) :
    (globalFst SB (globalPair SB A Bt a ha b hb γ)).1 = B.subTm γ a.base :=
  (SB.subTm_fst γ _ _ _ (SB.tp_pr _ _ _ _ _ _) _).symm.trans
    (congrArg (B.subTm γ) (SB.fst_pr _ _ _ _ _ _ (SB.tp_pr _ _ _ _ _ _)))

include hb in
theorem globalSnd_globalPair (γ : GlobalPt B Γ.base) :
    (globalSnd SB (globalPair SB A Bt a ha b hb γ)).1 = B.subTm γ b.base :=
  (SB.subTm_snd γ _ _ _ (SB.tp_pr _ _ _ _ _ _) _).symm.trans
    (congrArg (B.subTm γ) (SB.snd_pr _ _ _ _ _ _ (SB.tp_pr _ _ _ _ _ _)))

theorem gluePair_pt (γ : GlobalPt B Γ.base) :
    D.comp γ ((glueCwF B).sec a ha).base = ptExt γ (globalFst SB (globalPair SB A Bt a ha b hb γ)) := by
  apply B.hom_ext
  · rw [ptExt_p]
    exact (D.assoc _ _ _).trans ((congrArg (D.comp γ) (B.p_pair _ _ _)).trans (D.comp_id γ))
  · rw [ptExt_q, globalFst_globalPair]
    exact (B.subTm_comp _ _ _).trans (congrArg (B.subTm γ) (B.q_pair _ _ _))

/-- The witness of the first component of a pair. -/
def pairWitness (γ : GlobalPt B Γ.base) (r : Γ.rel γ) : A.rel γ r (globalFst SB (globalPair SB A Bt a ha b hb γ)) :=
  castRel A (globalFst_globalPair SB A Bt a ha b hb γ).symm
    (cast (GTy.rel_eq ha γ r (a' := ⟨B.subTm γ a.base, by
      rw [B.tp_subTm]; exact congrArg (B.subTy γ) (gluePair_tpa A a ha)⟩) rfl) (a.rel γ r))

/-- **The glued pairing.** -/
def gluePair : GTm B (max 1 (max ℓ ℓ')) Γ where
  ty := glueSigTy SB A Bt
  base := SB.pr A.base Bt.base a.base (gluePair_tpa A a ha) b.base (gluePair_tpb A Bt a ha b hb)
  tp_base := SB.tp_pr _ _ _ _ _ _
  rel γ r := ⟨pairWitness SB A Bt a ha b hb γ r,
    cast (Bt.rel_congr (gluePair_pt SB A Bt a ha b hb γ)
        (gext_rel_heq (gluePair_pt SB A Bt a ha b hb γ)
          (((castWitness_heq _ _ _).trans (castWitness_heq _ _ _)).trans (castWitness_heq _ _ _).symm)
          ((cast_heq _ _).trans ((((castRel_heq _ _ _).trans (cast_heq _ _)).symm.trans
            (cast_heq _ _).symm))))
        (globalSnd_globalPair SB A Bt a ha b hb γ).symm)
      (cast (GTy.rel_eq hb γ r (a' := ⟨B.subTm γ b.base, by
        rw [B.tp_subTm]; exact congrArg (B.subTy γ) (gluePair_tpb A Bt a ha b hb)⟩) rfl) (b.rel γ r))⟩

/-- **`β` for the first projection** in the glued model. -/
theorem glueFst_gluePair (h : (gluePair SB A Bt a ha b hb).ty = glueSigTy SB A Bt) :
    glueFst SB A Bt (gluePair SB A Bt a ha b hb) h = a :=
  GTm.ext' ha.symm (SB.fst_pr _ _ _ _ _ _ _) fun γ _ =>
    (castRel_heq _ (SB.subTm_fst γ _ _ _ _ _).symm _).trans
      ((castRel_heq _ (globalFst_globalPair SB A Bt a ha b hb γ).symm _).trans (cast_heq _ _))

omit hb in
theorem glueSec_congr {t t' : GTm B ℓ Γ} (e : t = t') (ht : t.ty = A) (ht' : t'.ty = A) :
    (glueCwF B).sec t ht = (glueCwF B).sec t' ht' := by
  subst e
  rfl

/-- **`β` for the second projection** in the glued model. -/
theorem glueSnd_gluePair (h : (gluePair SB A Bt a ha b hb).ty = glueSigTy SB A Bt) :
    glueSnd SB A Bt (gluePair SB A Bt a ha b hb) h = b :=
  GTm.ext' ((congrArg (fun τ => (glueCwF B).subTy τ Bt)
      (glueSec_congr A (glueFst_gluePair SB A Bt a ha b hb h) _ ha)).trans hb.symm)
    (SB.snd_pr _ _ _ _ _ _ _) fun _ _ =>
    (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))

end Pr

/-! ## `η` -/

theorem glueSigTy_rel_heq {ℓ ℓ' : Nat} {Γ : GCtx B} {A : GTy B ℓ Γ} {Bt : GTy B ℓ' (gext Γ A)}
    {γ : GlobalPt B Γ.base} {r : Γ.rel γ} {p p' : GlobalElt B (SB.Sig A.base Bt.base) γ} (e : p.1 = p'.1)
    {x : (glueSigTy SB A Bt).rel γ r p} {x' : (glueSigTy SB A Bt).rel γ r p'} (h₁ : HEq x.1 x'.1)
    (h₂ : HEq x.2 x'.2) : HEq x x' := by
  obtain ⟨p, _⟩ := p
  obtain ⟨p', _⟩ := p'
  cases e
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨x₁', x₂'⟩ := x'
  cases h₁
  cases h₂
  rfl

/-- **`η` for pairs** in the glued model. -/
theorem gluePair_fst_snd {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (Bt : GTy B ℓ' (gext Γ A))
    (s : GTm B (max 1 (max ℓ ℓ')) Γ) (hs : s.ty = glueSigTy SB A Bt) :
    gluePair SB A Bt (glueFst SB A Bt s hs) (tp_glueFst SB A Bt s hs) (glueSnd SB A Bt s hs) rfl = s := by
  obtain ⟨T, sb, hsb, sr⟩ := s
  change T = glueSigTy SB A Bt at hs
  subst hs
  refine GTm.ext' rfl (SB.pr_fst_snd _ _ _ _) fun γ r => ?_
  refine glueSigTy_rel_heq SB (congrArg (B.subTm γ) (SB.pr_fst_snd _ _ _ _)) ?_ ?_
  · exact (castRel_heq _ (globalFst_globalPair SB A Bt _ _ _ _ γ).symm _).trans ((cast_heq _ _).trans
      ((castRel_heq _ (SB.subTm_fst γ _ _ _ _ _).symm _).trans HEq.rfl))
  · exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans HEq.rfl))

end Cwf
