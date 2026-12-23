/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Formers
import Cwf.Glue

/-!
# `Π` in the glued model

Let `B` be a natural model with `Π`-types `PB` of a level rule `r₀` that satisfies `PiRule r₀`. A
global element `f` of `(Π A Bt)[γ]` applies to a global element `a` of `A[γ]` (`globalApp`, through
`unlam` and the section of `a`), at the point `ptExt γ a` of the extension. The glued `Π` (`gluePiTy`)
has the base `Π` of `B` and relates `f` at a point `γ` with witness `r` when it sends every element
`a` with a witness `s` of the family of `A` to an element related at
`(ptExt γ a, ⟨r, s⟩)`: Reynolds' relation of a function space, the `Π` of the relational model of
Atkey, Ghani and Johann (POPL 2014, §3) at global elements. At level `0` (where `PiRule` puts the
codomain at level `0`) the family is one of subsingletons (`gluePiTy`'s `rel_prop`).

The type former is natural (`gsubTy_gluePiTy`); `λ` (`gLam`) takes the witness of the body at the
extended point, `unlam` (`gUnlam`) applies the witness of the function to the generic element;
`β` (`gUnlam_gLam`), `η` (`gLam_gUnlam`) and the naturality of `λ` (`gsubTm_gLam`) hold, so the
glued model has all fields of `PiF r₀` (`gluePi`).
-/

namespace Cwf

open Cwf

universe u v w

variable {D : Cat.{u, v}} {B : CwF.{u, v, w} D}

/-- The point of the extension at a point and a global element. -/
def ptExt {ℓ : Nat} {Γ : D.Obj} {A : B.Ty ℓ Γ} (γ : GlobalPt B Γ) (a : GlobalElt B A γ) :
    GlobalPt B (B.ext Γ A) :=
  B.pair γ a.1 a.2

theorem ptExt_p {ℓ : Nat} {Γ : D.Obj} {A : B.Ty ℓ Γ} (γ : GlobalPt B Γ) (a : GlobalElt B A γ) :
    D.comp (ptExt γ a) (B.p A) = γ :=
  B.p_pair _ _ _

theorem ptExt_q {ℓ : Nat} {Γ : D.Obj} {A : B.Ty ℓ Γ} (γ : GlobalPt B Γ) (a : GlobalElt B A γ) :
    B.subTm (ptExt γ a) (B.q A) = a.1 :=
  B.q_pair _ _ _

theorem sec_wk_ptExt {ℓ : Nat} {Γ : D.Obj} {A : B.Ty ℓ Γ} (γ : GlobalPt B Γ) (a : GlobalElt B A γ) :
    D.comp (B.sec a.1 a.2) (B.wk γ A) = ptExt γ a := by
  apply B.hom_ext
  · rw [D.assoc, B.wk_p, ← D.assoc, B.sec_p, D.id_comp, ptExt_p]
  · rw [B.subTm_comp, B.wk_q, B.sec_q, ptExt_q]

variable {r₀ : Nat → Nat → Nat} (PB : B.PiF r₀)

/-- **Global application** of a global element of a `Π`-type to a global element. -/
def globalApp {ℓ ℓ' : Nat} {Γ : D.Obj} {A : B.Ty ℓ Γ} {Bt : B.Ty ℓ' (B.ext Γ A)} {γ : GlobalPt B Γ}
    (f : GlobalElt B (PB.Pi A Bt) γ) (a : GlobalElt B A γ) : GlobalElt B Bt (ptExt γ a) :=
  ⟨B.subTm (B.sec a.1 a.2)
      (PB.unlam (B.subTy γ A) (B.subTy (B.wk γ A) Bt) f.1 (f.2.trans (PB.subTy_Pi γ A Bt))),
    by rw [B.tp_subTm, PB.tp_unlam, ← B.subTy_comp, sec_wk_ptExt]⟩

/-- The witness of the extension at `ptExt γ a`, from a witness of the context and of `A`. -/
def extWit {ℓ : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) {γ : GlobalPt B Γ.base} (r : Γ.rel γ)
    (a : GlobalElt B A.base γ) (s : A.rel γ r a) : (gext Γ A).rel (ptExt γ a) :=
  ⟨castWitness Γ (ptExt_p γ a).symm r,
    cast (A.rel_congr (ptExt_p γ a).symm (castWitness_heq _ _ _).symm (ptExt_q γ a).symm) s⟩

variable [PiRule r₀]

/-- **The glued `Π` type former**: the base `Π`, and the relation of the function space. -/
def gluePiTy {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (Bt : GTy B ℓ' (gext Γ A)) :
    GTy B (r₀ ℓ ℓ') Γ where
  base := PB.Pi A.base Bt.base
  rel γ r f := ∀ (a : GlobalElt B A.base γ) (s : A.rel γ r a),
    Bt.rel (ptExt γ a) (extWit A r a s) (globalApp PB f a)
  rel_prop h γ r f := by
    have h' : ℓ' = 0 := PiRule.eq_zero h
    exact ⟨fun x y => funext fun a => funext fun s =>
      (Bt.rel_prop h' _ _ _).elim _ _⟩

/-! ## Lemmas for the substitution law of `gluePiTy` -/

theorem wk_comp_wkB {ℓ : Nat} {Θ Δ Γ : D.Obj} (ρ : D.Hom Θ Δ) (π : D.Hom Δ Γ) (A : B.Ty ℓ Γ) :
    D.comp (B.wk ρ (B.subTy π A)) (B.wk π A) =
      D.comp (B.reext (B.subTy_comp ρ π A).symm) (B.wk (D.comp ρ π) A) := by
  apply B.hom_ext
  · rw [D.assoc, B.wk_p, ← D.assoc, B.wk_p, D.assoc, D.assoc, B.wk_p, ← D.assoc (B.reext _),
      B.reext_p]
  · rw [B.subTm_comp, B.wk_q, B.wk_q, B.subTm_comp, B.wk_q, B.reext_q]

theorem heq_subTy_reext {ℓ k : Nat} {Γ : D.Obj} {A A' : B.Ty ℓ Γ} (e : A = A')
    (X : B.Ty k (B.ext Γ A')) : HEq (B.subTy (B.reext e) X) X := by
  subst e
  rw [B.reext_rfl, B.subTy_id]

theorem heq_comp_reext {ℓ : Nat} {Γ X : D.Obj} {A A' : B.Ty ℓ Γ} (e : A = A')
    (g : D.Hom (B.ext Γ A') X) : HEq (D.comp (B.reext e) g) g := by
  subst e
  rw [B.reext_rfl, D.id_comp]

omit [PiRule r₀] in
/-- Global application respects equal domains and codomains. -/
theorem app_congr {ℓ ℓ' : Nat} {T T' : B.Ty ℓ B.one} (e : T = T') {U : B.Ty ℓ' (B.ext B.one T)}
    {U' : B.Ty ℓ' (B.ext B.one T')} (hU : HEq U U') (f : B.Tm (r₀ ℓ ℓ') B.one)
    (h : B.tp f = PB.Pi T U) (h' : B.tp f = PB.Pi T' U') (a : B.Tm ℓ B.one) (ha : B.tp a = T)
    (ha' : B.tp a = T') :
    B.subTm (B.sec a ha) (PB.unlam T U f h) = B.subTm (B.sec a ha') (PB.unlam T' U' f h') := by
  subst e
  cases hU
  rfl

theorem ptExt_wk {ℓ : Nat} {Δ Γ : D.Obj} (σ : D.Hom Δ Γ) {A : B.Ty ℓ Γ} (δ : GlobalPt B Δ)
    (a : GlobalElt B A (D.comp δ σ)) (a' : GlobalElt B (B.subTy σ A) δ) (e : a.1 = a'.1) :
    ptExt (D.comp δ σ) a = D.comp (ptExt δ a') (B.wk σ A) := by
  apply B.hom_ext
  · rw [ptExt_p, D.assoc, B.wk_p, ← D.assoc, ptExt_p]
  · rw [ptExt_q, B.subTm_comp, B.wk_q, ptExt_q, e]

theorem forall_globalElt_congr {ℓ : Nat} {T T' : B.Ty ℓ B.one} (e : T = T')
    {X : {a : B.Tm ℓ B.one // B.tp a = T} → Type w}
    {X' : {a : B.Tm ℓ B.one // B.tp a = T'} → Type w} (h : ∀ a a', a.1 = a'.1 → X a = X' a') :
    (∀ a, X a) = (∀ a', X' a') := by
  subst e
  have : X = X' := funext fun a => h a a rfl
  subst this
  rfl

theorem forall_congr_heq {α α' : Type w} (e : α = α') {X : α → Type w} {X' : α' → Type w}
    (h : ∀ x x', HEq x x' → X x = X' x') : (∀ x, X x) = (∀ x', X' x') := by
  subst e
  have : X = X' := funext fun x => h x x HEq.rfl
  subst this
  rfl

/-- **The glued `Π` is natural** (`PiF.subTy_Pi` for `gluePiTy`). -/
theorem gsubTy_gluePiTy {ℓ ℓ' : Nat} {Δ Γ : GCtx B} (σ : GHom B Δ Γ) (A : GTy B ℓ Γ)
    (Bt : GTy B ℓ' (gext Γ A)) :
    gsubTy σ (gluePiTy PB A Bt) = gluePiTy PB (gsubTy σ A) (gsubTy ((glueCwF B).wk σ A) Bt) := by
  refine GTy.ext' (PB.subTy_Pi _ _ _) fun δ r f f' hf => ?_
  obtain ⟨f₁, hf₁⟩ := f
  obtain ⟨f₂, hf₂⟩ := f'
  change f₁ = f₂ at hf
  subst hf
  refine forall_globalElt_congr (B.subTy_comp _ _ _) fun a a' ha => ?_
  refine forall_congr_heq (A.rel_congr rfl HEq.rfl ha) fun s s' hs => ?_
  obtain ⟨a₁, ha₁⟩ := a
  obtain ⟨a₂, ha₂⟩ := a'
  change a₁ = a₂ at ha
  subst ha
  have hpt := ptExt_wk σ.base δ ⟨a₁, ha₁⟩ ⟨a₁, ha₂⟩ rfl
  refine Bt.rel_congr hpt (gext_rel_heq hpt ?_ ?_) ?_
  · exact (castWitness_heq _ _ _).trans (((castWitness_heq _ _ _).trans ((castWitness_heq _ _ _).trans
      (rel_app_heq σ (ptExt_p δ ⟨a₁, ha₂⟩) (castWitness_heq _ _ _)))).symm)
  · exact (cast_heq _ _).trans (hs.trans ((cast_heq _ _).trans (cast_heq _ _)).symm)
  · have hU : HEq (B.subTy (B.wk (D.comp δ σ.base) A.base) Bt.base)
        (B.subTy (B.wk δ (B.subTy σ.base A.base)) (B.subTy (B.wk σ.base A.base) Bt.base)) := by
      exact (heq_subTy_reext (B.subTy_comp δ σ.base A.base).symm
        (B.subTy (B.wk (D.comp δ σ.base) A.base) Bt.base)).symm.trans
        (heq_of_eq (((B.subTy_comp _ _ (Bt.base : B.Ty ℓ' (B.ext Γ.base A.base))).symm.trans
          (congrArg (fun τ => B.subTy τ (Bt.base : B.Ty ℓ' (B.ext Γ.base A.base)))
            (wk_comp_wkB δ σ.base A.base).symm)).trans (B.subTy_comp _ _ _)))
    exact app_congr PB (B.subTy_comp _ _ _) hU f₁ _ _ a₁ _ _

/-! ## `λ` -/

omit [PiRule r₀] in
theorem unlam_congr {ℓ ℓ' : Nat} {Γ : D.Obj} (T : B.Ty ℓ Γ) (U : B.Ty ℓ' (B.ext Γ T))
    {f f' : B.Tm (r₀ ℓ ℓ') Γ} (e : f = f') (h : B.tp f = PB.Pi T U)
    (h' : B.tp f' = PB.Pi T U) : PB.unlam T U f h = PB.unlam T U f' h' := by
  subst e
  rfl

omit [PiRule r₀] in
theorem unlam_lam' {ℓ ℓ' : Nat} {Γ : D.Obj} (T : B.Ty ℓ Γ) (c : B.Tm ℓ' (B.ext Γ T))
    (U : B.Ty ℓ' (B.ext Γ T)) (hU : U = B.tp c) (h : B.tp (PB.lam T c) = PB.Pi T U) :
    PB.unlam T U (PB.lam T c) h = c := by
  subst hU
  exact PB.unlam_lam _ _ _

omit [PiRule r₀] in
/-- Global application of a `λ` at a point: the body at the extended point. -/
theorem globalApp_lam {ℓ ℓ' : Nat} {Γ : D.Obj} {A : B.Ty ℓ Γ} {Bt : B.Ty ℓ' (B.ext Γ A)}
    (c : B.Tm ℓ' (B.ext Γ A)) (hc : B.tp c = Bt) (γ : GlobalPt B Γ)
    (hf : B.tp (B.subTm γ (PB.lam A c)) = B.subTy γ (PB.Pi A Bt)) (a : GlobalElt B A γ) :
    (globalApp PB (Bt := Bt) ⟨B.subTm γ (PB.lam A c), hf⟩ a).1 = B.subTm (ptExt γ a) c := by
  show B.subTm (B.sec a.1 a.2) (PB.unlam (B.subTy γ A) (B.subTy (B.wk γ A) Bt)
    (B.subTm γ (PB.lam A c)) _) = _
  rw [unlam_congr PB _ _ (PB.subTm_lam γ A c) _
      ((PB.tp_lam _ _).trans (by rw [B.tp_subTm, hc]))]
  rw [unlam_lam' PB _ _ _ (by rw [B.tp_subTm, hc]), ← B.subTm_comp, sec_wk_ptExt]

/-- **The glued `λ`**: the base `λ`, and at a point the witness of the body at the extended
point. -/
def gLam {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (b : GTm B ℓ' (gext Γ A)) :
    GTm B (r₀ ℓ ℓ') Γ where
  ty := gluePiTy PB A b.ty
  base := PB.lam A.base b.base
  tp_base := (PB.tp_lam _ _).trans (congrArg (PB.Pi A.base) b.tp_base)
  rel γ r a s := castRel b.ty (globalApp_lam PB b.base b.tp_base γ _ a).symm
    (b.rel (ptExt γ a) (extWit A r a s))

theorem tp_gLam {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (b : GTm B ℓ' (gext Γ A)) :
    (gLam PB A b).ty = gluePiTy PB A b.ty := rfl

/-! ## `unlam` -/

/-- The generic element at a point of the extension. -/
def genPt {ℓ : Nat} {Γ : D.Obj} {A : B.Ty ℓ Γ} (γ' : GlobalPt B (B.ext Γ A)) :
    GlobalElt B A (D.comp γ' (B.p A)) :=
  ⟨B.subTm γ' (B.q A), B.tp_subTm_q γ'⟩

theorem ptExt_genPt {ℓ : Nat} {Γ : D.Obj} {A : B.Ty ℓ Γ} (γ' : GlobalPt B (B.ext Γ A)) :
    ptExt (D.comp γ' (B.p A)) (genPt γ') = γ' :=
  B.pair_eta γ'

omit [PiRule r₀] in
theorem globalApp_genPt {ℓ ℓ' : Nat} {Γ : D.Obj} {A : B.Ty ℓ Γ} {Bt : B.Ty ℓ' (B.ext Γ A)}
    (f : B.Tm (r₀ ℓ ℓ') Γ) (h : B.tp f = PB.Pi A Bt) (γ' : GlobalPt B (B.ext Γ A))
    (hf : B.tp (B.subTm (D.comp γ' (B.p A)) f) = B.subTy (D.comp γ' (B.p A)) (PB.Pi A Bt)) :
    (globalApp PB (Bt := Bt) ⟨B.subTm (D.comp γ' (B.p A)) f, hf⟩ (genPt γ')).1 =
      B.subTm γ' (PB.unlam A Bt f h) := by
  show B.subTm (B.sec (genPt γ').1 (genPt γ').2) (PB.unlam _ _ _ _) = _
  rw [← PB.subTm_unlam (D.comp γ' (B.p A)) A Bt f h _, ← B.subTm_comp, sec_wk_ptExt,
    ptExt_genPt]

/-- **The glued `unlam`**: the base `unlam`, and at a point `γ'` of the extension the witness of
the function applied to the generic element. -/
def gUnlam {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (Bt : GTy B ℓ' (gext Γ A))
    (f : GTm B (r₀ ℓ ℓ') Γ) (h : f.ty = gluePiTy PB A Bt) : GTm B ℓ' (gext Γ A) where
  ty := Bt
  base := PB.unlam A.base Bt.base f.base (f.tp_base.trans (congrArg GTy.base h))
  tp_base := PB.tp_unlam _ _ _ _
  rel γ' rr :=
    cast (Bt.rel_congr (ptExt_genPt γ') (gext_rel_heq (ptExt_genPt γ') (castWitness_heq _ _ _)
        (cast_heq _ _)) (globalApp_genPt PB f.base _ γ' _))
      ((cast (GTy.rel_eq h (D.comp γ' (B.p A.base)) rr.1
        (a' := ⟨B.subTm (D.comp γ' (B.p A.base)) f.base, by
          rw [B.tp_subTm, f.tp_base]
          exact congrArg (fun T => B.subTy (D.comp γ' (B.p A.base)) (GTy.base T)) h⟩) rfl)
        (f.rel _ rr.1)) (genPt γ') rr.2)

theorem tp_gUnlam {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (Bt : GTy B ℓ' (gext Γ A))
    (f : GTm B (r₀ ℓ ℓ') Γ) (h : f.ty = gluePiTy PB A Bt) : (gUnlam PB A Bt f h).ty = Bt := rfl

/-- **`β` in the glued model**: `unlam (λ b) = b`. -/
theorem gUnlam_gLam {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (b : GTm B ℓ' (gext Γ A))
    (h : (gLam PB A b).ty = gluePiTy PB A b.ty) : gUnlam PB A b.ty (gLam PB A b) h = b := by
  refine GTm.ext' rfl (unlam_lam' PB _ _ _ b.tp_base.symm _) fun γ' rr => ?_
  refine (cast_heq _ _).trans ?_
  exact (castRel_heq _ (globalApp_lam PB b.base b.tp_base _ _ _).symm _).trans
    (rel_app_heq' b (ptExt_genPt γ') (gext_rel_heq (ptExt_genPt γ') (castWitness_heq _ _ _)
      (cast_heq _ _)))

/-- Function extensionality for heterogeneous equality, without `Classical.choice`. -/
theorem hfunext_constructive {α α' : Type w} {β : α → Type w} {β' : α' → Type w} {f : ∀ a, β a}
    {f' : ∀ a, β' a} (hα : α = α') (h : ∀ a a', HEq a a' → HEq (f a) (f' a')) : HEq f f' := by
  subst hα
  have hβ : β = β' := funext fun a => type_eq_of_heq (h a a HEq.rfl)
  subst hβ
  exact heq_of_eq (funext fun a => eq_of_heq (h a a HEq.rfl))

theorem app4_heq {Γ : GCtx B} {ℓ : Nat} {A : GTy B ℓ Γ}
    {Y : (γ : GlobalPt B Γ.base) → (r : Γ.rel γ) → (a : GlobalElt B A.base γ) → A.rel γ r a → Type w}
    (F : ∀ γ r a s, Y γ r a s) {γ₁ γ : GlobalPt B Γ.base} (e : γ₁ = γ) {r₁ : Γ.rel γ₁} {r : Γ.rel γ}
    (hr : HEq r₁ r) {a₁ : GlobalElt B A.base γ₁} {a : GlobalElt B A.base γ} (ha : a₁.1 = a.1)
    {s₁ : A.rel γ₁ r₁ a₁} {s : A.rel γ r a} (hs : HEq s₁ s) : HEq (F γ₁ r₁ a₁ s₁) (F γ r a s) := by
  subst e
  cases hr
  obtain ⟨a₁, _⟩ := a₁
  obtain ⟨a, _⟩ := a
  cases ha
  cases hs
  rfl

/-- **`η` in the glued model**: `λ (unlam f) = f`. -/
theorem gLam_gUnlam {ℓ ℓ' : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) (Bt : GTy B ℓ' (gext Γ A))
    (f : GTm B (r₀ ℓ ℓ') Γ) (h : f.ty = gluePiTy PB A Bt) :
    gLam PB A (gUnlam PB A Bt f h) = f := by
  obtain ⟨T, fb, hfb, fr⟩ := f
  change T = gluePiTy PB A Bt at h
  subst h
  refine GTm.ext' rfl (PB.lam_unlam _ _ _ _) fun γ r => ?_
  refine hfunext_constructive rfl fun a a' haa => ?_
  cases haa
  refine hfunext_constructive rfl fun s s' hss => ?_
  cases hss
  refine (castRel_heq _ (globalApp_lam PB _ (PB.tp_unlam _ _ _ _) _ _ _).symm _).trans
    ((cast_heq _ _).trans ?_)
  exact app4_heq (Y := fun γ r a s => Bt.rel (ptExt γ a) (extWit A r a s) _)
    (fun γ r a s => fr γ r a s) (ptExt_p γ a) (castWitness_heq _ _ _) (ptExt_q γ a) (cast_heq _ _)

theorem globalElt_heq_val {ℓ : Nat} {T T' : B.Ty ℓ B.one} (e : T = T')
    {a : {x : B.Tm ℓ B.one // B.tp x = T}} {a' : {x : B.Tm ℓ B.one // B.tp x = T'}}
    (h : HEq a a') : a.1 = a'.1 := by
  subst e
  cases h
  rfl

theorem globalElt_type_eq {ℓ : Nat} {T T' : B.Ty ℓ B.one} (e : T = T') :
    {x : B.Tm ℓ B.one // B.tp x = T} = {x : B.Tm ℓ B.one // B.tp x = T'} := by
  subst e
  rfl

/-- **`λ` is natural in the glued model** (`PiF.subTm_lam` for `gLam`). -/
theorem gsubTm_gLam {ℓ ℓ' : Nat} {Δ Γ : GCtx B} (σ : GHom B Δ Γ) (A : GTy B ℓ Γ)
    (b : GTm B ℓ' (gext Γ A)) :
    gsubTm σ (gLam PB A b) = gLam PB (gsubTy σ A) (gsubTm ((glueCwF B).wk σ A) b) := by
  refine GTm.ext' (gsubTy_gluePiTy PB σ A b.ty) (PB.subTm_lam _ _ _) fun δ r => ?_
  refine (castRel_heq _ (B.subTm_comp _ _ _) _).trans ?_
  refine hfunext_constructive (globalElt_type_eq (B.subTy_comp δ σ.base A.base)) fun a a' haa => ?_
  have ha := globalElt_heq_val (B.subTy_comp δ σ.base A.base) haa
  refine hfunext_constructive (A.rel_congr rfl HEq.rfl ha) fun s s' hs => ?_
  have hpt := ptExt_wk σ.base δ a a' ha
  refine (castRel_heq _ (globalApp_lam PB b.base b.tp_base _ _ _).symm _).trans ?_
  refine HEq.trans ?_ ((castRel_heq _ (globalApp_lam PB _ (gsubTm ((glueCwF B).wk σ A) b).tp_base _ _ _).symm
    _).trans (castRel_heq _ (B.subTm_comp _ _ _) _)).symm
  exact rel_app_heq' b hpt (gext_rel_heq hpt
    ((castWitness_heq _ _ _).trans (((castWitness_heq _ _ _).trans ((castWitness_heq _ _ _).trans
      (rel_app_heq σ (ptExt_p δ a') (castWitness_heq _ _ _)))).symm))
    ((cast_heq _ _).trans (hs.trans ((cast_heq _ _).trans (cast_heq _ _)).symm)))

/-- **`Π`-types of the glued model** (all fields of `PiF r₀`): the base `Π` with the relation
of the function space. -/
def gluePi : (glueCwF B).PiF r₀ where
  Pi A Bt := gluePiTy PB A Bt
  subTy_Pi σ A Bt := gsubTy_gluePiTy PB σ A Bt
  lam A b := gLam PB A b
  tp_lam _ _ := rfl
  subTm_lam σ A b := gsubTm_gLam PB σ A b
  unlam A Bt f h := gUnlam PB A Bt f h
  tp_unlam _ _ _ _ := rfl
  unlam_lam A b h := gUnlam_gLam PB A b h
  lam_unlam A Bt f h := gLam_gUnlam PB A Bt f h

end Cwf
