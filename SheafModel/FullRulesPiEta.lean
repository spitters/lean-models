/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullRulesPi

/-!
# Soundness of `η` for `Π` and of the replacement of annotations in a full model

`eta`, `appAnn`, `lamAnn`: each rule takes the interpretations of its premises to the interpretation of its
conclusion.

* `denotes_eta_body`: under the binder, the application of the weakened function to the variable denotes the value of
  the Kripke function `app F` (by `FullPi.app_along` and `FullPi.pi_res`).
* `denotes_appAnn`, `denotesTy_appAnn`, `denotes_lamAnn`, `denotesTy_lamAnn`: an application and an abstraction keep
  their elements and their codes when the annotations are replaced by terms that denote the same codes.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-! ## `η` -/

/-- **The body of the `η`-expansion**: if `f` denotes `F` in the `Π`-type of `A₀` and `B₀`, then under the binder, at
`q` and `y`, the application of `f.wk` to the variable denotes the value of `app F` at `y`. -/
theorem denotes_eta_body {m : Nat} {l₁ l₂ : Nat} {A f : Tm m} {B : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l₁} {B₀ : KripkeFamily M.C A₀ l₂}
    {F : (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax l₁ l₂ = TypeTheory.imax l₁ l₂) A₀ B₀)}
    (hA : DenotesTy M A p ρ l₁ A₀)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y))
    (hf : Denotes M f p ρ (TypeTheory.imax l₁ l₂) (M.pi.pi rfl A₀ B₀) F)
    (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)) :
    Denotes M (.app l₁ l₂ A.wk (B.ren (Tm.liftR Fin.succ)) f.wk (.var fz)) q (extendAt ρ A₀ hq y) l₂
      (B₀.fam hq y) ((M.pi.app rfl F).f hq y) := by
  have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
  have cB : FamilyAlong M.C hq B₀ (B₀.res hq) :=
    fun _ _ _ r => B₀.resp_related _ _ (Related.trans r (Related.cast _ _))
  have hA₁ : DenotesTy M A.wk q (extendAt ρ A₀ hq y) l₁ (M.C.resU hq A₀) :=
    (denotesTy_wk A _ _).mpr (denotesTy_res hq (valuationRel_refl _) hA)
  have hB₁ : ∀ (s : K.P) (h' : K.le s q) (z : (M.C.S s).El (M.C.resU h' (M.C.resU hq A₀))),
      DenotesTy M (B.ren (Tm.liftR Fin.succ)) s (extendAt (extendAt ρ A₀ hq y) (M.C.resU hq A₀) h' z) l₂
        ((B₀.res hq).fam h' z) :=
    fun s h' z =>
      (denotesTy_ren (Tm.liftR Fin.succ)
        (valueRel_liftR_res Fin.succ (ρ := extendAt ρ A₀ hq y) (ρ' := restrictValuation hq ρ)
          (fun i => valueRel_refl _) h' ⟨l₁, M.C.resU h' (M.C.resU hq A₀), z⟩)).mpr
        (denotesTy_resp_env (valuationRel_binder hq h' (valuationRel_refl _) A₀ z) (hB s (K.trans h' hq) _))
  have hf₁ : Denotes M f.wk q (extendAt ρ A₀ hq y) (TypeTheory.imax l₁ l₂)
      (M.pi.pi rfl (M.C.resU hq A₀) (B₀.res hq))
      ((M.C.S q).cast (M.pi.pi_res hq rfl A₀ B₀) (M.C.resEl hq F)) :=
    (denotes_wk f _ _).mpr (elW_closed (denotes_res hq (valuationRel_refl _) hf) (valueRel_cast _ _))
  have hv : Denotes M (.var fz) q (extendAt ρ A₀ hq y) l₁ (M.C.resU hq A₀) y := Or.inl (cl_of rfl)
  exact elW_closed (denotes_app hA₁ hB₁ hf₁ hv)
    (valueRel_iff.mpr (Related.symm (M.pi.app_along hq rfl cA cB F _ (Related.cast _ _) (K.refl q) y
      (atR M.C y) (Related.cast _ _))))

/-! ## Replacement of annotations -/

/-- The elements of an application whose annotations are replaced by terms that denote the same codes. -/
theorem canon_appAnn {m : Nat} {l₁ l₂ : Nat} {A A' f a : Tm m} {B B' : Tm (m + 1)} {p : K.P}
    {ρ : Valuation M.C p m}
    (hA : ∀ A₀ : (M.C.S p).U l₁, DenotesTy M A p ρ l₁ A₀ → DenotesTy M A' p ρ l₁ A₀)
    (hB : ∀ A₀ : (M.C.S p).U l₁, DenotesTy M A p ρ l₁ A₀ → ∀ (q : K.P) (hq : K.le q p)
      (y : (M.C.S q).El (M.C.resU hq A₀)) (T : (M.C.S q).U l₂),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ T → DenotesTy M B' q (extendAt ρ A₀ hq y) l₂ T)
    (c : SemVal M.C p) (hc : Canon M (.app l₁ l₂ A B f a) p ρ c) :
    cl M.C (Canon M (.app l₁ l₂ A' B' f a) p ρ) c := by
  obtain ⟨A₀, B₀, F, y, hA₀, hB₀, hF, hy, rfl⟩ := hc
  exact cl_of ⟨A₀, B₀, F, y, hA A₀ hA₀, fun q hq z => hB A₀ hA₀ q hq z _ (hB₀ q hq z), hF, hy, rfl⟩

/-- The elements of an abstraction whose annotations are replaced by terms that denote the same codes. -/
theorem canon_lamAnn {m : Nat} {l₁ l₂ : Nat} {A A' : Tm m} {B B' b : Tm (m + 1)} {p : K.P}
    {ρ : Valuation M.C p m}
    (hA : ∀ A₀ : (M.C.S p).U l₁, DenotesTy M A p ρ l₁ A₀ → DenotesTy M A' p ρ l₁ A₀)
    (hB : ∀ A₀ : (M.C.S p).U l₁, DenotesTy M A p ρ l₁ A₀ → ∀ (q : K.P) (hq : K.le q p)
      (y : (M.C.S q).El (M.C.resU hq A₀)) (T : (M.C.S q).U l₂),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ T → DenotesTy M B' q (extendAt ρ A₀ hq y) l₂ T)
    (c : SemVal M.C p) (hc : Canon M (.lam l₁ l₂ A B b) p ρ c) :
    cl M.C (Canon M (.lam l₁ l₂ A' B' b) p ρ) c := by
  obtain ⟨A₀, B₀, g, hA₀, hB₀, hb, rfl⟩ := hc
  exact cl_of ⟨A₀, B₀, g, hA A₀ hA₀, fun q hq z => hB A₀ hA₀ q hq z _ (hB₀ q hq z), hb, rfl⟩

variable {m : Nat} {Γ : Ctx m}

/-- The second side of a judgement of a sort denotes every code that the first side denotes. -/
theorem denotesTy_snd_of_fst {A A' : Tm m} {l : Nat} (sA : Interp M Γ A A' (.sort l)) {p : K.P}
    {ρ : Valuation M.C p m} (h : Valid M Γ p ρ) (A₀ : (M.C.S p).U l) (hA₀ : DenotesTy M A p ρ l A₀) :
    DenotesTy M A' p ρ l A₀ :=
  tyW_closed (sA.den_code₁₂ p ρ h) (denotesTy_functional (valuationRel_refl ρ) (sA.den_code₁ p ρ h) hA₀)

/-- The same under a binder. -/
theorem denotesTy_snd_of_fst_binder {A : Tm m} {B B' : Tm (m + 1)} {l₁ l₂ : Nat}
    (sB : Interp M (Γ.snoc A) B B' (.sort l₂)) {p : K.P} {ρ : Valuation M.C p m} (h : Valid M Γ p ρ)
    (A₀ : (M.C.S p).U l₁) (hA₀ : DenotesTy M A p ρ l₁ A₀) (q : K.P) (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq A₀)) (T : (M.C.S q).U l₂)
    (hT : DenotesTy M B q (extendAt ρ A₀ hq y) l₂ T) : DenotesTy M B' q (extendAt ρ A₀ hq y) l₂ T :=
  denotesTy_snd_of_fst sB (valid_extendAt h hA₀ hq y) T hT

/-- **Replacement of the annotations of an application**, for elements. -/
theorem denotes_appAnn {l₁ l₂ : Nat} {A A' f a : Tm m} {B B' : Tm (m + 1)}
    (sA : Interp M Γ A A' (.sort l₁)) (sB : Interp M (Γ.snoc A) B B' (.sort l₂)) {p : K.P}
    {ρ : Valuation M.C p m} (h : Valid M Γ p ρ) {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T}
    (hx : Denotes M (.app l₁ l₂ A B f a) p ρ ℓ T x) : Denotes M (.app l₁ l₂ A' B' f a) p ρ ℓ T x :=
  elW_mono (canon_appAnn (denotesTy_snd_of_fst sA h) (denotesTy_snd_of_fst_binder sB h)) hx

/-- **Replacement of the annotations of an application**, for codes. -/
theorem denotesTy_appAnn {l₁ l₂ : Nat} {A A' f a : Tm m} {B B' : Tm (m + 1)}
    (sA : Interp M Γ A A' (.sort l₁)) (sB : Interp M (Γ.snoc A) B B' (.sort l₂)) {p : K.P}
    {ρ : Valuation M.C p m} (h : Valid M Γ p ρ) {ℓ : Nat} {T : (M.C.S p).U ℓ}
    (hT : DenotesTy M (.app l₁ l₂ A B f a) p ρ ℓ T) : DenotesTy M (.app l₁ l₂ A' B' f a) p ρ ℓ T :=
  tyW_mono (canon_appAnn (denotesTy_snd_of_fst sA h) (denotesTy_snd_of_fst_binder sB h)) hT

/-- **Replacement of the annotations of an abstraction**, for elements. -/
theorem denotes_lamAnn {l₁ l₂ : Nat} {A A' : Tm m} {B B' b : Tm (m + 1)}
    (sA : Interp M Γ A A' (.sort l₁)) (sB : Interp M (Γ.snoc A) B B' (.sort l₂)) {p : K.P}
    {ρ : Valuation M.C p m} (h : Valid M Γ p ρ) {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T}
    (hx : Denotes M (.lam l₁ l₂ A B b) p ρ ℓ T x) : Denotes M (.lam l₁ l₂ A' B' b) p ρ ℓ T x :=
  elW_mono (canon_lamAnn (denotesTy_snd_of_fst sA h) (denotesTy_snd_of_fst_binder sB h)) hx

/-- **Replacement of the annotations of an abstraction**, for codes. -/
theorem denotesTy_lamAnn {l₁ l₂ : Nat} {A A' : Tm m} {B B' b : Tm (m + 1)}
    (sA : Interp M Γ A A' (.sort l₁)) (sB : Interp M (Γ.snoc A) B B' (.sort l₂)) {p : K.P}
    {ρ : Valuation M.C p m} (h : Valid M Γ p ρ) {ℓ : Nat} {T : (M.C.S p).U ℓ}
    (hT : DenotesTy M (.lam l₁ l₂ A B b) p ρ ℓ T) : DenotesTy M (.lam l₁ l₂ A' B' b) p ρ ℓ T :=
  tyW_mono (canon_lamAnn (denotesTy_snd_of_fst sA h) (denotesTy_snd_of_fst_binder sB h)) hT

/-- **The second side of an interpretation replaced** by a term that denotes, at the valid valuations, every element
and every code that the second side denotes. The first side, the values and the type are kept. -/
def replaceSnd {e e₂ e₂' : Tm m} :
    {t : Tm m} → Interp M Γ e e₂ t →
    (∀ (p : K.P) (ρ : Valuation M.C p m), Valid M Γ p ρ → ∀ (ℓ : Nat) (T : (M.C.S p).U ℓ) (x : (M.C.S p).El T),
      Denotes M e₂ p ρ ℓ T x → Denotes M e₂' p ρ ℓ T x) →
    (∀ (p : K.P) (ρ : Valuation M.C p m), Valid M Γ p ρ → ∀ (ℓ : Nat) (T : (M.C.S p).U ℓ),
      DenotesTy M e₂ p ρ ℓ T → DenotesTy M e₂' p ρ ℓ T) → Interp M Γ e e₂' t
  | _, .el s, hel, _ =>
    .el { val₁ := s.val₁, val₂ := s.val₂, den₁ := s.den₁, den₂ := fun p ρ h => hel p ρ h _ _ _ (s.den₂ p ρ h),
          rel := s.rel, ty := s.ty }
  | _, .ty s, _, hty =>
    .ty { code₁ := s.code₁, code₂ := s.code₂, den₁ := s.den₁, den₂ := fun p ρ h => hty p ρ h _ _ (s.den₂ p ρ h),
          rel := s.rel }

/-! ## The rules -/

/-- `Der.eta`. -/
def eta (l₁ l₂ : Nat) {A f : Tm m} {B : Tm (m + 1)} (sA : Interp M Γ A A (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B (.sort l₂)) (sf : Interp M Γ f f (.pi l₁ l₂ A B)) :
    Interp M Γ (.lam l₁ l₂ A B (.app l₁ l₂ A.wk (B.ren (Tm.liftR Fin.succ)) f.wk (.var fz))) f
      (.pi l₁ l₂ A B) :=
  Interp.mk (piCode sA sB)
    (fun p ρ h => M.pi.lam rfl (M.pi.app rfl (sf.el₁ p ρ h (piCode sA sB p ρ h)
      (denotesTy_pi (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _)))))
    (fun p ρ h => sf.el₁ p ρ h (piCode sA sB p ρ h)
      (denotesTy_pi (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _)))
    (fun p ρ h => denotesTy_pi (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _))
    (fun p ρ h => denotes_lam (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _)
      (denotes_eta_body (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _) (sf.den_el₁ p ρ h _ _)))
    (fun p ρ h => sf.den_el₁ p ρ h _ _)
    (fun _ _ _ => Related.of_eqv (M.pi.pi_eta rfl _))

/-- `Der.appAnn`. -/
def appAnn (l₁ l₂ : Nat) {A A' f a e t : Tm m} {B B' : Tm (m + 1)} (sA : Interp M Γ A A' (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B' (.sort l₂)) (s : Interp M Γ e (.app l₁ l₂ A B f a) t) :
    Interp M Γ e (.app l₁ l₂ A' B' f a) t :=
  replaceSnd s (fun _ _ h _ _ _ hx => denotes_appAnn sA sB h hx) (fun _ _ h _ _ hT => denotesTy_appAnn sA sB h hT)

/-- `Der.lamAnn`. -/
def lamAnn (l₁ l₂ : Nat) {A A' e t : Tm m} {B B' b : Tm (m + 1)} (sA : Interp M Γ A A' (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B' (.sort l₂)) (s : Interp M Γ e (.lam l₁ l₂ A B b) t) :
    Interp M Γ e (.lam l₁ l₂ A' B' b) t :=
  replaceSnd s (fun _ _ h _ _ _ hx => denotes_lamAnn sA sB h hx) (fun _ _ h _ _ hT => denotesTy_lamAnn sA sB h hT)

end Full

end SheafModel
