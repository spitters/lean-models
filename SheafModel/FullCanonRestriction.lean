/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullDenotationBasic
import SheafModel.FullPull

/-!
# Restriction of the canonical values in a full model

The restriction of a canonical value of a term to a later stage is a value of the term there, at every valuation
related to the restricted one (`canon_res`). The proof is by induction on the term. The witnesses at the later stage
are the restrictions of the witnesses; the data that bind a variable are transported with `KripkeFamily.pull`,
`KripkeFunction.pull`, `KripkeSection.pull` and `StepSection.pull`, and the relation to the restricted value is the
clause `…_along` of the operation of the model.

* `ResIH`: the statement of `canon_res` for one term, the induction hypothesis.
* `tyW_resp_env_of`, `elW_resp_env_of`: from the induction hypothesis of a term, its codes and elements are
  transported along related valuations.
* `binder_ty`, `binder_el`: the premises of a binder at the later stage.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-! ## Relations of restricted values -/

section Values

variable {C : KripkeCore.{v, w} K}

/-- An element at `q` related to the restriction of an element is related to its restriction as a value. -/
theorem semRel_el_res {p q : K.P} (hq : K.le q p) {ℓ : Nat} {T : (C.S p).U ℓ} {x : (C.S p).El T}
    {T₁ : (C.S q).U ℓ} {x₁ : (C.S q).El T₁} (r : Related (C.S q) (C.resEl hq x) x₁) :
    SemRel C (.el ℓ T₁ x₁) ((SemVal.el ℓ T x).res C hq) :=
  valueRel_iff.mpr (Related.symm r)

/-- A code at `q` equal to the restriction of a code is related to its restriction as a value. -/
theorem semRel_ty_res {p q : K.P} (hq : K.le q p) {ℓ : Nat} {T : (C.S p).U ℓ} {T₁ : (C.S q).U ℓ}
    (c : (C.S q).CodeEq (C.resU hq T) T₁) : SemRel C (.ty ℓ T₁) ((SemVal.ty ℓ T).res C hq) :=
  tyRel_iff.mpr (((C.S q).codeEq_equiv _).symm c)

/-- The restriction of an extended valuation is related to the extension by the restricted value. -/
theorem valuationRel_restrict_extend {p q : K.P} (hq : K.le q p) {m : Nat} {ρ : Valuation C p m}
    {ρ₁ : Valuation C q m} (hρ : ValuationRel (restrictValuation hq ρ) ρ₁) (w : Value C p) :
    ValuationRel (restrictValuation hq (extendValuation ρ w)) (extendValuation ρ₁ (restrictValue C hq w)) :=
  fcases (valueRel_refl _) hρ

/-- The valuation of a binder at a stage `s ≤ q ≤ p`, over a code `A₁` at `q` equal to the restriction of `A`: the
restriction in one step extended by the transported element is related to the restriction in two steps extended by
the element. -/
theorem valuationRel_pull {m : Nat} {p q s : K.P} (hq : K.le q p) (h' : K.le s q) {ρ : Valuation C p m}
    {ρ₁ : Valuation C q m} (hρ : ValuationRel (restrictValuation hq ρ) ρ₁) {ℓ : Nat} {A : (C.S p).U ℓ}
    {A₁ : (C.S q).U ℓ} (cA : CodeAlong C hq A A₁) (y : (C.S s).El (C.resU h' A₁)) :
    ValuationRel (extendValuation (restrictValuation (K.trans h' hq) ρ)
        ⟨ℓ, C.resU (K.trans h' hq) A, pullEl C hq cA h' y⟩)
      (extendValuation (restrictValuation h' ρ₁) ⟨ℓ, C.resU h' A₁, y⟩) :=
  valuationRel_extendValuation
    (valuationRel_trans (valuationRel_symm (valuationRel_restrictValuation_trans hq h' ρ))
      (valuationRel_restrictValuation h' hρ))
    (valueRel_iff.mpr (Related.symm (pullEl_related C hq cA h' y)))

end Values

/-! ## Consequences of the induction hypothesis -/

/-- The statement of `canon_res` for one term. -/
def ResIH (M : FullModelCore.{v, w} Goal K n) {m : Nat} (e : Tm m) : Prop :=
  ∀ {p q : K.P} (hq : K.le q p) {ρ : Valuation M.C p m} {ρ₁ : Valuation M.C q m},
    ValuationRel (restrictValuation hq ρ) ρ₁ → ∀ {c : SemVal M.C p},
    Canon M e p ρ c → cl M.C (Canon M e q ρ₁) (c.res M.C hq)

/-- The codes of a term are transported along related valuations. -/
theorem tyW_resp_env_of {m : Nat} {e : Tm m} (ih : ResIH M e) {p : K.P} {ρ ρ' : Valuation M.C p m}
    (hρ : ValuationRel ρ ρ') {ℓ : Nat} {T : (M.C.S p).U ℓ} (h : tyW M (Canon M e p ρ) ℓ T) :
    tyW M (Canon M e p ρ') ℓ T :=
  tyW_closed (tyW_res (K.refl p)
    (fun _ hc => ih (K.refl p) (valuationRel_trans (valuationRel_restrictValuation_refl ρ) hρ) hc) h)
    (M.C.resU_refl T)

/-- The elements of a term are transported along related valuations. -/
theorem elW_resp_env_of {m : Nat} {e : Tm m} (ih : ResIH M e) {p : K.P} {ρ ρ' : Valuation M.C p m}
    (hρ : ValuationRel ρ ρ') {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T}
    (h : elW M (Canon M e p ρ) ℓ T x) : elW M (Canon M e p ρ') ℓ T x :=
  elW_closed (elW_res (K.refl p)
    (fun _ hc => ih (K.refl p) (valuationRel_trans (valuationRel_restrictValuation_refl ρ) hρ) hc) h)
    (valueRel_iff.mpr (M.C.resEl_refl_related x))

/-- The premise of the codomain of a binder at the later stage, for the transported family. -/
theorem binder_ty {m : Nat} {B : Tm (m + 1)} (ih : ResIH M B) {p q : K.P} (hq : K.le q p)
    {ρ : Valuation M.C p m} {ρ₁ : Valuation M.C q m} (hρ : ValuationRel (restrictValuation hq ρ) ρ₁)
    {l₁ l₂ : Nat} {A₀ : (M.C.S p).U l₁} {A₁ : (M.C.S q).U l₁} (cA : CodeAlong M.C hq A₀ A₁)
    {B₀ : KripkeFamily M.C A₀ l₂}
    (hB : ∀ (q' : K.P) (hq' : K.le q' p) (y : (M.C.S q').El (M.C.resU hq' A₀)),
      tyW M (Canon M B q' (extendValuation (restrictValuation hq' ρ) ⟨l₁, M.C.resU hq' A₀, y⟩)) l₂
        (B₀.fam hq' y)) :
    ∀ (s : K.P) (h' : K.le s q) (y : (M.C.S s).El (M.C.resU h' A₁)),
      tyW M (Canon M B s (extendValuation (restrictValuation h' ρ₁) ⟨l₁, M.C.resU h' A₁, y⟩)) l₂
        ((B₀.pull hq cA).fam h' y) :=
  fun s h' y => tyW_resp_env_of ih (valuationRel_pull hq h' hρ cA y)
    (hB s (K.trans h' hq) (pullEl M.C hq cA h' y))

/-- The premise of the body of a binder at the later stage, for the transported function. -/
theorem binder_el {m : Nat} {b : Tm (m + 1)} (ih : ResIH M b) {p q : K.P} (hq : K.le q p)
    {ρ : Valuation M.C p m} {ρ₁ : Valuation M.C q m} (hρ : ValuationRel (restrictValuation hq ρ) ρ₁)
    {l₁ l₂ : Nat} {A₀ : (M.C.S p).U l₁} {A₁ : (M.C.S q).U l₁} (cA : CodeAlong M.C hq A₀ A₁)
    {B₀ : KripkeFamily M.C A₀ l₂} {f : KripkeFunction M.C A₀ B₀}
    (hf : ∀ (q' : K.P) (hq' : K.le q' p) (y : (M.C.S q').El (M.C.resU hq' A₀)),
      elW M (Canon M b q' (extendValuation (restrictValuation hq' ρ) ⟨l₁, M.C.resU hq' A₀, y⟩)) l₂
        (B₀.fam hq' y) (f.f hq' y)) :
    ∀ (s : K.P) (h' : K.le s q) (y : (M.C.S s).El (M.C.resU h' A₁)),
      elW M (Canon M b s (extendValuation (restrictValuation h' ρ₁) ⟨l₁, M.C.resU h' A₁, y⟩)) l₂
        ((B₀.pull hq cA).fam h' y) ((f.pull hq cA).f h' y) :=
  fun s h' y => elW_resp_env_of ih (valuationRel_pull hq h' hρ cA y)
    (hf s (K.trans h' hq) (pullEl M.C hq cA h' y))

/-! ## The relation of a quotient at the later stage -/

/-- The restriction of an element of `A → A → Prop`, an element of the relations on the restricted code. -/
def relRes (M : FullModelCore.{v, w} Goal K n) (h0 : 0 < n) {p q : K.P} (hq : K.le q p) {ℓ : Nat}
    {A₀ : (M.C.S p).U ℓ} (r₀ : (M.C.S p).El (M.relCode h0 A₀)) : (M.C.S q).El (M.relCode h0 (M.C.resU hq A₀)) :=
  (M.C.S q).cast (M.relCode_along h0 hq ((M.C.S q).codeEq_refl (M.C.resU hq A₀)) :
    (M.C.S q).CodeEq (M.C.resU hq (M.relCode h0 A₀)) (M.relCode h0 (M.C.resU hq A₀))) (M.C.resEl hq r₀)

theorem relRes_related (h0 : 0 < n) {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A₀ : (M.C.S p).U ℓ}
    (r₀ : (M.C.S p).El (M.relCode h0 A₀)) : Related (M.C.S q) (M.C.resEl hq r₀) (relRes M h0 hq r₀) :=
  Related.cast _ _

/-- The relation of the restricted element is the restriction of the relation. -/
theorem relRes_along (h0 : 0 < n) {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A₀ : (M.C.S p).U ℓ}
    (r₀ : (M.C.S p).El (M.relCode h0 A₀)) :
    RelationAlong M.C hq (M.relOf h0 r₀) (M.relOf h0 (relRes M h0 hq r₀)) :=
  M.relOf_along h0 hq ((M.C.S q).codeEq_refl (M.C.resU hq A₀)) r₀ (relRes M h0 hq r₀) (relRes_related h0 hq r₀)

/-- The restricted element is denoted by the term of the relation at the later stage. -/
theorem relRes_elW {m : Nat} {r : Tm m} (ih : ResIH M r) (h0 : 0 < n) {p q : K.P} (hq : K.le q p)
    {ρ : Valuation M.C p m} {ρ₁ : Valuation M.C q m} (hρ : ValuationRel (restrictValuation hq ρ) ρ₁) {ℓ : Nat}
    {A₀ : (M.C.S p).U ℓ} {r₀ : (M.C.S p).El (M.relCode h0 A₀)}
    (hr : elW M (Canon M r p ρ) _ (M.relCode h0 A₀) r₀) :
    elW M (Canon M r q ρ₁) _ (M.relCode h0 (M.C.resU hq A₀)) (relRes M h0 hq r₀) :=
  elW_closed (elW_res hq (fun _ hc => ih hq hρ hc) hr) (valueRel_iff.mpr (relRes_related h0 hq r₀))

/-- The code of the quotient at the later stage is the restriction of the code of the quotient. -/
theorem quotRes_code (h0 : 0 < n) {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A₀ : (M.C.S p).U ℓ}
    (r₀ : (M.C.S p).El (M.relCode h0 A₀)) :
    (M.C.S q).CodeEq (M.C.resU hq (M.quot.quot A₀ (M.relOf h0 r₀)))
      (M.quot.quot (M.C.resU hq A₀) (M.relOf h0 (relRes M h0 hq r₀))) :=
  M.quot.quot_along hq ((M.C.S q).codeEq_refl (M.C.resU hq A₀)) (relRes_along h0 hq r₀)

/-- The class of the restricted element is the restriction of the class. -/
theorem quotRes_cls (h0 : 0 < n) {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A₀ : (M.C.S p).U ℓ}
    (r₀ : (M.C.S p).El (M.relCode h0 A₀)) (a₀ : (M.C.S p).El A₀) :
    Related (M.C.S q) (M.C.resEl hq ((M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C a₀)))
      ((M.quot.cls (M.C.resU hq A₀) (M.relOf h0 (relRes M h0 hq r₀))).f (K.refl q)
        (atR M.C (M.C.resEl hq a₀))) :=
  Related.trans ⟨_, (M.quot.cls A₀ (M.relOf h0 r₀)).nat (K.refl p) hq (atR M.C a₀)⟩
    (M.quot.cls_along hq ((M.C.S q).codeEq_refl (M.C.resU hq A₀)) (relRes_along h0 hq r₀) (K.refl q) _ _
      (resR_atR_related M.C hq a₀ _ (Related.refl _)))

/-- The family of the codomain of the function of `Quot.lift` at the later stage. -/
theorem constFamily_res {p q : K.P} (hq : K.le q p) {ℓ ℓ₂ : Nat} (A₀ : (M.C.S p).U ℓ) (B₀ : (M.C.S p).U ℓ₂) :
    FamilyAlong M.C hq (constFamily M.C A₀ B₀) (constFamily M.C (M.C.resU hq A₀) (M.C.resU hq B₀)) :=
  fun h' _ _ _ => ((M.C.S _).codeEq_equiv _).symm (M.C.resU_trans hq h' B₀)

/-- The function of `Quot.lift` at the later stage respects the relation at the later stage. -/
theorem quotRes_resp (h0 : 0 < n) {p q : K.P} (hq : K.le q p) {ℓ ℓ₂ : Nat} {A₀ : (M.C.S p).U ℓ}
    (r₀ : (M.C.S p).El (M.relCode h0 A₀)) {B₀ : (M.C.S p).U ℓ₂}
    (F : (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax ℓ ℓ₂ = TypeTheory.imax ℓ ℓ₂) A₀ (constFamily M.C A₀ B₀)))
    (F₁ : (M.C.S q).El (M.pi.pi (rfl : TypeTheory.imax ℓ ℓ₂ = TypeTheory.imax ℓ ℓ₂) (M.C.resU hq A₀)
      (constFamily M.C (M.C.resU hq A₀) (M.C.resU hq B₀))))
    (rF : Related (M.C.S q) (M.C.resEl hq F) F₁)
    (hf : ∀ {s : K.P} (h : K.le s p) (a b : (M.C.S s).El (M.C.resU h A₀)),
      (M.C.S s).El ((M.relOf h0 r₀).rel h a b) →
      (M.C.S s).Eqv _ ((M.pi.app rfl F).f h a) ((M.pi.app rfl F).f h b))
    {s : K.P} (h' : K.le s q) (a b : (M.C.S s).El (M.C.resU h' (M.C.resU hq A₀)))
    (z : (M.C.S s).El ((M.relOf h0 (relRes M h0 hq r₀)).rel h' a b)) :
    (M.C.S s).Eqv _ ((M.pi.app rfl F₁).f h' a) ((M.pi.app rfl F₁).f h' b) := by
  have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
  have ra := pullEl_related M.C hq cA h' a
  have rb := pullEl_related M.C hq cA h' b
  have cR : (M.C.S s).CodeEq ((M.relOf h0 r₀).rel (K.trans h' hq) (pullEl M.C hq cA h' a) (pullEl M.C hq cA h' b))
      ((M.relOf h0 (relRes M h0 hq r₀)).rel h' a b) :=
    relRes_along h0 hq r₀ h' _ _ a b (Related.symm ra) (Related.symm rb)
  have e := hf (K.trans h' hq) (pullEl M.C hq cA h' a) (pullEl M.C hq cA h' b)
    ((M.C.S s).cast (((M.C.S s).codeEq_equiv _).symm cR) z)
  have fa : FunctionAlong M.C hq (M.pi.app rfl F) (M.pi.app rfl F₁) := M.pi.app_along hq rfl cA (constFamily_res hq A₀ B₀) F F₁ rF
  exact Related.eqv (Related.trans (Related.symm (fa h' _ a (Related.symm ra)))
    (Related.trans (Related.of_eqv e) (fa h' _ b (Related.symm rb))))

/-! ## Restriction -/

/-- **Restriction**: the restriction of a canonical value is a value at the later stage. -/
theorem canon_res {m : Nat} (e : Tm m) : ∀ {p q : K.P} (hq : K.le q p) {ρ : Valuation M.C p m}
    {ρ₁ : Valuation M.C q m}, ValuationRel (restrictValuation hq ρ) ρ₁ → ∀ {c : SemVal M.C p},
    Canon M e p ρ c → cl M.C (Canon M e q ρ₁) (c.res M.C hq) := by
  induction e with
  | var i =>
    intro p q hq ρ ρ₁ hρ c h
    obtain rfl := h
    exact ⟨.el (ρ₁ i).1 (ρ₁ i).2.1 (ρ₁ i).2.2, rfl, valueRel_symm (hρ i)⟩
  | sort l =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨hl, rfl⟩ := h
    exact ⟨.ty (l + 1) (M.univ.univ q l hl), ⟨hl, rfl⟩, semRel_ty_res hq (M.univ.univ_along hq hl)⟩
  | pi l₁ l₂ A B ihA ihB =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨A₀, B₀, hA, hB, rfl⟩ := h
    have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
    exact ⟨.ty (TypeTheory.imax l₁ l₂) (M.pi.pi rfl (M.C.resU hq A₀) (B₀.pull hq cA)),
      ⟨M.C.resU hq A₀, B₀.pull hq cA, tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        binder_ty (@ihB) hq hρ cA hB, rfl⟩,
      semRel_ty_res hq (M.pi.pi_along hq rfl cA (B₀.pull_along hq cA))⟩
  | lam l₁ l₂ A B b ihA ihB ihb =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨A₀, B₀, f, hA, hB, hf, rfl⟩ := h
    have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
    exact ⟨.el (TypeTheory.imax l₁ l₂) (M.pi.pi rfl (M.C.resU hq A₀) (B₀.pull hq cA))
        (M.pi.lam rfl (f.pull hq cA)),
      ⟨M.C.resU hq A₀, B₀.pull hq cA, f.pull hq cA, tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        binder_ty (@ihB) hq hρ cA hB, binder_el (@ihb) hq hρ cA hf, rfl⟩,
      semRel_el_res hq (M.pi.lam_along hq rfl cA (B₀.pull_along hq cA) f (f.pull hq cA)
        (f.pull_along hq cA))⟩
  | app l₁ l₂ A B f a ihA ihB ihf iha =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨A₀, B₀, F, y, hA, hB, hF, hy, rfl⟩ := h
    have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
    have cP : (M.C.S q).CodeEq (M.C.resU hq (M.pi.pi rfl A₀ B₀))
        (M.pi.pi (rfl : TypeTheory.imax l₁ l₂ = TypeTheory.imax l₁ l₂) (M.C.resU hq A₀) (B₀.pull hq cA)) :=
      M.pi.pi_along hq rfl cA (B₀.pull_along hq cA)
    exact ⟨.el l₂ ((B₀.pull hq cA).fam (K.refl q) (atR M.C (M.C.resEl hq y)))
        ((M.pi.app rfl ((M.C.S q).cast cP (M.C.resEl hq F))).f (K.refl q) (atR M.C (M.C.resEl hq y))),
      ⟨M.C.resU hq A₀, B₀.pull hq cA, (M.C.S q).cast cP (M.C.resEl hq F), M.C.resEl hq y,
        tyW_res hq (fun _ hc => ihA hq hρ hc) hA, binder_ty (@ihB) hq hρ cA hB,
        elW_closed (elW_res hq (fun _ hc => ihf hq hρ hc) hF) (valueRel_cast cP _),
        elW_res hq (fun _ hc => iha hq hρ hc) hy, rfl⟩,
      semRel_el_res hq (Related.trans ⟨_, (M.pi.app rfl F).nat (K.refl p) hq (atR M.C y)⟩
        (M.pi.app_along hq rfl cA (B₀.pull_along hq cA) F _ (Related.cast cP _) (K.refl q) _ _
          (resR_atR_related M.C hq y _ (Related.refl _))))⟩
  | nat =>
    intro p q hq ρ ρ₁ hρ c h
    obtain rfl := h
    exact ⟨.ty 1 (M.nat.natC q), rfl, semRel_ty_res hq (M.nat.nat_along hq)⟩
  | zero =>
    intro p q hq ρ ρ₁ hρ c h
    obtain rfl := h
    exact ⟨.el 1 (M.nat.natC q) (M.nat.zero q), rfl, semRel_el_res hq (M.nat.zero_along hq)⟩
  | succ e ihe =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨x₀, hx, rfl⟩ := h
    have cN : (M.C.S q).CodeEq (M.C.resU hq (M.nat.natC p)) (M.nat.natC q) := M.nat.nat_along hq
    exact ⟨.el 1 (M.C.resU (K.refl q) (M.nat.natC q))
        ((M.nat.succ q).f (K.refl q) (atR M.C ((M.C.S q).cast cN (M.C.resEl hq x₀)))),
      ⟨(M.C.S q).cast cN (M.C.resEl hq x₀),
        elW_closed (elW_res hq (fun _ hc => ihe hq hρ hc) hx) (valueRel_cast cN _), rfl⟩,
      semRel_el_res hq (Related.trans ⟨_, (M.nat.succ p).nat (K.refl p) hq (atR M.C x₀)⟩
        (M.nat.succ_along hq (K.refl q) _ _ (resR_atR_related M.C hq x₀ _ (Related.cast cN _))))⟩
  | natRec l C z s e ihC ihz ihs ihe =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨C₀, z₀, s₀, x₀, hC, hz, hs, hx, rfl⟩ := h
    have cN : CodeAlong M.C hq (M.nat.natC p) (M.nat.natC q) := M.nat.nat_along hq
    have cN' : (M.C.S q).CodeEq (M.C.resU hq (M.nat.natC p)) (M.nat.natC q) := cN
    have cZ : (M.C.S q).CodeEq (M.C.resU hq (C₀.at (M.nat.zero p))) ((C₀.pull hq cN).at (M.nat.zero q)) :=
      C₀.pull_at hq cN _ _ (M.nat.zero_along hq)
    refine ⟨.el l ((C₀.pull hq cN).fam (K.refl q) (atR M.C ((M.C.S q).cast cN' (M.C.resEl hq x₀))))
        ((M.nat.natRec (C₀.pull hq cN) ((M.C.S q).cast cZ (M.C.resEl hq z₀))
          (s₀.pull hq cN (M.nat.succ q) (M.nat.succ_along hq))).f (K.refl q)
          (atR M.C ((M.C.S q).cast cN' (M.C.resEl hq x₀)))),
      ⟨C₀.pull hq cN, (M.C.S q).cast cZ (M.C.resEl hq z₀), s₀.pull hq cN (M.nat.succ q) (M.nat.succ_along hq),
        (M.C.S q).cast cN' (M.C.resEl hq x₀), binder_ty (@ihC) hq hρ cN hC,
        elW_closed (elW_res hq (fun _ hc => ihz hq hρ hc) hz) (valueRel_cast cZ _), ?_,
        elW_closed (elW_res hq (fun _ hc => ihe hq hρ hc) hx) (valueRel_cast cN' _), rfl⟩, ?_⟩
    · intro s' h' k y
      exact elW_closed (elW_resp_env_of (@ihs)
          (valuationRel_extendValuation (valuationRel_pull hq h' hρ cN k) (valueRel_refl _))
          (hs s' (K.trans h' hq) (pullEl M.C hq cN h' k) y))
        (valueRel_iff.mpr (s₀.pull_f_related hq cN (M.nat.succ q) (M.nat.succ_along hq) h' k y))
    · exact semRel_el_res hq (Related.trans ⟨_, (M.nat.natRec C₀ z₀ s₀).nat (K.refl p) hq (atR M.C x₀)⟩
        (M.nat.natRec_along hq (C₀.pull_along hq cN) (Related.cast cZ _)
          (s₀.pull_along hq cN (M.nat.succ q) (M.nat.succ_along hq)) (K.refl q) _ _
          (resR_atR_related M.C hq x₀ _ (Related.cast cN' _))))
  | letE A v b ihA ihv ihb =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨w, ℓ, T, x, hv, hb, rfl⟩ := h
    exact ⟨.el ℓ (M.C.resU hq T) (M.C.resEl hq x),
      ⟨restrictValue M.C hq w, ℓ, M.C.resU hq T, M.C.resEl hq x, elW_res hq (fun _ hc => ihv hq hρ hc) hv,
        elW_res hq (fun _ hc => ihb hq (valuationRel_restrict_extend hq hρ w) hc) hb, rfl⟩,
      semRel_refl _⟩
  | eq l A a b ihA iha ihb =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨A₀, x₀, y₀, hA, hx, hy, rfl⟩ := h
    exact ⟨.ty 0 (M.eq.eq (M.C.resU hq A₀) (M.C.resEl hq x₀) (M.C.resEl hq y₀)),
      ⟨M.C.resU hq A₀, M.C.resEl hq x₀, M.C.resEl hq y₀, tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        elW_res hq (fun _ hc => iha hq hρ hc) hx, elW_res hq (fun _ hc => ihb hq hρ hc) hy, rfl⟩,
      semRel_ty_res hq (M.eq.eq_along hq (Related.refl _) (Related.refl _))⟩
  | refl l A a ihA iha =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨A₀, x₀, hA, hx, rfl⟩ := h
    exact ⟨.el 0 (M.eq.eq (M.C.resU hq A₀) (M.C.resEl hq x₀) (M.C.resEl hq x₀))
        (M.eq.eq_intro ((M.C.S q).eqv_refl _ (M.C.resEl hq x₀))),
      ⟨M.C.resU hq A₀, M.C.resEl hq x₀, tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        elW_res hq (fun _ hc => iha hq hρ hc) hx, rfl⟩,
      semRel_el_res hq (related_of_prop (M.eq.eq_along hq (Related.refl _) (Related.refl _)) _ _)⟩
  | eqRec l₁ l A a C r b e ihA iha ihC ihr ihb ihe =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨ℓ, T, x, hr, rfl⟩ := h
    exact ⟨.el ℓ (M.C.resU hq T) (M.C.resEl hq x),
      ⟨ℓ, M.C.resU hq T, M.C.resEl hq x, elW_res hq (fun _ hc => ihr hq hρ hc) hr, rfl⟩, semRel_refl _⟩
  | sig l₁ l₂ A B ihA ihB =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨A₀, B₀, hA, hB, rfl⟩ := h
    have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
    exact ⟨.ty (max 1 (max l₁ l₂)) (M.sig.sig rfl (M.C.resU hq A₀) (B₀.pull hq cA)),
      ⟨M.C.resU hq A₀, B₀.pull hq cA, tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        binder_ty (@ihB) hq hρ cA hB, rfl⟩,
      semRel_ty_res hq (M.sig.sig_along hq rfl cA (B₀.pull_along hq cA))⟩
  | pair l₁ l₂ A B a b ihA ihB iha ihb =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨A₀, B₀, a₀, b₀, hA, hB, ha, hb, rfl⟩ := h
    have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
    have cb : (M.C.S q).CodeEq (M.C.resU hq (B₀.at a₀)) ((B₀.pull hq cA).at (M.C.resEl hq a₀)) :=
      B₀.pull_at hq cA a₀ _ (Related.refl _)
    exact ⟨.el (max 1 (max l₁ l₂)) (M.sig.sig rfl (M.C.resU hq A₀) (B₀.pull hq cA))
        (M.sig.pair rfl (M.C.resEl hq a₀) ((M.C.S q).cast cb (M.C.resEl hq b₀))),
      ⟨M.C.resU hq A₀, B₀.pull hq cA, M.C.resEl hq a₀, (M.C.S q).cast cb (M.C.resEl hq b₀),
        tyW_res hq (fun _ hc => ihA hq hρ hc) hA, binder_ty (@ihB) hq hρ cA hB,
        elW_res hq (fun _ hc => iha hq hρ hc) ha,
        elW_closed (elW_res hq (fun _ hc => ihb hq hρ hc) hb) (valueRel_cast cb _), rfl⟩,
      semRel_el_res hq (M.sig.pair_along hq rfl cA (B₀.pull_along hq cA) a₀ b₀ _ _ (Related.refl _)
        (Related.cast cb _))⟩
  | fst l₁ l₂ A B e ihA ihB ihe =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨A₀, B₀, P, hA, hB, hP, rfl⟩ := h
    have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
    have cP : (M.C.S q).CodeEq (M.C.resU hq (M.sig.sig rfl A₀ B₀))
        (M.sig.sig (rfl : max 1 (max l₁ l₂) = max 1 (max l₁ l₂)) (M.C.resU hq A₀) (B₀.pull hq cA)) :=
      M.sig.sig_along hq rfl cA (B₀.pull_along hq cA)
    exact ⟨.el l₁ (M.C.resU hq A₀) (M.sig.fst rfl ((M.C.S q).cast cP (M.C.resEl hq P))),
      ⟨M.C.resU hq A₀, B₀.pull hq cA, (M.C.S q).cast cP (M.C.resEl hq P),
        tyW_res hq (fun _ hc => ihA hq hρ hc) hA, binder_ty (@ihB) hq hρ cA hB,
        elW_closed (elW_res hq (fun _ hc => ihe hq hρ hc) hP) (valueRel_cast cP _), rfl⟩,
      semRel_el_res hq (M.sig.fst_along hq rfl cA (B₀.pull_along hq cA) P _ (Related.cast cP _))⟩
  | snd l₁ l₂ A B e ihA ihB ihe =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨A₀, B₀, P, hA, hB, hP, rfl⟩ := h
    have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
    have cP : (M.C.S q).CodeEq (M.C.resU hq (M.sig.sig rfl A₀ B₀))
        (M.sig.sig (rfl : max 1 (max l₁ l₂) = max 1 (max l₁ l₂)) (M.C.resU hq A₀) (B₀.pull hq cA)) :=
      M.sig.sig_along hq rfl cA (B₀.pull_along hq cA)
    exact ⟨.el l₂ ((B₀.pull hq cA).at (M.sig.fst rfl ((M.C.S q).cast cP (M.C.resEl hq P))))
        (M.sig.snd rfl ((M.C.S q).cast cP (M.C.resEl hq P))),
      ⟨M.C.resU hq A₀, B₀.pull hq cA, (M.C.S q).cast cP (M.C.resEl hq P),
        tyW_res hq (fun _ hc => ihA hq hρ hc) hA, binder_ty (@ihB) hq hρ cA hB,
        elW_closed (elW_res hq (fun _ hc => ihe hq hρ hc) hP) (valueRel_cast cP _), rfl⟩,
      semRel_el_res hq (M.sig.snd_along hq rfl cA (B₀.pull_along hq cA) P _ (Related.cast cP _))⟩
  | quot l A r ihA ihr =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨h0, A₀, r₀, hA, hr, rfl⟩ := h
    exact ⟨.ty l (M.quot.quot (M.C.resU hq A₀) (M.relOf h0 (relRes M h0 hq r₀))),
      ⟨h0, M.C.resU hq A₀, relRes M h0 hq r₀, tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        relRes_elW (@ihr) h0 hq hρ hr, rfl⟩,
      semRel_ty_res hq (quotRes_code h0 hq r₀)⟩
  | quotMk l A r a ihA ihr iha =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨h0, A₀, r₀, a₀, hA, hr, ha, rfl⟩ := h
    exact ⟨.el l (M.C.resU (K.refl q) (M.quot.quot (M.C.resU hq A₀) (M.relOf h0 (relRes M h0 hq r₀))))
        ((M.quot.cls (M.C.resU hq A₀) (M.relOf h0 (relRes M h0 hq r₀))).f (K.refl q)
          (atR M.C (M.C.resEl hq a₀))),
      ⟨h0, M.C.resU hq A₀, relRes M h0 hq r₀, M.C.resEl hq a₀, tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        relRes_elW (@ihr) h0 hq hρ hr, elW_res hq (fun _ hc => iha hq hρ hc) ha, rfl⟩,
      semRel_el_res hq (quotRes_cls h0 hq r₀ a₀)⟩
  | quotSound l A r a b e ihA ihr iha ihb ihe =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨h0, A₀, r₀, a₀, b₀, w, hA, hr, ha, hb, rfl⟩ := h
    have cE : (M.C.S q).CodeEq
        (M.C.resU hq (M.eq.eq (M.C.resU (K.refl p) (M.quot.quot A₀ (M.relOf h0 r₀)))
          ((M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C a₀))
          ((M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C b₀))))
        (M.eq.eq (M.C.resU (K.refl q) (M.quot.quot (M.C.resU hq A₀) (M.relOf h0 (relRes M h0 hq r₀))))
          ((M.quot.cls (M.C.resU hq A₀) (M.relOf h0 (relRes M h0 hq r₀))).f (K.refl q)
            (atR M.C (M.C.resEl hq a₀)))
          ((M.quot.cls (M.C.resU hq A₀) (M.relOf h0 (relRes M h0 hq r₀))).f (K.refl q)
            (atR M.C (M.C.resEl hq b₀)))) :=
      M.eq.eq_along hq (quotRes_cls h0 hq r₀ a₀) (quotRes_cls h0 hq r₀ b₀)
    exact ⟨.el 0 _ ((M.C.S q).cast cE (M.C.resEl hq w)),
      ⟨h0, M.C.resU hq A₀, relRes M h0 hq r₀, M.C.resEl hq a₀, M.C.resEl hq b₀,
        (M.C.S q).cast cE (M.C.resEl hq w), tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        relRes_elW (@ihr) h0 hq hρ hr, elW_res hq (fun _ hc => iha hq hρ hc) ha,
        elW_res hq (fun _ hc => ihb hq hρ hc) hb, rfl⟩,
      semRel_el_res hq (Related.cast cE _)⟩
  | quotLift l l₂ A r B f g e ihA ihr ihB ihf ihg ihe =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨h0, A₀, r₀, B₀, F, hf, x₀, hA, hr, hB, hF, hx, rfl⟩ := h
    have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
    have cB : CodeAlong M.C hq B₀ (M.C.resU hq B₀) := (M.C.S q).codeEq_refl _
    have cQ := quotRes_code h0 hq r₀
    have cP : (M.C.S q).CodeEq (M.C.resU hq (M.pi.pi rfl A₀ (constFamily M.C A₀ B₀)))
        (M.pi.pi (rfl : TypeTheory.imax l l₂ = TypeTheory.imax l l₂) (M.C.resU hq A₀)
          (constFamily M.C (M.C.resU hq A₀) (M.C.resU hq B₀))) :=
      M.pi.pi_along hq rfl cA (constFamily_res hq A₀ B₀)
    have hf₁ : ∀ {s : K.P} (h' : K.le s q) (a b : (M.C.S s).El (M.C.resU h' (M.C.resU hq A₀))),
        (M.C.S s).El ((M.relOf h0 (relRes M h0 hq r₀)).rel h' a b) →
        (M.C.S s).Eqv _ ((M.pi.app rfl ((M.C.S q).cast cP (M.C.resEl hq F))).f h' a)
          ((M.pi.app rfl ((M.C.S q).cast cP (M.C.resEl hq F))).f h' b) :=
      fun h' a b z => quotRes_resp h0 hq r₀ F _ (Related.cast cP _) hf h' a b z
    exact ⟨.el l₂ (M.C.resU (K.refl q) (M.C.resU hq B₀))
        ((M.quot.lift (M.relOf h0 (relRes M h0 hq r₀)) (M.C.resU hq B₀)
          (M.pi.app rfl ((M.C.S q).cast cP (M.C.resEl hq F))) hf₁).f (K.refl q)
          (atR M.C ((M.C.S q).cast cQ (M.C.resEl hq x₀)))),
      ⟨h0, M.C.resU hq A₀, relRes M h0 hq r₀, M.C.resU hq B₀, (M.C.S q).cast cP (M.C.resEl hq F), hf₁,
        (M.C.S q).cast cQ (M.C.resEl hq x₀), tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        relRes_elW (@ihr) h0 hq hρ hr, tyW_res hq (fun _ hc => ihB hq hρ hc) hB,
        elW_closed (elW_res hq (fun _ hc => ihf hq hρ hc) hF) (valueRel_cast cP _),
        elW_closed (elW_res hq (fun _ hc => ihe hq hρ hc) hx) (valueRel_cast cQ _), rfl⟩,
      semRel_el_res hq (Related.trans
        ⟨_, (M.quot.lift (M.relOf h0 r₀) B₀ (M.pi.app rfl F) hf).nat (K.refl p) hq (atR M.C x₀)⟩
        (M.quot.lift_along hq hf hf₁ cA (relRes_along h0 hq r₀) cB
          (M.pi.app_along hq rfl cA (constFamily_res hq A₀ B₀) F _ (Related.cast cP _)) (K.refl q) _ _
          (resR_atR_related M.C hq x₀ _ (Related.cast cQ _))))⟩
  | quotInd l A r β g e ihA ihr ihβ ihg ihe =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨h0, A₀, r₀, β₀, x₀, w, hA, hr, hβ, hx, rfl⟩ := h
    have cQ : CodeAlong M.C hq (M.quot.quot A₀ (M.relOf h0 r₀))
        (M.quot.quot (M.C.resU hq A₀) (M.relOf h0 (relRes M h0 hq r₀))) := quotRes_code h0 hq r₀
    have cQ' : (M.C.S q).CodeEq (M.C.resU hq (M.quot.quot A₀ (M.relOf h0 r₀)))
        (M.quot.quot (M.C.resU hq A₀) (M.relOf h0 (relRes M h0 hq r₀))) := cQ
    have cW : (M.C.S q).CodeEq (M.C.resU hq (β₀.at x₀))
        ((β₀.pull hq cQ).at ((M.C.S q).cast cQ' (M.C.resEl hq x₀))) :=
      β₀.pull_at hq cQ x₀ _ (Related.cast cQ' _)
    exact ⟨.el 0 _ ((M.C.S q).cast cW (M.C.resEl hq w)),
      ⟨h0, M.C.resU hq A₀, relRes M h0 hq r₀, β₀.pull hq cQ, (M.C.S q).cast cQ' (M.C.resEl hq x₀),
        (M.C.S q).cast cW (M.C.resEl hq w), tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        relRes_elW (@ihr) h0 hq hρ hr, binder_ty (@ihβ) hq hρ cQ hβ,
        elW_closed (elW_res hq (fun _ hc => ihe hq hρ hc) hx) (valueRel_cast cQ' _), rfl⟩,
      semRel_el_res hq (Related.cast cW _)⟩
  | sum l A B ihA ihB =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨h₀, A₀, B₀, hA, hB, rfl⟩ := h
    exact ⟨.ty l (M.sum.sum h₀ (M.C.resU hq A₀) (M.C.resU hq B₀)),
      ⟨h₀, M.C.resU hq A₀, M.C.resU hq B₀, tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        tyW_res hq (fun _ hc => ihB hq hρ hc) hB, rfl⟩,
      semRel_ty_res hq (M.sum.sum_along hq h₀ ((M.C.S q).codeEq_refl _) ((M.C.S q).codeEq_refl _))⟩
  | inl l A B a ihA ihB iha =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨h₀, A₀, B₀, a₀, hA, hB, ha, rfl⟩ := h
    have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
    have cB : CodeAlong M.C hq B₀ (M.C.resU hq B₀) := (M.C.S q).codeEq_refl _
    exact ⟨.el l (M.C.resU (K.refl q) (M.sum.sum h₀ (M.C.resU hq A₀) (M.C.resU hq B₀)))
        ((M.sum.inl h₀ (M.C.resU hq A₀) (M.C.resU hq B₀)).f (K.refl q) (atR M.C (M.C.resEl hq a₀))),
      ⟨h₀, M.C.resU hq A₀, M.C.resU hq B₀, M.C.resEl hq a₀, tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        tyW_res hq (fun _ hc => ihB hq hρ hc) hB, elW_res hq (fun _ hc => iha hq hρ hc) ha, rfl⟩,
      semRel_el_res hq (Related.trans ⟨_, (M.sum.inl h₀ A₀ B₀).nat (K.refl p) hq (atR M.C a₀)⟩
        (M.sum.inl_along hq h₀ cA cB (K.refl q) _ _ (resR_atR_related M.C hq a₀ _ (Related.refl _))))⟩
  | inr l A B b ihA ihB ihb =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨h₀, A₀, B₀, b₀, hA, hB, hb, rfl⟩ := h
    have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
    have cB : CodeAlong M.C hq B₀ (M.C.resU hq B₀) := (M.C.S q).codeEq_refl _
    exact ⟨.el l (M.C.resU (K.refl q) (M.sum.sum h₀ (M.C.resU hq A₀) (M.C.resU hq B₀)))
        ((M.sum.inr h₀ (M.C.resU hq A₀) (M.C.resU hq B₀)).f (K.refl q) (atR M.C (M.C.resEl hq b₀))),
      ⟨h₀, M.C.resU hq A₀, M.C.resU hq B₀, M.C.resEl hq b₀, tyW_res hq (fun _ hc => ihA hq hρ hc) hA,
        tyW_res hq (fun _ hc => ihB hq hρ hc) hB, elW_res hq (fun _ hc => ihb hq hρ hc) hb, rfl⟩,
      semRel_el_res hq (Related.trans ⟨_, (M.sum.inr h₀ A₀ B₀).nat (K.refl p) hq (atR M.C b₀)⟩
        (M.sum.inr_along hq h₀ cA cB (K.refl q) _ _ (resR_atR_related M.C hq b₀ _ (Related.refl _))))⟩
  | sumRec l l' A B C c₁ c₂ e ihA ihB ihC ihc₁ ihc₂ ihe =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨h₀, A₀, B₀, C₀, L, R, s₀, hA, hB, hC, hL, hR, hs, rfl⟩ := h
    have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
    have cB : CodeAlong M.C hq B₀ (M.C.resU hq B₀) := (M.C.S q).codeEq_refl _
    have cS : CodeAlong M.C hq (M.sum.sum h₀ A₀ B₀) (M.sum.sum h₀ (M.C.resU hq A₀) (M.C.resU hq B₀)) :=
      M.sum.sum_along hq h₀ cA cB
    have cS' : (M.C.S q).CodeEq (M.C.resU hq (M.sum.sum h₀ A₀ B₀))
        (M.sum.sum h₀ (M.C.resU hq A₀) (M.C.resU hq B₀)) := cS
    have hTL : ∀ {s : K.P} (h' : K.le s q) (y : (M.C.S s).El (M.C.resU h' (M.C.resU hq A₀))),
        (M.C.S s).CodeEq
          (C₀.fam (K.trans h' hq) ((M.sum.inl h₀ A₀ B₀).f (K.trans h' hq) (pullEl M.C hq cA h' y)))
          ((C₀.pull hq cS).fam h' ((M.sum.inl h₀ (M.C.resU hq A₀) (M.C.resU hq B₀)).f h' y)) :=
      fun h' y => C₀.resp_related _ _ (Related.trans
        (M.sum.inl_along hq h₀ cA cB h' _ y (Related.symm (pullEl_related M.C hq cA h' y)))
        (pullEl_related M.C hq cS h' _))
    have hTR : ∀ {s : K.P} (h' : K.le s q) (y : (M.C.S s).El (M.C.resU h' (M.C.resU hq B₀))),
        (M.C.S s).CodeEq
          (C₀.fam (K.trans h' hq) ((M.sum.inr h₀ A₀ B₀).f (K.trans h' hq) (pullEl M.C hq cB h' y)))
          ((C₀.pull hq cS).fam h' ((M.sum.inr h₀ (M.C.resU hq A₀) (M.C.resU hq B₀)).f h' y)) :=
      fun h' y => C₀.resp_related _ _ (Related.trans
        (M.sum.inr_along hq h₀ cA cB h' _ y (Related.symm (pullEl_related M.C hq cB h' y)))
        (pullEl_related M.C hq cS h' _))
    refine ⟨_, ⟨h₀, M.C.resU hq A₀, M.C.resU hq B₀, C₀.pull hq cS,
        L.pull hq cA (fun h a => (C₀.pull hq cS).fam h
          ((M.sum.inl h₀ (M.C.resU hq A₀) (M.C.resU hq B₀)).f h a)) hTL,
        R.pull hq cB (fun h b => (C₀.pull hq cS).fam h
          ((M.sum.inr h₀ (M.C.resU hq A₀) (M.C.resU hq B₀)).f h b)) hTR,
        (M.C.S q).cast cS' (M.C.resEl hq s₀), ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_⟩
    · exact tyW_res hq (fun _ hc => ihA hq hρ hc) hA
    · exact tyW_res hq (fun _ hc => ihB hq hρ hc) hB
    · exact binder_ty (@ihC) hq hρ cS hC
    · intro s' h' y
      exact elW_closed (elW_resp_env_of (@ihc₁) (valuationRel_pull hq h' hρ cA y)
          (hL s' (K.trans h' hq) (pullEl M.C hq cA h' y)))
        (valueRel_iff.mpr (L.pull_f_related hq cA _ hTL h' y))
    · intro s' h' y
      exact elW_closed (elW_resp_env_of (@ihc₂) (valuationRel_pull hq h' hρ cB y)
          (hR s' (K.trans h' hq) (pullEl M.C hq cB h' y)))
        (valueRel_iff.mpr (R.pull_f_related hq cB _ hTR h' y))
    · exact elW_closed (elW_res hq (fun _ hc => ihe hq hρ hc) hs) (valueRel_cast cS' _)
    · exact semRel_el_res hq (Related.trans ⟨_, (M.sum.sumRec h₀ C₀ L R).nat (K.refl p) hq (atR M.C s₀)⟩
        (M.sum.sumRec_along hq h₀ cA cB (C₀.pull_along hq cS) (L.pull_along hq cA _ hTL)
          (R.pull_along hq cB _ hTR) (K.refl q) _ _ (resR_atR_related M.C hq s₀ _ (Related.cast cS' _))))
  | unit l =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨h₀, rfl⟩ := h
    exact ⟨.ty l (M.unit.unit q h₀), ⟨h₀, rfl⟩, semRel_ty_res hq (M.unit.unit_along hq h₀)⟩
  | star l =>
    intro p q hq ρ ρ₁ hρ c h
    obtain ⟨h₀, rfl⟩ := h
    exact ⟨.el l (M.unit.unit q h₀) (M.unit.star q h₀), ⟨h₀, rfl⟩,
      semRel_el_res hq (M.unit.star_along hq h₀)⟩

end Full

end SheafModel
