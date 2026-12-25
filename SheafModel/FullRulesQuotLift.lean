/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullRulesQuotBasic

/-!
# Soundness of the rules of `Quot.lift` in a full model

`quotLiftDF`, `quotLiftIota`: each rule takes the interpretations of its premises to the interpretation of its
conclusion, in a full model with the universe of propositions (`h0 : 0 < n`).

The `quotLift` arm of `Canon` asks, as a witness, that the value of the function respects the relation. This is
`lift_resp`: from an element of a code that the type `Tm.respTy l l₂ A r B f` denotes
(`∀ a b : A, r a b → f a = f b`), by inversion of the three `Π`-types and of the equality.

* `lift_denotesTy_pi_inv`, `lift_denotesTy_eq_inv`: a code that a `Π`-type or an equality denotes is the code of the
  former at values of the parts.
* `lift_pi_apply`: from an element of a code that a `Π`-type denotes and an element of the domain, an inhabited code
  that the codomain denotes at the extended valuation.
* `lift_resp_at` (at the stage itself), `lift_resp` (at every later stage, by restriction), `lift_resp_congr` (the
  property for a related relation and a related function).
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-! ## What the terms of the quotient denote -/

theorem lift_denotesTy_quot {m : Nat} {l : Nat} {A r : Tm m} (h0 : 0 < n) {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)} (hA : DenotesTy M A p ρ l A₀)
    (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀) :
    DenotesTy M (.quot l A r) p ρ l (M.quot.quot A₀ (M.relOf h0 r₀)) :=
  Or.inl (cl_of ⟨h0, A₀, r₀, hA, hr, rfl⟩)

/-- The class of an element, as an element of the quotient. -/
theorem lift_denotes_quotMk {m : Nat} {l : Nat} {A r a : Tm m} (h0 : 0 < n) {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)} {a₀ : (M.C.S p).El A₀}
    (hA : DenotesTy M A p ρ l A₀) (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀) (ha : Denotes M a p ρ l A₀ a₀) :
    Denotes M (.quotMk l A r a) p ρ l (M.quot.quot A₀ (M.relOf h0 r₀))
      ((M.C.S p).cast (M.C.resU_refl (M.quot.quot A₀ (M.relOf h0 r₀)))
        ((M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C a₀))) := by
  have h : Denotes M (.quotMk l A r a) p ρ l (M.C.resU (K.refl p) (M.quot.quot A₀ (M.relOf h0 r₀)))
      ((M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C a₀)) :=
    Or.inl (cl_of ⟨h0, A₀, r₀, a₀, hA, hr, ha, rfl⟩)
  exact elW_closed h (valueRel_cast _ _)

/-- **What `Quot.lift` denotes**, from the values of its parts and the property of the function. -/
theorem lift_denotes_quotLift {m : Nat} {l l₂ : Nat} {A r B f g e : Tm m} (h0 : 0 < n) {p : K.P}
    {ρ : Valuation M.C p m} {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)} {B₀ : (M.C.S p).U l₂}
    {F : (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax l l₂ = TypeTheory.imax l l₂) A₀ (constFamily M.C A₀ B₀))}
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (M.C.S q).El (M.C.resU h A₀)),
      (M.C.S q).El ((M.relOf h0 r₀).rel h a b) → (M.C.S q).Eqv _ ((M.pi.app rfl F).f h a) ((M.pi.app rfl F).f h b))
    {x₀ : (M.C.S p).El (M.quot.quot A₀ (M.relOf h0 r₀))}
    (hA : DenotesTy M A p ρ l A₀) (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀) (hB : DenotesTy M B p ρ l₂ B₀)
    (hF : Denotes M f p ρ _ (M.pi.pi rfl A₀ (constFamily M.C A₀ B₀)) F)
    (he : Denotes M e p ρ l (M.quot.quot A₀ (M.relOf h0 r₀)) x₀) :
    Denotes M (.quotLift l l₂ A r B f g e) p ρ l₂ (M.C.resU (K.refl p) B₀)
      ((M.quot.lift (M.relOf h0 r₀) B₀ (M.pi.app rfl F) hf).f (K.refl p) (atR M.C x₀)) :=
  Or.inl (cl_of ⟨h0, A₀, r₀, B₀, F, hf, x₀, hA, hr, hB, hF, he, rfl⟩)

/-! ## Inversion -/

/-- A code that a `Π`-type denotes is the `Π`-type of codes that the domain and the codomain denote. -/
theorem lift_denotesTy_pi_inv {m : Nat} {l₁ l₂ : Nat} {A : Tm m} {B : Tm (m + 1)} {p : K.P}
    {ρ : Valuation M.C p m} {ℓ : Nat} {T : (M.C.S p).U ℓ} (h : DenotesTy M (.pi l₁ l₂ A B) p ρ ℓ T) :
    ∃ (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ l₂), DenotesTy M A p ρ l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y)) ∧
      TyRel M.C ⟨TypeTheory.imax l₁ l₂, M.pi.pi rfl A₀ B₀⟩ ⟨ℓ, T⟩ := by
  cases h with
  | inl h =>
    obtain ⟨c, ⟨A₀, B₀, hA, hB, rfl⟩, r⟩ := h
    exact ⟨A₀, B₀, hA, hB, r⟩
  | inr h =>
    obtain ⟨_, a, ⟨c, ⟨A₀, B₀, hA, hB, rfl⟩, r⟩, _⟩ := h
    exact r.elim

/-- A code that an equality denotes is the equality of elements that the two sides denote. -/
theorem lift_denotesTy_eq_inv {m : Nat} {l : Nat} {A a b : Tm m} {p : K.P} {ρ : Valuation M.C p m} {ℓ : Nat}
    {T : (M.C.S p).U ℓ} (h : DenotesTy M (.eq l A a b) p ρ ℓ T) :
    ∃ (A₀ : (M.C.S p).U l) (x₀ y₀ : (M.C.S p).El A₀), DenotesTy M A p ρ l A₀ ∧ Denotes M a p ρ l A₀ x₀ ∧
      Denotes M b p ρ l A₀ y₀ ∧ TyRel M.C ⟨0, M.eq.eq A₀ x₀ y₀⟩ ⟨ℓ, T⟩ := by
  cases h with
  | inl h =>
    obtain ⟨c, ⟨A₀, x₀, y₀, hA, ha, hb, rfl⟩, r⟩ := h
    exact ⟨A₀, x₀, y₀, hA, ha, hb, r⟩
  | inr h =>
    obtain ⟨_, a, ⟨c, ⟨A₀, x₀, y₀, hA, ha, hb, rfl⟩, r⟩, _⟩ := h
    exact r.elim

/-- **From an element of a `Π`-type and an argument, an element of the codomain**: an inhabited code that the
codomain denotes at the valuation extended by the argument. -/
theorem lift_pi_apply {m : Nat} {l₁ l₂ : Nat} {A : Tm m} {B : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m}
    {ℓ : Nat} {T : (M.C.S p).U ℓ} (hT : DenotesTy M (.pi l₁ l₂ A B) p ρ ℓ T) (H : (M.C.S p).El T)
    {A₁ : (M.C.S p).U l₁} (hA : DenotesTy M A p ρ l₁ A₁) (y : (M.C.S p).El A₁) :
    ∃ T' : (M.C.S p).U l₂, DenotesTy M B p (extendValuation ρ ⟨l₁, A₁, y⟩) l₂ T' ∧
      Nonempty ((M.C.S p).El T') := by
  obtain ⟨A₀, B₀, hA₀, hB₀, e, c⟩ := lift_denotesTy_pi_inv hT
  change TypeTheory.imax l₁ l₂ = ℓ at e
  subst e
  have cA : (M.C.S p).CodeEq A₁ A₀ := denotesTy_functional (valuationRel_refl ρ) hA hA₀
  have c' : (M.C.S p).CodeEq T (M.pi.pi rfl A₀ B₀) := ((M.C.S p).codeEq_equiv _).symm c
  refine ⟨B₀.fam (K.refl p) (atR M.C ((M.C.S p).cast cA y)), ?_,
    ⟨(M.pi.app rfl ((M.C.S p).cast c' H)).f (K.refl p) (atR M.C ((M.C.S p).cast cA y))⟩⟩
  exact denotesTy_resp_env (valuationRel_trans (valuationRel_extendAt_refl ((M.C.S p).cast cA y))
    (valuationRel_extendValuation (valuationRel_refl ρ) (valueRel_iff.mpr (Related.symm (Related.cast cA y)))))
    (hB₀ p (K.refl p) _)

/-! ## The function of `Quot.lift` respects the relation -/

/-- **The value of the function respects the relation, at the stage itself**: from an element of a code that
`∀ a b : A, r a b → f a = f b` denotes. -/
theorem lift_resp_at {m : Nat} {l l₂ : Nat} {A r B f : Tm m} (h0 : 0 < n) {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)} {B₀ : (M.C.S p).U l₂}
    {F : (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax l l₂ = TypeTheory.imax l l₂) A₀ (constFamily M.C A₀ B₀))}
    (hA : DenotesTy M A p ρ l A₀) (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀) (hB : DenotesTy M B p ρ l₂ B₀)
    (hF : Denotes M f p ρ (TypeTheory.imax l l₂) (M.pi.pi rfl A₀ (constFamily M.C A₀ B₀)) F)
    {ℓ : Nat} {T : (M.C.S p).U ℓ} (hT : DenotesTy M (Tm.respTy l l₂ A r B f) p ρ ℓ T) (H : (M.C.S p).El T)
    (a b : (M.C.S p).El A₀) (pf : (M.C.S p).El ((M.relOf h0 r₀).rel (K.refl p) (atR M.C a) (atR M.C b))) :
    Related (M.C.S p) ((M.pi.app rfl F).f (K.refl p) (atR M.C a)) ((M.pi.app rfl F).f (K.refl p) (atR M.C b)) := by
  obtain ⟨T1, hT1, ⟨z1⟩⟩ := lift_pi_apply hT H hA a
  have hA1 : DenotesTy M A.wk p (extendValuation ρ ⟨l, A₀, a⟩) l A₀ := (denotesTy_wk A ρ _).mpr hA
  obtain ⟨T2, hT2, ⟨z2⟩⟩ := lift_pi_apply hT1 z1 hA1 b
  have hA2 : DenotesTy M A.wk.wk p (extendValuation (extendValuation ρ ⟨l, A₀, a⟩) ⟨l, A₀, b⟩) l A₀ :=
    (denotesTy_wk A.wk _ _).mpr hA1
  have hr2 : Denotes M r.wk.wk p (extendValuation (extendValuation ρ ⟨l, A₀, a⟩) ⟨l, A₀, b⟩) _
      (M.relCode h0 A₀) r₀ :=
    (denotes_wk r.wk _ _).mpr ((denotes_wk r ρ _).mpr hr)
  have hva : Denotes M (.var (Fin.succ fz)) p (extendValuation (extendValuation ρ ⟨l, A₀, a⟩) ⟨l, A₀, b⟩) l A₀ a :=
    Or.inl (cl_of rfl)
  have hvb : Denotes M (.var fz) p (extendValuation (extendValuation ρ ⟨l, A₀, a⟩) ⟨l, A₀, b⟩) l A₀ b :=
    Or.inl (cl_of rfl)
  obtain ⟨T3, hT3, ⟨z3⟩⟩ := lift_pi_apply hT2 z2 (denotesTy_relApp h0 hA2 hr2 hva hvb) pf
  obtain ⟨B', u, v, -, hu, hv, hrel⟩ := lift_denotesTy_eq_inv hT3
  have c : (M.C.S p).CodeEq T3 (M.eq.eq B' u v) := ((M.C.S p).codeEq_equiv _).symm (tyRel_iff.mp hrel)
  have huv : (M.C.S p).Eqv B' u v := M.eq.eq_elim ((M.C.S p).cast c z3)
  have hA3 := (denotesTy_wk A.wk.wk _ ⟨0, _, pf⟩).mpr hA2
  have hB3 := (denotesTy_wk B.wk.wk _ ⟨0, _, pf⟩).mpr ((denotesTy_wk B.wk _ ⟨l, A₀, b⟩).mpr
    ((denotesTy_wk B ρ ⟨l, A₀, a⟩).mpr hB))
  have hF3 := (denotes_wk f.wk.wk _ ⟨0, _, pf⟩).mpr ((denotes_wk f.wk _ ⟨l, A₀, b⟩).mpr
    ((denotes_wk f ρ ⟨l, A₀, a⟩).mpr hF))
  have ha3 := denotes_app (B₀ := constFamily M.C A₀ B₀) (B := B.wk.wk.wk.wk) hA3
    (fun _ hs y => denotesTy_wk_extendAt hB3 hs y) hF3
    ((denotes_wk (.var (Fin.succ fz)) _ ⟨0, _, pf⟩).mpr hva)
  have hb3 := denotes_app (B₀ := constFamily M.C A₀ B₀) (B := B.wk.wk.wk.wk) hA3
    (fun _ hs y => denotesTy_wk_extendAt hB3 hs y) hF3
    ((denotes_wk (.var fz) _ ⟨0, _, pf⟩).mpr hvb)
  have ra := valueRel_iff.mp (denotes_functional (valuationRel_refl _) hu ha3)
  have rb := valueRel_iff.mp (denotes_functional (valuationRel_refl _) hv hb3)
  exact Related.trans (Related.symm ra) (Related.trans (Related.of_eqv huv) rb)

/-- **The value of the function respects the relation**: the property that the `quotLift` arm of `Canon` asks for,
from an inhabited code that `Tm.respTy l l₂ A r B f` denotes. -/
theorem lift_resp {m : Nat} {l l₂ : Nat} {A r B f : Tm m} (h0 : 0 < n) {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)} {B₀ : (M.C.S p).U l₂}
    {F : (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax l l₂ = TypeTheory.imax l l₂) A₀ (constFamily M.C A₀ B₀))}
    (hA : DenotesTy M A p ρ l A₀) (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀) (hB : DenotesTy M B p ρ l₂ B₀)
    (hF : Denotes M f p ρ (TypeTheory.imax l l₂) (M.pi.pi rfl A₀ (constFamily M.C A₀ B₀)) F)
    (hH : ∃ (ℓ : Nat) (T : (M.C.S p).U ℓ), DenotesTy M (Tm.respTy l l₂ A r B f) p ρ ℓ T ∧
      Nonempty ((M.C.S p).El T))
    {q : K.P} (hq : K.le q p) (a b : (M.C.S q).El (M.C.resU hq A₀))
    (pf : (M.C.S q).El ((M.relOf h0 r₀).rel hq a b)) :
    (M.C.S q).Eqv _ ((M.pi.app rfl F).f hq a) ((M.pi.app rfl F).f hq b) := by
  obtain ⟨ℓ, T, hT, ⟨H⟩⟩ := hH
  have cA : CodeAlong M.C hq A₀ (M.C.resU hq A₀) := (M.C.S q).codeEq_refl _
  have cR := M.relCode_along h0 hq cA
  have cFam : FamilyAlong M.C hq (constFamily M.C A₀ B₀) (constFamily M.C (M.C.resU hq A₀) (M.C.resU hq B₀)) :=
    fun h' _ _ _ => ((M.C.S _).codeEq_equiv _).symm (M.C.resU_trans hq h' B₀)
  have cP := M.pi.pi_along hq (rfl : TypeTheory.imax l l₂ = TypeTheory.imax l l₂) cA cFam
  have hρ := valuationRel_refl (restrictValuation hq ρ)
  have hrq := elW_closed (denotes_res hq hρ hr) (valueRel_cast cR _)
  have hFq := elW_closed (denotes_res hq hρ hF) (valueRel_cast cP _)
  have cRel := M.relOf_along h0 hq cA r₀ _ (Related.cast cR _) (K.refl q) a b (atR M.C a) (atR M.C b)
    (Related.cast _ _) (Related.cast _ _)
  have main := lift_resp_at h0 (denotesTy_res hq hρ hA) hrq (denotesTy_res hq hρ hB) hFq
    (denotesTy_res hq hρ hT) (M.C.resEl hq H) a b ((M.C.S q).cast cRel pf)
  have na := M.pi.app_along hq rfl cA cFam F _ (Related.cast cP _) (K.refl q) a (atR M.C a) (Related.cast _ _)
  have nb := M.pi.app_along hq rfl cA cFam F _ (Related.cast cP _) (K.refl q) b (atR M.C b) (Related.cast _ _)
  exact Related.eqv (Related.trans na (Related.trans main (Related.symm nb)))

/-- The property for a related relation and a related function. -/
theorem lift_resp_congr (h0 : 0 < n) {p : K.P} {l l₂ : Nat} {A₀ : (M.C.S p).U l}
    {r₀ r₀' : (M.C.S p).El (M.relCode h0 A₀)} {B₀ : (M.C.S p).U l₂}
    {F F' : (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax l l₂ = TypeTheory.imax l l₂) A₀ (constFamily M.C A₀ B₀))}
    (rr : Related (M.C.S p) r₀ r₀') (rF : Related (M.C.S p) F F')
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (M.C.S q).El (M.C.resU h A₀)),
      (M.C.S q).El ((M.relOf h0 r₀).rel h a b) → (M.C.S q).Eqv _ ((M.pi.app rfl F).f h a) ((M.pi.app rfl F).f h b))
    {q : K.P} (hq : K.le q p) (a b : (M.C.S q).El (M.C.resU hq A₀))
    (pf : (M.C.S q).El ((M.relOf h0 r₀').rel hq a b)) :
    (M.C.S q).Eqv _ ((M.pi.app rfl F').f hq a) ((M.pi.app rfl F').f hq b) := by
  have cRel := M.relOf_along h0 (K.refl p) (codeAlong_refl ((M.C.S p).codeEq_refl A₀)) r₀ r₀' (elAlong_refl rr)
    hq a b a b (Related.refl a) (Related.refl b)
  have h1 := hf hq a b ((M.C.S q).cast (((M.C.S q).codeEq_equiv _).symm cRel) pf)
  have na := M.pi.app_related rfl F F' ((M.C.S p).codeEq_refl A₀) rF hq a a (Related.refl a)
  have nb := M.pi.app_related rfl F F' ((M.C.S p).codeEq_refl A₀) rF hq b b (Related.refl b)
  exact Related.eqv (Related.trans (Related.symm na) (Related.trans (Related.of_eqv h1) nb))

/-! ## Relations of the values -/

/-- Related relations give equal quotients. -/
theorem lift_quot_codeEq (h0 : 0 < n) {p : K.P} {l : Nat} {A₀ : (M.C.S p).U l}
    {r₀ r₀' : (M.C.S p).El (M.relCode h0 A₀)} (rr : Related (M.C.S p) r₀ r₀') :
    (M.C.S p).CodeEq (M.quot.quot A₀ (M.relOf h0 r₀)) (M.quot.quot A₀ (M.relOf h0 r₀')) :=
  codeEq_of_along_refl (M.quot.quot_along (K.refl p) (codeAlong_refl ((M.C.S p).codeEq_refl A₀))
    (M.relOf_along h0 (K.refl p) (codeAlong_refl ((M.C.S p).codeEq_refl A₀)) r₀ r₀' (elAlong_refl rr)))

/-- **Congruence of the lift**: related relations, functions and arguments give related values. -/
theorem lift_lift_related (h0 : 0 < n) {p : K.P} {l l₂ : Nat} {A₀ : (M.C.S p).U l}
    {r₀ r₀' : (M.C.S p).El (M.relCode h0 A₀)} {B₀ : (M.C.S p).U l₂}
    {F F' : (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax l l₂ = TypeTheory.imax l l₂) A₀ (constFamily M.C A₀ B₀))}
    (rr : Related (M.C.S p) r₀ r₀') (rF : Related (M.C.S p) F F')
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (M.C.S q).El (M.C.resU h A₀)),
      (M.C.S q).El ((M.relOf h0 r₀).rel h a b) → (M.C.S q).Eqv _ ((M.pi.app rfl F).f h a) ((M.pi.app rfl F).f h b))
    (hf' : ∀ {q : K.P} (h : K.le q p) (a b : (M.C.S q).El (M.C.resU h A₀)),
      (M.C.S q).El ((M.relOf h0 r₀').rel h a b) →
        (M.C.S q).Eqv _ ((M.pi.app rfl F').f h a) ((M.pi.app rfl F').f h b))
    {x₀ : (M.C.S p).El (M.quot.quot A₀ (M.relOf h0 r₀))} {x₀' : (M.C.S p).El (M.quot.quot A₀ (M.relOf h0 r₀'))}
    (re : Related (M.C.S p) x₀ x₀') :
    Related (M.C.S p) ((M.quot.lift (M.relOf h0 r₀) B₀ (M.pi.app rfl F) hf).f (K.refl p) (atR M.C x₀))
      ((M.quot.lift (M.relOf h0 r₀') B₀ (M.pi.app rfl F') hf').f (K.refl p) (atR M.C x₀')) := by
  have cA : CodeAlong M.C (K.refl p) A₀ A₀ := codeAlong_refl ((M.C.S p).codeEq_refl A₀)
  have rf : FunctionAlong M.C (K.refl p) (M.pi.app rfl F) (M.pi.app rfl F') :=
    M.pi.app_along (K.refl p) rfl cA (familyAlong_refl _) F F' (elAlong_refl rF)
  exact M.quot.lift_along (K.refl p) @hf @hf' cA (M.relOf_along h0 (K.refl p) cA r₀ r₀' (elAlong_refl rr))
    (codeAlong_refl ((M.C.S p).codeEq_refl B₀)) rf (K.refl p) (atR M.C x₀) (atR M.C x₀') (atR_congr re)

/-- **The computation rule**: the lift at the class of an element is the value of the function. -/
theorem lift_cls_related {p : K.P} {l l₂ : Nat} {A₀ : (M.C.S p).U l} (R : KripkeRelation M.C A₀)
    (B₀ : (M.C.S p).U l₂) (f : KripkeFunction M.C A₀ (constFamily M.C A₀ B₀))
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (M.C.S q).El (M.C.resU h A₀)), (M.C.S q).El (R.rel h a b) →
      (M.C.S q).Eqv _ (f.f h a) (f.f h b)) (a₀ : (M.C.S p).El A₀) :
    Related (M.C.S p)
      ((M.quot.lift R B₀ f hf).f (K.refl p) (atR M.C ((M.C.S p).cast (M.C.resU_refl (M.quot.quot A₀ R))
        ((M.quot.cls A₀ R).f (K.refl p) (atR M.C a₀)))))
      (f.f (K.refl p) (atR M.C a₀)) :=
  Related.trans ⟨_, (M.quot.lift R B₀ f hf).resp (K.refl p)
      (Related.eqv (Related.trans (Related.symm (Related.cast _ _)) (Related.symm (Related.cast _ _))))⟩
    (Related.of_eqv (M.quot.lift_cls R B₀ f hf (K.refl p) (atR M.C a₀)))

/-! ## The data of the rules -/

variable {m : Nat} {Γ : Ctx m}

/-- A judgement at a `Π`-type is a judgement of elements: the type denotes an inhabited code. -/
theorem lift_interp_pi_inhabited {l₁ l₂ : Nat} {e₁ e₂ A : Tm m} {B : Tm (m + 1)}
    (s : Interp M Γ e₁ e₂ (.pi l₁ l₂ A B)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    ∃ (ℓ : Nat) (T : (M.C.S p).U ℓ), DenotesTy M (.pi l₁ l₂ A B) p ρ ℓ T ∧ Nonempty ((M.C.S p).El T) := by
  cases s with
  | el s => exact ⟨_, _, s.ty p ρ h, ⟨(s.val₁ p ρ h).2.2⟩⟩

/-- The type `A → B` of the function denotes the `Π`-type of the constant family. -/
theorem lift_den_piTy {l l₂ : Nat} {A₁ A₂ B₁ B₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l))
    (sB : Interp M Γ B₁ B₂ (.sort l₂)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    DenotesTy M (.pi l l₂ A₁ B₁.wk) p ρ (TypeTheory.imax l l₂)
      (M.pi.pi rfl (sA.code₁ p ρ h) (constFamily M.C (sA.code₁ p ρ h) (sB.code₁ p ρ h))) :=
  denotesTy_pi (B₀ := constFamily M.C (sA.code₁ p ρ h) (sB.code₁ p ρ h)) (sA.den_code₁ p ρ h)
    (fun _ hq y => denotesTy_wk_extendAt (sB.den_code₁ p ρ h) hq y)

/-- The relation, from the first side. -/
abbrev liftRel₁ {l : Nat} {A₁ A₂ r₁ r₂ : Tm m} (h0 : 0 < n) (sA : Interp M Γ A₁ A₂ (.sort l))
    (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    (M.C.S p).El (M.relCode h0 (sA.code₁ p ρ h)) :=
  sr.el₁ p ρ h _ (denotesTy_relTy h0 (sA.den_code₁ p ρ h))

/-- The relation, from the second side. -/
abbrev liftRel₂ {l : Nat} {A₁ A₂ r₁ r₂ : Tm m} (h0 : 0 < n) (sA : Interp M Γ A₁ A₂ (.sort l))
    (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    (M.C.S p).El (M.relCode h0 (sA.code₁ p ρ h)) :=
  sr.el₂ p ρ h _ (denotesTy_relTy h0 (sA.den_code₁ p ρ h))

/-- The function, from the first side. -/
abbrev liftFun₁ {l l₂ : Nat} {A₁ A₂ B₁ B₂ f₁ f₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l))
    (sB : Interp M Γ B₁ B₂ (.sort l₂)) (sf : Interp M Γ f₁ f₂ (.pi l l₂ A₁ B₁.wk)) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax l l₂ = TypeTheory.imax l l₂) (sA.code₁ p ρ h)
      (constFamily M.C (sA.code₁ p ρ h) (sB.code₁ p ρ h))) :=
  sf.el₁ p ρ h _ (lift_den_piTy sA sB p ρ h)

/-- The function, from the second side. -/
abbrev liftFun₂ {l l₂ : Nat} {A₁ A₂ B₁ B₂ f₁ f₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l))
    (sB : Interp M Γ B₁ B₂ (.sort l₂)) (sf : Interp M Γ f₁ f₂ (.pi l l₂ A₁ B₁.wk)) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax l l₂ = TypeTheory.imax l l₂) (sA.code₁ p ρ h)
      (constFamily M.C (sA.code₁ p ρ h) (sB.code₁ p ρ h))) :=
  sf.el₂ p ρ h _ (lift_den_piTy sA sB p ρ h)

/-- **The function of the first side respects the relation of the first side.** -/
theorem lift_resp₁ {l l₂ : Nat} {A₁ A₂ r₁ r₂ B₁ B₂ f₁ f₂ g : Tm m} (h0 : 0 < n)
    (sA : Interp M Γ A₁ A₂ (.sort l)) (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) (sB : Interp M Γ B₁ B₂ (.sort l₂))
    (sf : Interp M Γ f₁ f₂ (.pi l l₂ A₁ B₁.wk)) (sh : Interp M Γ g g (Tm.respTy l l₂ A₁ r₁ B₁ f₁)) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) {q : K.P} (hq : K.le q p)
    (a b : (M.C.S q).El (M.C.resU hq (sA.code₁ p ρ h)))
    (pf : (M.C.S q).El ((M.relOf h0 (liftRel₁ h0 sA sr p ρ h)).rel hq a b)) :
    (M.C.S q).Eqv _ ((M.pi.app rfl (liftFun₁ sA sB sf p ρ h)).f hq a)
      ((M.pi.app rfl (liftFun₁ sA sB sf p ρ h)).f hq b) :=
  lift_resp h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) (sB.den_code₁ p ρ h) (sf.den_el₁ p ρ h _ _)
    (lift_interp_pi_inhabited sh p ρ h) hq a b pf

/-- The function of the second side respects the relation of the second side. -/
theorem lift_resp₂ {l l₂ : Nat} {A₁ A₂ r₁ r₂ B₁ B₂ f₁ f₂ g : Tm m} (h0 : 0 < n)
    (sA : Interp M Γ A₁ A₂ (.sort l)) (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) (sB : Interp M Γ B₁ B₂ (.sort l₂))
    (sf : Interp M Γ f₁ f₂ (.pi l l₂ A₁ B₁.wk)) (sh : Interp M Γ g g (Tm.respTy l l₂ A₁ r₁ B₁ f₁)) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) {q : K.P} (hq : K.le q p)
    (a b : (M.C.S q).El (M.C.resU hq (sA.code₁ p ρ h)))
    (pf : (M.C.S q).El ((M.relOf h0 (liftRel₂ h0 sA sr p ρ h)).rel hq a b)) :
    (M.C.S q).Eqv _ ((M.pi.app rfl (liftFun₂ sA sB sf p ρ h)).f hq a)
      ((M.pi.app rfl (liftFun₂ sA sB sf p ρ h)).f hq b) :=
  lift_resp_congr h0 (sr.el_rel p ρ h _ _) (sf.el_rel p ρ h _ _) (lift_resp₁ h0 sA sr sB sf sh p ρ h) hq a b pf

/-! ## The rules -/

/-- The argument of the lift, from the first side. -/
abbrev liftArg₁ {l : Nat} {A₁ A₂ r₁ r₂ q₁ q₂ : Tm m} (h0 : 0 < n) (sA : Interp M Γ A₁ A₂ (.sort l))
    (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) (sq : Interp M Γ q₁ q₂ (.quot l A₁ r₁)) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    (M.C.S p).El (M.quot.quot (sA.code₁ p ρ h) (M.relOf h0 (liftRel₁ h0 sA sr p ρ h))) :=
  sq.el₁ p ρ h _ (lift_denotesTy_quot h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _))

/-- The argument of the lift, from the second side, in the quotient by the relation of the second side. -/
abbrev liftArg₂ {l : Nat} {A₁ A₂ r₁ r₂ q₁ q₂ : Tm m} (h0 : 0 < n) (sA : Interp M Γ A₁ A₂ (.sort l))
    (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) (sq : Interp M Γ q₁ q₂ (.quot l A₁ r₁)) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    (M.C.S p).El (M.quot.quot (sA.code₁ p ρ h) (M.relOf h0 (liftRel₂ h0 sA sr p ρ h))) :=
  (M.C.S p).cast (lift_quot_codeEq h0 (sr.el_rel p ρ h _ _))
    (sq.el₂ p ρ h _ (lift_denotesTy_quot h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _)))

/-- `Der.quotLiftDF`. -/
def quotLiftDF (l l₂ : Nat) (h0 : 0 < n) {A₁ A₂ r₁ r₂ B₁ B₂ f₁ f₂ g q₁ q₂ : Tm m}
    (sA : Interp M Γ A₁ A₂ (.sort l)) (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) (sB : Interp M Γ B₁ B₂ (.sort l₂))
    (sf : Interp M Γ f₁ f₂ (.pi l l₂ A₁ B₁.wk)) (sh : Interp M Γ g g (Tm.respTy l l₂ A₁ r₁ B₁ f₁))
    (sq : Interp M Γ q₁ q₂ (.quot l A₁ r₁)) :
    Interp M Γ (.quotLift l l₂ A₁ r₁ B₁ f₁ g q₁) (.quotLift l l₂ A₂ r₂ B₂ f₂ g q₂) B₁ :=
  Interp.mk (fun p ρ h => M.C.resU (K.refl p) (sB.code₁ p ρ h))
    (fun p ρ h => (M.quot.lift (M.relOf h0 (liftRel₁ h0 sA sr p ρ h)) (sB.code₁ p ρ h)
      (M.pi.app rfl (liftFun₁ sA sB sf p ρ h)) (lift_resp₁ h0 sA sr sB sf sh p ρ h)).f (K.refl p)
      (atR M.C (liftArg₁ h0 sA sr sq p ρ h)))
    (fun p ρ h => (M.quot.lift (M.relOf h0 (liftRel₂ h0 sA sr p ρ h)) (sB.code₁ p ρ h)
      (M.pi.app rfl (liftFun₂ sA sB sf p ρ h)) (lift_resp₂ h0 sA sr sB sf sh p ρ h)).f (K.refl p)
      (atR M.C (liftArg₂ h0 sA sr sq p ρ h)))
    (fun p ρ h => tyW_closed (sB.den_code₁ p ρ h) (((M.C.S p).codeEq_equiv _).symm (M.C.resU_refl _)))
    (fun p ρ h => lift_denotes_quotLift h0 (lift_resp₁ h0 sA sr sB sf sh p ρ h) (sA.den_code₁ p ρ h)
      (sr.den_el₁ p ρ h _ _) (sB.den_code₁ p ρ h) (sf.den_el₁ p ρ h _ _) (sq.den_el₁ p ρ h _ _))
    (fun p ρ h => lift_denotes_quotLift h0 (lift_resp₂ h0 sA sr sB sf sh p ρ h) (sA.den_code₁₂ p ρ h)
      (sr.den_el₂ p ρ h _ _) (sB.den_code₁₂ p ρ h) (sf.den_el₂ p ρ h _ _)
      (elW_closed (sq.den_el₂ p ρ h _ _) (valueRel_cast _ _)))
    (fun p ρ h => lift_lift_related h0 (sr.el_rel p ρ h _ _) (sf.el_rel p ρ h _ _) _ _
      (Related.trans (sq.el_rel p ρ h _ _) (Related.cast _ _)))

/-- `Der.quotLiftIota`. -/
def quotLiftIota (l l₂ : Nat) (h0 : 0 < n) {A r B f g a : Tm m} (sA : Interp M Γ A A (.sort l))
    (sr : Interp M Γ r r (Tm.relTy l A)) (sB : Interp M Γ B B (.sort l₂)) (sf : Interp M Γ f f (.pi l l₂ A B.wk))
    (sh : Interp M Γ g g (Tm.respTy l l₂ A r B f)) (sa : Interp M Γ a a A) :
    Interp M Γ (.quotLift l l₂ A r B f g (.quotMk l A r a)) (.app l l₂ A B.wk f a) B :=
  Interp.mk (fun p ρ h => M.C.resU (K.refl p) (sB.code₁ p ρ h))
    (fun p ρ h => (M.quot.lift (M.relOf h0 (liftRel₁ h0 sA sr p ρ h)) (sB.code₁ p ρ h)
      (M.pi.app rfl (liftFun₁ sA sB sf p ρ h)) (lift_resp₁ h0 sA sr sB sf sh p ρ h)).f (K.refl p)
      (atR M.C ((M.C.S p).cast (M.C.resU_refl _)
        ((M.quot.cls (sA.code₁ p ρ h) (M.relOf h0 (liftRel₁ h0 sA sr p ρ h))).f (K.refl p)
          (atR M.C (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h)))))))
    (fun p ρ h => (M.pi.app rfl (liftFun₁ sA sB sf p ρ h)).f (K.refl p)
      (atR M.C (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h))))
    (fun p ρ h => tyW_closed (sB.den_code₁ p ρ h) (((M.C.S p).codeEq_equiv _).symm (M.C.resU_refl _)))
    (fun p ρ h => lift_denotes_quotLift h0 (lift_resp₁ h0 sA sr sB sf sh p ρ h) (sA.den_code₁ p ρ h)
      (sr.den_el₁ p ρ h _ _) (sB.den_code₁ p ρ h) (sf.den_el₁ p ρ h _ _)
      (lift_denotes_quotMk h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _)))
    (fun p ρ h => denotes_app (B₀ := constFamily M.C (sA.code₁ p ρ h) (sB.code₁ p ρ h)) (sA.den_code₁ p ρ h)
      (fun _ hq y => denotesTy_wk_extendAt (sB.den_code₁ p ρ h) hq y) (sf.den_el₁ p ρ h _ _)
      (sa.den_el₁ p ρ h _ _))
    (fun _ _ _ => lift_cls_related _ _ _ _ _)

end Full

end SheafModel
