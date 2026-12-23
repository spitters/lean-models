/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.Soundness
import SheafModel.SumPart

/-!
# From derivations to numbers

In the sheaf model for `Topology.friedman A` a derivation of `∃ k, a k = b k` gives a proof of `A`, provided that every solution of
`f k = g k` gives `A`, where `a` and `b` compute `f` and `g` at the numerals. With `A := ∃ k, f k = g k` the proviso is trivial, and
the result is a solution (`sigma01_of_valid`). For a statement `∀ x, ∃ y, a x y = b x y` there is one model for every `x`
(`pi02_of_valid`). This is the argument of H. Friedman, *Classically and intuitionistically provably recursive functions* (1978),
in a model.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {N : Nat}

section Transfer

variable {M : FragmentModel.{v, w} Goal K N}

/-- The numeral `k` denotes the number `k`. -/
theorem denotes_numeral_intro {m : Nat} {p : K.P} (ρ : Valuation M p m) (k : Nat) :
    Denotes M (numeral k) p ρ 1 (M.nat.natC p) (M.nat.natIn k) := by
  induction k with
  | zero => exact valueRel_refl _
  | succ k ih =>
    exact ⟨M.nat.natIn k, ih, valueRel_iff.mpr (Related.of_eqv (M.localSucc_num k))⟩

/-- A proof of an equation between natural numbers at a stage: related denotations of the two
sides. -/
theorem nat_eqv_of_denotesType_eq {m : Nat} {p : K.P} {ρ : Valuation M p m} {a b : Tm m}
    {C : (M.C.S p).U 0} (hC : DenotesType M (.eq 1 .nat a b) p ρ 0 C) (u : (M.C.S p).El C)
    (h1 : 1 < N) : ∃ x y : (M.C.S p).El (M.nat.natC p), Denotes M a p ρ 1 (M.nat.natC p) x ∧
      Denotes M b p ρ 1 (M.nat.natC p) y ∧ (M.C.S p).Eqv _ x y := by
  obtain ⟨_, c, ⟨h0, A₀, x₀, y₀, ⟨hN, cN, kN, cNA⟩, ha, hb, hv⟩, cc⟩ := hC
  have E0 := (M.C.S p).codeEq_equiv 0
  have cE : (M.C.S p).CodeEq (M.eqC A₀ x₀ y₀) C :=
    E0.trans (E0.symm (M.univOut_in h0 _))
      (E0.trans ((M.univ_eqv h0 _ _).mp (Related.eqv (valueRel_iff.mp hv))) cc)
  have r : (M.C.S p).Eqv A₀ x₀ y₀ := M.eq_elim ((M.C.S p).cast (E0.symm cE) u)
  have cA : (M.C.S p).CodeEq A₀ (M.nat.natC p) :=
    denotesType_functional (valuationRel_refl ρ) ⟨hN, cN, kN, cNA⟩ (Interpretation.denotesType_nat p ρ h1)
  exact ⟨_, _, denotes_resp_val _ ρ ha (valueRel_iff.mpr (Related.cast cA x₀)),
    denotes_resp_val _ ρ hb (valueRel_iff.mpr (Related.cast cA y₀)),
    Related.eqv (Related.trans (Related.symm (Related.cast cA x₀)) (Related.trans (Related.of_eqv r) (Related.cast cA y₀)))⟩

/-- The number that a computing term denotes: if `Γ ⊢ t ≡ numeral n : ℕ` in the fragment, every
denotation of `t` in the natural numbers at a valid valuation is related to the numeral `n`. -/
theorem nat_value_of_der {m : Nat} {Γ : Ctx m} {p : K.P} {ρ : Valuation M p m} (hρ : Valid M Γ p ρ)
    {t : Tm m} {n : Nat} (d : Der Γ t (numeral n) .nat) (hd : SheafModel.Der.InFragment N d)
    {x : (M.C.S p).El (M.nat.natC p)} (hx : Denotes M t p ρ 1 (M.nat.natC p) x) :
    (M.C.S p).Eqv _ x (M.nat.natIn n) := by
  have s := soundness M d hd p ρ hρ
  obtain ⟨_, _, _, x₂, _, _, k₂, _⟩ := s.1
  exact Related.eqv (valueRel_iff.mp (valueRel_trans (s.2 ρ (valuationRel_refl ρ) hx k₂)
    (valueRel_symm (denotes_numeral ρ n k₂))))

variable (B : BooleanCore Goal M.C)

include B in
/-- **The semantic core of the `Σ⁰₁` transfer, relative to `Goal`**: an element of the code of
`exEqTy a b` at a stage `p` of a model whose core is Boolean relative to `Goal` gives
`(Q → Goal) → Goal` for every `Q` whose A-translation follows from a proof, at some later stage `s`
and some number `j`, that `a j` and `b j` denote the same number. -/
theorem goal_of_denotesType_exEq {m : Nat} {p : K.P} {ρ : Valuation M p m} {a b : Tm (m + 1)}
    {T : (M.C.S p).U 0} (h1 : 1 < N) (hT : DenotesType M (exEqTy a b) p ρ 0 T) (x : (M.C.S p).El T)
    {Q : Prop}
    (hQ : ∀ (s : K.P) (hs : K.le s p) (j : Nat) (xa xb : (M.C.S s).El (M.nat.natC s)),
      Denotes M a s (extendValuation (restrictValuation hs ρ) ⟨1, M.nat.natC s, M.nat.natIn j⟩) 1 (M.nat.natC s) xa →
      Denotes M b s (extendValuation (restrictValuation hs ρ) ⟨1, M.nat.natC s, M.nat.natIn j⟩) 1 (M.nat.natC s) xb →
      (M.C.S s).Eqv _ xa xb → (Q → Goal) → Goal) : (Q → Goal) → Goal := by
  intro H
  have E0 := (M.C.S p).codeEq_equiv 0
  obtain ⟨A₀, B₀, hA, hB, cP⟩ := denotesType_pi0_inv hT
  obtain ⟨_, hl, cA⟩ := denotesType_sort hA
  let y : (M.C.S p).El A₀ := (M.C.S p).cast ((M.C.S p).codeEq_equiv 1 |>.symm cA)
    (M.univIn hl (B.bot p))
  let G : (M.C.S p).El (B₀.fam (K.refl p) (atRefl M y)) :=
    M.app ((M.C.S p).cast (E0.symm cP) x) (K.refl p) (atRefl M y)
  obtain ⟨A₁, B₁, hA₁, hB₁, cP₁⟩ := denotesType_pi0_inv (hB p (K.refl p) (atRefl M y))
  have hz : Nonempty ((M.C.S p).El A₁) := by
    obtain ⟨A₂, B₂, hA₂, hB₂, cP₂⟩ := denotesType_pi0_inv hA₁
    refine ⟨(M.C.S p).cast cP₂ (M.lam fun {q} hq w => B.unsquash ?_)⟩
    obtain ⟨A₃, B₃, hA₃, _, cP₃⟩ := denotesType_pi0_inv (hB₂ q hq w)
    refine ⟨(M.C.S q).cast cP₃ (M.lam fun {s} hs u => B.exfalso ?_ _)⟩
    have cA₂ : (M.C.S p).CodeEq A₂ (M.nat.natC p) :=
      denotesType_functional (valuationRel_refl _) hA₂ (Interpretation.denotesType_nat p _ h1)
    have cNq : (M.C.S q).CodeEq (M.C.resU hq A₂) (M.nat.natC q) :=
      (M.C.S q).codeEq_equiv 1 |>.trans (M.C.resU_congr hq cA₂) (M.nat.res_nat hq)
    obtain ⟨xa, xb, ka, kb, hab⟩ := nat_eqv_of_denotesType_eq (denotesType_res hs hA₃) u h1
    have hsq : K.le s p := K.trans hs hq
    let wS : (M.C.S s).El (M.nat.natC s) :=
      (M.C.S s).cast (M.nat.res_nat hs) (M.C.resEl hs ((M.C.S q).cast cNq w))
    refine B.bot_empty s (M.prf_local (B.bot s) _ (M.cov.dense (M.natCase wS).cov)
      fun s' hs' hm => B.exfalso (hm.elim fun mm => ?_) _)
    have sk := (M.natCase wS).num_spec s' hs' mm
    have hσ : ∀ (c : Tm (m + 1)) (xc : (M.C.S s).El (M.nat.natC s)),
        Denotes M (c.ren (Tm.liftR Fin.succ)) s
          (restrictValuation hs (extendValuation (restrictValuation hq (extendValuation (restrictValuation (K.refl p) ρ) ⟨1, M.C.resU (K.refl p) A₀, atRefl M y⟩))
            ⟨1, M.C.resU hq A₂, w⟩)) 1 (M.nat.natC s) xc →
        Denotes M c s' (extendValuation (restrictValuation (K.trans hs' hsq) ρ)
          ⟨1, M.nat.natC s', M.nat.natIn ((M.natCase wS).num s' hs' mm)⟩) 1 (M.nat.natC s')
          ((M.C.S s').cast (M.nat.res_nat hs') (M.C.resEl hs' xc)) := by
      intro c xc kc
      refine (denotes_ren c _ ?_).mp (denotes_resp_val _ _ (denotes_res _ kc hs')
        (valueRel_iff.mpr (Related.cast (M.nat.res_nat hs') _)))
      refine fcases ?_ (fun j => ?_)
      · exact valueRel_iff.mpr (Related.trans (M.C.resEl_related hs' (M.C.resEl_related hs (Related.cast cNq w)))
          (Related.trans (M.C.resEl_related hs' (Related.cast (M.nat.res_nat hs) _)) sk))
      · exact valueRel_trans (valueRel_restrictValue hs' (valueRel_trans (valueRel_restrictValue hs (valueRel_restrictValue hq
          (valueRel_restrictValue_refl (ρ j)))) (valueRel_restrictValue_trans hq hs (ρ j)))) (valueRel_restrictValue_trans hsq hs' (ρ j))
    exact hQ s' (K.trans hs' hsq) _ _ _ (hσ a xa ka) (hσ b xb kb)
      ((M.C.S s').cast_eqv _ (Related.eqv (M.C.resEl_related hs' (Related.of_eqv hab)))) H
  let z : (M.C.S p).El A₁ := B.unsquash hz
  let w' : (M.C.S p).El (B₁.fam (K.refl p) (atRefl M z)) :=
    M.app ((M.C.S p).cast (E0.symm cP₁) G) (K.refl p) (atRefl M z)
  obtain ⟨_, a', ka', cB⟩ := hB₁ p (K.refl p) (atRefl M z)
  have r : Related (M.C.S p) (M.univIn hl (B.bot p)) a' :=
    Related.trans (Related.cast _ _) (Related.trans (Related.cast _ _)
      (Related.trans (Related.symm (M.C.resEl_refl_related _)) (valueRel_iff.mp ka')))
  have cF : (M.C.S p).CodeEq (B.bot p) (B₁.fam (K.refl p) (atRefl M z)) :=
    E0.trans (E0.symm (M.univOut_in hl _)) (E0.trans ((M.univ_eqv hl _ _).mp (Related.eqv r)) cB)
  exact B.bot_empty p ((M.C.S p).cast (E0.symm cF) w')

include B in
/-- **Transfer of a derivable `Σ⁰₁` equation, up to the A-translation**, from a stage of a model
relative to `Goal` whose core is Boolean relative to `Goal`, with a valid valuation of
the context. -/
theorem exists_of_der {m : Nat} {Γ : Ctx m} (p : K.P) (ρ : Valuation M p m) (hρ : Valid M Γ p ρ)
    (h3 : 3 < N) {e : Tm m} {a b : Tm (m + 1)} (d : Der Γ e e (exEqTy a b)) (hd : SheafModel.Der.InFragment N d)
    (f g : Nat → Nat) (da : ∀ k, Der Γ (a.inst (numeral k)) (numeral (f k)) .nat)
    (hda : ∀ k, SheafModel.Der.InFragment N (da k)) (db : ∀ k, Der Γ (b.inst (numeral k)) (numeral (g k)) .nat)
    (hdb : ∀ k, SheafModel.Der.InFragment N (db k)) : ((∃ k, f k = g k) → Goal) → Goal := by
  have h1 : 1 < N := Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h3)
  obtain ⟨ℓ, T, x, _, hT, _, _, _⟩ := soundness_ext M p ρ hρ d hd
  have hT₀ : DenotesType M (exEqTy a b) p ρ ℓ T := hT
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, hv⟩, _⟩ := hT₀
  have e : ℓ = 0 := Nat.succ.inj (hv.elim fun h _ => h).symm
  subst e
  refine goal_of_denotesType_exEq B h1 hT x (fun s hs j xa xb ka kb hab n => ?_)
  have hτ : Valid M Γ s (restrictValuation hs ρ) := valid_res hs hρ
  have hi : ∀ (c : Tm (m + 1)) (xc : (M.C.S s).El (M.nat.natC s)),
      Denotes M c s (extendValuation (restrictValuation hs ρ) ⟨1, M.nat.natC s, M.nat.natIn j⟩) 1 (M.nat.natC s) xc →
      Denotes M (c.inst (numeral j)) s (restrictValuation hs ρ) 1 (M.nat.natC s) xc := fun c _ kc =>
    (denotes_inst c _ (restrictValuation hs ρ) (v := ⟨1, M.nat.natC s, M.nat.natIn j⟩) (denotes_numeral_intro _ _)).mpr kc
  exact M.nat.natIn_inj ((M.C.S s).eqv_trans ((M.C.S s).eqv_symm
    (nat_value_of_der hτ (da j) (hda j) (hi a xa ka)))
    ((M.C.S s).eqv_trans hab (nat_value_of_der hτ (db j) (hdb j) (hi b xb kb))))
    fun e => n ⟨j, e⟩

include B in
/-- **Transfer of a derivable `Π⁰₂` statement, up to the A-translation**: if the fragment derives
`∀ x : ℕ, ∃ y : ℕ, a x y = b x y` (impredicative `∃`) over a context with a valid valuation at a
stage of a model relative to `Goal` whose core is Boolean relative to `Goal`, and
`a k j`, `b k j` compute the numerals `f k j`, `g k j`, then `((∃ j, f k j = g k j) → Goal) → Goal`. -/
theorem pi02_of_der {m : Nat} {Γ : Ctx m} (p : K.P) (ρ : Valuation M p m) (hρ : Valid M Γ p ρ)
    (h3 : 3 < N) {e : Tm m} {a b : Tm (m + 2)} (d : Der Γ e e (.pi 1 0 .nat (exEqTy a b)))
    (hd : SheafModel.Der.InFragment N d) (f g : Nat → Nat → Nat)
    (da : ∀ k j, Der Γ (a.inst2 (numeral k) (numeral j)) (numeral (f k j)) .nat)
    (hda : ∀ k j, SheafModel.Der.InFragment N (da k j))
    (db : ∀ k j, Der Γ (b.inst2 (numeral k) (numeral j)) (numeral (g k j)) .nat)
    (hdb : ∀ k j, SheafModel.Der.InFragment N (db k j)) (k : Nat) : ((∃ j, f k j = g k j) → Goal) → Goal := by
  have h1 : 1 < N := Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h3)
  obtain ⟨ℓ, T, x, _, hT, _, _, _⟩ := soundness_ext M p ρ hρ d hd
  have hT₀ : DenotesType M (.pi 1 0 .nat (exEqTy a b)) p ρ ℓ T := hT
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, hv⟩, _⟩ := hT₀
  have e : ℓ = 0 := Nat.succ.inj (hv.elim fun h _ => h).symm
  subst e
  have E0 := (M.C.S p).codeEq_equiv 0
  obtain ⟨A₀, B₀, hA, hB, cP⟩ := denotesType_pi0_inv hT
  have cA : (M.C.S p).CodeEq A₀ (M.nat.natC p) := denotesType_functional (valuationRel_refl ρ) hA (Interpretation.denotesType_nat p ρ h1)
  let y : (M.C.S p).El A₀ := (M.C.S p).cast ((M.C.S p).codeEq_equiv 1 |>.symm cA) (M.nat.natIn k)
  refine goal_of_denotesType_exEq B h1 (hB p (K.refl p) (atRefl M y))
    (M.app ((M.C.S p).cast (E0.symm cP) x) (K.refl p) (atRefl M y))
    (fun s hs j xa xb ka kb hab n => ?_)
  have hτ : Valid M Γ s (restrictValuation hs ρ) := valid_res hs hρ
  have hi : ∀ (c : Tm (m + 2)) (xc : (M.C.S s).El (M.nat.natC s)),
      Denotes M c s (extendValuation (restrictValuation hs (extendValuation (restrictValuation (K.refl p) ρ) ⟨1, M.C.resU (K.refl p) A₀, atRefl M y⟩))
        ⟨1, M.nat.natC s, M.nat.natIn j⟩) 1 (M.nat.natC s) xc →
      Denotes M (c.inst2 (numeral k) (numeral j)) s (restrictValuation hs ρ) 1 (M.nat.natC s) xc := by
    intro c xc kc
    refine (denotes_subst c _ ?_).mpr kc
    refine fcases (denotes_numeral_intro _ _) (fcases ?_ (fun i => ?_))
    · exact denotes_resp_val _ _ (denotes_numeral_intro _ k) (valueRel_iff.mpr
        (Related.trans (Related.symm (related_resEl_natIn hs k))
          (M.C.resEl_related hs (Related.trans (Related.cast _ _) (Related.cast _ _)))))
    · exact valueRel_restrictValue hs (valueRel_symm (valueRel_restrictValue_refl (ρ i)))
  exact M.nat.natIn_inj ((M.C.S s).eqv_trans ((M.C.S s).eqv_symm
    (nat_value_of_der hτ (da k j) (hda k j) (hi a xa ka)))
    ((M.C.S s).eqv_trans hab (nat_value_of_der hτ (db k j) (hdb k j) (hi b xb kb))))
    fun e => n ⟨j, e⟩

end Transfer

/-! ## Through the A-translation -/

section KTransfer

variable {K : BasePreorder.{v}} {N : Nat}

/-- **A derivable `Σ⁰₁` statement is true**, by a model relative to that statement with a valid valuation of the
context. -/
theorem sigma01_of_valid {f g : Nat → Nat} {M : FragmentModel.{v, w} (∃ k, f k = g k) K N}
    (B : BooleanCore (∃ k, f k = g k) M.C) {m : Nat} {Γ : Ctx m} (p : K.P)
    (ρ : Valuation M p m) (hρ : Valid M Γ p ρ) (h3 : 3 < N) {e : Tm m} {a b : Tm (m + 1)}
    (d : Der Γ e e (exEqTy a b)) (hd : SheafModel.Der.InFragment N d)
    (da : ∀ k, Der Γ (a.inst (numeral k)) (numeral (f k)) .nat)
    (hda : ∀ k, SheafModel.Der.InFragment N (da k))
    (db : ∀ k, Der Γ (b.inst (numeral k)) (numeral (g k)) .nat)
    (hdb : ∀ k, SheafModel.Der.InFragment N (db k)) : ∃ k, f k = g k :=
  exists_of_der B p ρ hρ h3 d hd f g da hda db hdb id

/-- **A derivable `Π⁰₂` statement is true**, by one model for every `k`. -/
theorem pi02_of_valid {f g : Nat → Nat → Nat}
    (M : ∀ k, FragmentModel.{v, w} (∃ j, f k j = g k j) K N)
    (B : ∀ k, BooleanCore (∃ j, f k j = g k j) (M k).C) {m : Nat} {Γ : Ctx m} (p : Nat → K.P)
    (ρ : ∀ k, Valuation (M k) (p k) m) (hρ : ∀ k, Valid (M k) Γ (p k) (ρ k)) (h3 : 3 < N) {e : Tm m}
    {a b : Tm (m + 2)} (d : Der Γ e e (.pi 1 0 .nat (exEqTy a b))) (hd : SheafModel.Der.InFragment N d)
    (da : ∀ k j, Der Γ (a.inst2 (numeral k) (numeral j)) (numeral (f k j)) .nat)
    (hda : ∀ k j, SheafModel.Der.InFragment N (da k j))
    (db : ∀ k j, Der Γ (b.inst2 (numeral k) (numeral j)) (numeral (g k j)) .nat)
    (hdb : ∀ k j, SheafModel.Der.InFragment N (db k j)) : ∀ k, ∃ j, f k j = g k j :=
  fun k => pi02_of_der (B k) (p k) (ρ k) (hρ k) h3 d hd f g da hda db hdb k id

end KTransfer

end SheafModel

namespace SheafModel

open Sheaf TypeTheory

/-- **The sheaf model of the fragment for `Topology.friedman A`**: the logical part over `Topology.friedman A`
with its sum part. -/
noncomputable def friedmanFragmentModel (K : BasePreorder.{0}) (A : Prop) : @FragmentModel.{0, 5} A K 5 :=
  FragmentModel.ofParts (friedmanLogicalPart K A) (friedmanSumPart K A)

/-- **Its core is Boolean relative to `A`.** -/
noncomputable def friedmanFragmentModel_boolean (K : BasePreorder.{0}) (A : Prop) :
    BooleanCore A (friedmanFragmentModel K A).C :=
  @sheafBooleanCore K (Topology.friedman A) A (Topology.friedman_pointed A) (Topology.friedman_denseOfInhabited A)

end SheafModel
