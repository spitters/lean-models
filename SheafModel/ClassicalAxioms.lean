/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.Soundness

/-!
# `propext` and double-negation elimination in the model

If the core of a model is Boolean relative to `A`, the types of `propext` and of double-negation elimination have elements at every
stage (`propext_nonempty`, `dne_nonempty`), so the context of these two axioms has a valid valuation (`valid_propext_dne`). If
the core is Boolean relative to `False`, no term of type `False` is derivable from the two axioms
(`consistent_of_booleanCore`).
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {N : Nat}

/-! ## Derivations of the types of the axioms -/

/-- `⊢ False : Prop` in every context. -/
def falseDer {m : Nat} (Γ : Ctx m) : Der Γ falseN falseN (.sort 0) :=
  .piDF 1 0 (.sortDF 0) (.var fz 1 (.sortDF 0)) (.var fz 1 (.sortDF 0))

/-- `⊢ (A → False) : Prop` for a proposition `A`. -/
def notDer {m : Nat} {Γ : Ctx m} {A : Tm m} (dA : Der Γ A A (.sort 0)) :
    Der Γ (notTm A) (notTm A) (.sort 0) :=
  .piDF 0 0 dA (falseDer _) (falseDer _)

/-- `⊢ dneTy : Prop`. -/
def dneDer : Der .nil dneTy dneTy (.sort 0) :=
  .piDF 1 0 (.sortDF 0)
    (.piDF 0 0 (notDer (notDer (.var fz 1 (.sortDF 0)))) (.var (Fin.succ fz) 1 (.sortDF 0))
      (.var (Fin.succ fz) 1 (.sortDF 0)))
    (.piDF 0 0 (notDer (notDer (.var fz 1 (.sortDF 0)))) (.var (Fin.succ fz) 1 (.sortDF 0))
      (.var (Fin.succ fz) 1 (.sortDF 0)))

theorem dneDer_fragment (h : 3 < N) : SheafModel.Der.InFragment N dneDer := by
  dsimp only [dneDer, notDer, falseDer, SheafModel.Der.InFragment]
  repeat' apply And.intro
  all_goals first | rfl | exact h | exact Nat.lt_of_le_of_lt (by decide) h

/-! ## The element of double-negation elimination -/

section DNE

variable {M : FragmentModel.{v, w} Goal K N} (B : BooleanCore Goal M.C)

include B in
/-- **Double-negation elimination holds in a Boolean Kripke model**: the code that `dneTy`
denotes at a stage is inhabited, by Kripke abstraction over the proposition and the proof of its
double negation, and the closure of the propositions. -/
theorem dne_nonempty (p : K.P) {C : (M.C.S p).U 0} (hC : DenotesType M dneTy p (Valuation.nil M p) 0 C) :
    Nonempty ((M.C.S p).El C) := by
  obtain ⟨A₀, B₀, _, hB, cP⟩ := denotesType_pi0_inv hC
  refine ⟨(M.C.S p).cast cP (M.lam fun {q} hq y => B.unsquash ?_)⟩
  obtain ⟨A₁, B₁, hA₁, hB₁, cP₁⟩ := denotesType_pi0_inv (hB q hq y)
  refine ⟨(M.C.S q).cast cP₁ (M.lam fun {r} related nn => B.unsquash ?_)⟩
  obtain ⟨_, a, ka, cX⟩ := hB₁ r related nn
  obtain ⟨A₂, B₂, hA₂, hB₂, cP₂⟩ := denotesType_pi0_inv hA₁
  obtain ⟨A₃, B₃, hA₃, _, cP₃⟩ := denotesType_pi0_inv hA₂
  obtain ⟨_, a₃, ka₃, c₃⟩ := hA₃
  have Eq' := (M.C.S q).codeEq_equiv 0
  have Er := (M.C.S r).codeEq_equiv 0
  have k₃ : Related (M.C.S q) y a₃ := valueRel_iff.mp ka₃
  have k : Related (M.C.S r) (M.C.resEl related y) a := valueRel_iff.mp ka
  have r₁ : Related (M.C.S r) ((M.C.S r).cast (M.res_univ related _) (M.C.resEl related a₃)) a :=
    Related.trans (Related.symm (Related.cast _ _)) (Related.trans (M.C.resEl_related related (Related.symm k₃)) k)
  have cX' : (M.C.S r).CodeEq (M.C.resU related A₃) (B₁.fam related nn) :=
    Er.trans (M.C.resU_congr related (Eq'.symm c₃)) (Er.trans (Er.symm (M.res_univOut related _ a₃))
      (Er.trans ((M.univ_eqv _ _ _).mp (Related.eqv r₁)) cX))
  refine ⟨B.closed _ (fun r' hr' H => ?_)⟩
  have E' := (M.C.S r').codeEq_equiv 0
  have cZ : ∀ {s : K.P} (hs : K.le s r'), (M.C.S s).CodeEq
      (M.C.resU hs (M.C.resU (K.trans hr' related) A₃)) (M.C.resU (K.trans hs hr') (B₁.fam related nn)) :=
    fun {s} hs => (M.C.S s).codeEq_equiv 0 |>.trans (M.C.resU_trans (K.trans hr' related) hs A₃)
      ((M.C.S s).codeEq_equiv 0 |>.trans ((M.C.S s).codeEq_equiv 0 |>.symm
        (M.C.resU_trans related (K.trans hs hr') A₃)) (M.C.resU_congr (K.trans hs hr') cX'))
  have cW : (M.C.S r').CodeEq (M.pi (M.C.resU (K.trans hr' related) A₃) (B₃.res (K.trans hr' related)))
      (M.C.resU hr' (M.C.resU related A₂)) :=
    E'.symm (E'.trans (M.C.resU_trans related hr' A₂)
      (E'.trans (M.C.resU_congr (K.trans hr' related) (Eq'.symm cP₃)) (M.res_pi (K.trans hr' related))))
  let w : (M.C.S r').El (M.C.resU hr' (M.C.resU related A₂)) :=
    (M.C.S r').cast cW (M.lam fun {s} hs z => B.exfalso (H ⟨s, hs, ⟨(M.C.S s).cast (cZ hs) z⟩⟩) _)
  let N' : (M.C.S r).El (M.pi (M.C.resU related A₂) (B₂.res related)) :=
    (M.C.S r).cast (Er.trans (M.C.resU_congr related (Eq'.symm cP₂)) (M.res_pi related)) nn
  exact false_of_denotesType (hB₂ r' (K.trans hr' related) _) (M.app N' hr' w) (B.bot r') (B.bot_empty r')

/-- The element of the code of double-negation elimination. -/
def dneEl (p : K.P) {C : (M.C.S p).U 0} (hC : DenotesType M dneTy p (Valuation.nil M p) 0 C) :
    (M.C.S p).El C :=
  B.unsquash (dne_nonempty B p hC)

variable (M)

/-- The code that `dneTy` denotes at a stage, from the interpretation of `dneDer`. -/
def dneCode (h : 3 < N) (p : K.P) : (M.C.S p).U 0 :=
  (interp M dneDer (dneDer_fragment h)).code₁ p (Valuation.nil M p) (fun i => Fin.elim0 i)

theorem denotesType_dneCode (h : 3 < N) (p : K.P) :
    DenotesType M dneTy p (Valuation.nil M p) 0 (dneCode M h p) :=
  Interpretation.denotesType_code₁ _ _ _ _

variable {M}

end DNE

/-! ## Extensionality of propositions -/

section Propext

variable {M : FragmentModel.{v, w} Goal K N}

/-- Two variables whose values are related denote equal propositions. -/
theorem codeEq_var {m m' : Nat} {u : K.P} {ρ : Valuation M u m} {ρ' : Valuation M u m'} {i : Fin m}
    {j : Fin m'} {X X' : (M.C.S u).U 0} (h : DenotesType M (.var i) u ρ 0 X)
    (h' : DenotesType M (.var j) u ρ' 0 X') (r : ValueRel M (ρ i) (ρ' j)) : (M.C.S u).CodeEq X X' :=
  h.elim fun _ ⟨_, k, c⟩ => h'.elim fun _ ⟨_, k', c'⟩ =>
    codeEq_of_univ (valueRel_trans (valueRel_symm k) (valueRel_trans r k')) c c'

/-- `⊢ A : Prop` for a variable of type `Prop`. -/
abbrev vP {m : Nat} {Γ : Ctx m} (i : Fin m) (d : Der Γ (Γ.get i) (Γ.get i) (.sort 1)) :
    Der Γ (.var i) (.var i) (Γ.get i) :=
  .var i 1 d

/-- `⊢ propextTy : Prop`. -/
def propextDer : Der .nil propextTy propextTy (.sort 0) :=
  have dImpAB : Der ((Ctx.nil.snoc (.sort 0)).snoc (.sort 0))
      (.pi 0 0 (.var (Fin.succ fz)) (.var (Fin.succ fz)))
      (.pi 0 0 (.var (Fin.succ fz)) (.var (Fin.succ fz))) (.sort 0) :=
    .piDF 0 0 (vP _ (.sortDF 0)) (vP _ (.sortDF 0)) (vP _ (.sortDF 0))
  have dE : Der ((((Ctx.nil.snoc (.sort 0)).snoc (.sort 0)).snoc
      (.pi 0 0 (.var (Fin.succ fz)) (.var (Fin.succ fz)))).snoc
      (.pi 0 0 (.var (Fin.succ fz)) (.var (Fin.succ (Fin.succ (Fin.succ fz))))))
      (.eq 1 (.sort 0) (.var (Fin.succ (Fin.succ (Fin.succ fz)))) (.var (Fin.succ (Fin.succ fz))))
      (.eq 1 (.sort 0) (.var (Fin.succ (Fin.succ (Fin.succ fz)))) (.var (Fin.succ (Fin.succ fz))))
      (.sort 0) :=
    .eqDF 1 (.sortDF 0) (vP _ (.sortDF 0)) (vP _ (.sortDF 0))
  have dImpBA : Der (((Ctx.nil.snoc (.sort 0)).snoc (.sort 0)).snoc
      (.pi 0 0 (.var (Fin.succ fz)) (.var (Fin.succ fz))))
      (.pi 0 0 (.var (Fin.succ fz)) (.var (Fin.succ (Fin.succ (Fin.succ fz)))))
      (.pi 0 0 (.var (Fin.succ fz)) (.var (Fin.succ (Fin.succ (Fin.succ fz))))) (.sort 0) :=
    .piDF 0 0 (vP _ (.sortDF 0)) (vP _ (.sortDF 0)) (vP _ (.sortDF 0))
  have dS := Der.piDF 0 0 dImpBA dE dE
  have dR := Der.piDF 0 0 dImpAB dS dS
  have dB := Der.piDF 1 0 (.sortDF 0) dR dR
  .piDF 1 0 (.sortDF 0) dB dB

theorem propextDer_fragment (h : 3 < N) : SheafModel.Der.InFragment N propextDer := by
  dsimp only [propextDer, vP, notDer, falseDer, SheafModel.Der.InFragment]
  repeat' apply And.intro
  all_goals first | rfl | exact h | exact Nat.lt_of_le_of_lt (by decide) h

variable (B : BooleanCore Goal M.C)

include B in
/-- **Extensionality of propositions holds in a Boolean Kripke model**: the code that `propextTy`
denotes at a stage is inhabited, by Kripke abstraction over the two propositions and the two
implications, and `prop_ext`. -/
theorem propext_nonempty (p : K.P) {C : (M.C.S p).U 0}
    (hC : DenotesType M propextTy p (Valuation.nil M p) 0 C) : Nonempty ((M.C.S p).El C) := by
  obtain ⟨A₀, B₀, _, hB0, cP0⟩ := denotesType_pi0_inv hC
  refine ⟨(M.C.S p).cast cP0 (M.lam fun {q} hq ya => B.unsquash ?_)⟩
  obtain ⟨A₁, B₁, _, hB1, cP1⟩ := denotesType_pi0_inv (hB0 q hq ya)
  refine ⟨(M.C.S q).cast cP1 (M.lam fun {r} related yb => B.unsquash ?_)⟩
  obtain ⟨A₂, B₂, hA2, hB2, cP2⟩ := denotesType_pi0_inv (hB1 r related yb)
  refine ⟨(M.C.S r).cast cP2 (M.lam fun {s} hs f => B.unsquash ?_)⟩
  obtain ⟨A₃, B₃, hA3, hB3, cP3⟩ := denotesType_pi0_inv (hB2 s hs f)
  refine ⟨(M.C.S s).cast cP3 (M.lam fun {t} ht g => B.unsquash ?_)⟩
  obtain ⟨_, a', ⟨h0, A₄, x₀, y₀, hA4, kx, ky, hv⟩, cX⟩ := hB3 t ht g
  obtain ⟨_, hl, cA4⟩ := denotesType_sort hA4
  obtain ⟨A₂a, B₂b, hA2a, hB2b, cP2a⟩ := denotesType_pi0_inv hA2
  obtain ⟨A₃a, B₃b, hA3a, hB3b, cP3a⟩ := denotesType_pi0_inv hA3
  have cA : (M.C.S t).CodeEq A₄ (M.univ t 0 hl) := cA4
  have kx' : ValueRel M _ ⟨1, M.univ t 0 hl, (M.C.S t).cast cA x₀⟩ :=
    valueRel_trans kx (valueRel_iff.mpr (Related.cast cA x₀))
  have ky' : ValueRel M _ ⟨1, M.univ t 0 hl, (M.C.S t).cast cA y₀⟩ :=
    valueRel_trans ky (valueRel_iff.mpr (Related.cast cA y₀))
  have hPa : DenotesType M (.var (Fin.succ (Fin.succ (Fin.succ fz)))) t
      (extendValuation (restrictValuation ht (extendValuation (restrictValuation hs (extendValuation (restrictValuation related (extendValuation (restrictValuation hq (Valuation.nil M p))
        ⟨1, M.C.resU hq A₀, ya⟩)) ⟨1, M.C.resU related A₁, yb⟩)) ⟨0, M.C.resU hs A₂, f⟩))
        ⟨0, M.C.resU ht A₃, g⟩) 0
      (M.univOut hl ((M.C.S t).cast cA x₀)) :=
    ⟨hl, _, kx', (M.C.S t).codeEq_refl _⟩
  have hPb : DenotesType M (.var (Fin.succ (Fin.succ fz))) t
      (extendValuation (restrictValuation ht (extendValuation (restrictValuation hs (extendValuation (restrictValuation related (extendValuation (restrictValuation hq (Valuation.nil M p))
        ⟨1, M.C.resU hq A₀, ya⟩)) ⟨1, M.C.resU related A₁, yb⟩)) ⟨0, M.C.resU hs A₂, f⟩))
        ⟨0, M.C.resU ht A₃, g⟩) 0
      (M.univOut hl ((M.C.S t).cast cA y₀)) :=
    ⟨hl, _, ky', (M.C.S t).codeEq_refl _⟩
  have fwd : ∀ {t' : K.P} (ht' : K.le t' t),
      (M.C.S t').El (M.C.resU ht' (M.univOut hl ((M.C.S t).cast cA x₀))) →
      (M.C.S t').El (M.C.resU ht' (M.univOut hl ((M.C.S t).cast cA y₀))) := by
    intro t' ht' z
    have Es := (M.C.S s).codeEq_equiv 0
    let f' : (M.C.S s).El (M.pi (M.C.resU hs A₂a) (B₂b.res hs)) :=
      (M.C.S s).cast (Es.trans (M.C.resU_congr hs ((M.C.S r).codeEq_equiv 0 |>.symm cP2a))
        (M.res_pi hs)) f
    have c₁ := codeEq_var (denotesType_res ht' hPa) (denotesType_res (K.trans ht' ht) (denotesType_res hs hA2a))
      (valueRel_restrictValue_trans ht ht' _)
    let z' := (M.C.S t').cast c₁ z
    have w := M.app f' (K.trans ht' ht) z'
    have c₂ := codeEq_var (hB2b t' (K.trans (K.trans ht' ht) hs)
      ((M.C.S t').cast (M.C.resU_trans hs (K.trans ht' ht) A₂a) z')) (denotesType_res ht' hPb)
      (valueRel_symm (valueRel_trans (valueRel_restrictValue_trans ht ht' _) (valueRel_restrictValue_trans hs (K.trans ht' ht) _)))
    exact (M.C.S t').cast c₂ w
  have bwd : ∀ {t' : K.P} (ht' : K.le t' t),
      (M.C.S t').El (M.C.resU ht' (M.univOut hl ((M.C.S t).cast cA y₀))) →
      (M.C.S t').El (M.C.resU ht' (M.univOut hl ((M.C.S t).cast cA x₀))) := by
    intro t' ht' z
    have Et := (M.C.S t).codeEq_equiv 0
    let g' : (M.C.S t).El (M.pi (M.C.resU ht A₃a) (B₃b.res ht)) :=
      (M.C.S t).cast (Et.trans (M.C.resU_congr ht ((M.C.S s).codeEq_equiv 0 |>.symm cP3a))
        (M.res_pi ht)) g
    have c₃ := codeEq_var (denotesType_res ht' hPb) (denotesType_res ht' (denotesType_res ht hA3a)) (valueRel_refl _)
    let z' := (M.C.S t').cast c₃ z
    have w := M.app g' ht' z'
    have c₄ := codeEq_var (hB3b t' (K.trans ht' ht)
      ((M.C.S t').cast (M.C.resU_trans ht ht' A₃a) z')) (denotesType_res ht' hPa)
      (valueRel_symm (valueRel_restrictValue_trans ht ht' _))
    exact (M.C.S t').cast c₄ w
  have r₀ := (M.univ_eqv hl _ _).mpr (M.prop_ext fwd bwd)
  have eqv : (M.C.S t).Eqv A₄ x₀ y₀ :=
    Related.eqv (Related.trans (Related.cast cA x₀) (Related.trans (Related.of_eqv r₀) (Related.symm (Related.cast cA y₀))))
  exact ⟨(M.C.S t).cast (codeEq_of_univ hv (M.univOut_in h0 _) cX) (M.eq_intro eqv)⟩

/-- The element of the code of `propext`. -/
def propextEl (p : K.P) {C : (M.C.S p).U 0} (hC : DenotesType M propextTy p (Valuation.nil M p) 0 C) :
    (M.C.S p).El C :=
  B.unsquash (propext_nonempty B p hC)

variable (M)

/-- The code that `propextTy` denotes at a stage, from the interpretation of `propextDer`. -/
def propextCode (h : 3 < N) (p : K.P) : (M.C.S p).U 0 :=
  (interp M propextDer (propextDer_fragment h)).code₁ p (Valuation.nil M p) (fun i => Fin.elim0 i)

theorem denotesType_propextCode (h : 3 < N) (p : K.P) :
    DenotesType M propextTy p (Valuation.nil M p) 0 (propextCode M h p) :=
  Interpretation.denotesType_code₁ _ _ _ _

variable {M}

/-- **Valuations of `propext` and double-negation elimination** at every stage of a Boolean Kripke
model, as the context `propext, dne`. -/
theorem valid_propext_dne (h : 3 < N) (p : K.P) :
    Valid M ((Ctx.nil.snoc propextTy).snoc dneTy.wk) p
      (extendValuation (extendValuation (Valuation.nil M p) ⟨0, propextCode M h p, propextEl B p (denotesType_propextCode M h p)⟩)
        ⟨0, dneCode M h p, dneEl B p (denotesType_dneCode M h p)⟩) :=
  valid_ext (valid_ext (fun i => Fin.elim0 i) (denotesType_propextCode M h p))
    ((denotesType_wk dneTy _ _).mpr (denotesType_dneCode M h p))

include B in
/-- **Consistency of the fragment with `propext` and excluded middle** in a Boolean Kripke
model with at least four levels: no term of `∀ P : Prop, P` has a derivation of the fragment in
the context `propext, dne`. -/
theorem consistent_of_booleanCore (h : 3 < N) (p : K.P) {e : Tm 2}
    (d : Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) e e falseN) (hd : SheafModel.Der.InFragment N d) : Goal :=
  consistency_ext p _ (valid_propext_dne B h p) (B.bot p) (B.bot_empty p) d hd

end Propext

end SheafModel
