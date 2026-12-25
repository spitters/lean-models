/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullRulesPi

/-!
# Soundness of the rules of sums and of the unit type in a full model

`unitDF`, `starDF`, `unitEta`, `sumDF`, `inlDF`, `inrDF`, `sumRecAnn`, `sumRecDF`, `iotaInl`, `iotaInr`: each rule takes
the interpretations of its premises to the interpretation of its conclusion. A model has sums and unit types in the
positive levels, so every rule but `sumRecAnn` takes the hypothesis `1 ≤ l`.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-! ## What the terms of sums and of the unit type denote -/

theorem denotesTy_unit {m : Nat} {l : Nat} (h₀ : 1 ≤ l) (p : K.P) (ρ : Valuation M.C p m) :
    DenotesTy M (.unit l) p ρ l (M.unit.unit p h₀) :=
  Or.inl (cl_of ⟨h₀, rfl⟩)

theorem denotes_star {m : Nat} {l : Nat} (h₀ : 1 ≤ l) (p : K.P) (ρ : Valuation M.C p m) :
    Denotes M (.star l) p ρ l (M.unit.unit p h₀) (M.unit.star p h₀) :=
  Or.inl (cl_of ⟨h₀, rfl⟩)

theorem denotesTy_sum {m : Nat} {l : Nat} {A B : Tm m} {p : K.P} {ρ : Valuation M.C p m} (h₀ : 1 ≤ l)
    {A₀ B₀ : (M.C.S p).U l} (hA : DenotesTy M A p ρ l A₀) (hB : DenotesTy M B p ρ l B₀) :
    DenotesTy M (.sum l A B) p ρ l (M.sum.sum h₀ A₀ B₀) :=
  Or.inl (cl_of ⟨h₀, A₀, B₀, hA, hB, rfl⟩)

theorem denotes_inl {m : Nat} {l : Nat} {A B a : Tm m} {p : K.P} {ρ : Valuation M.C p m} (h₀ : 1 ≤ l)
    {A₀ B₀ : (M.C.S p).U l} {a₀ : (M.C.S p).El A₀} (hA : DenotesTy M A p ρ l A₀) (hB : DenotesTy M B p ρ l B₀)
    (ha : Denotes M a p ρ l A₀ a₀) :
    Denotes M (.inl l A B a) p ρ l (M.C.resU (K.refl p) (M.sum.sum h₀ A₀ B₀))
      ((M.sum.inl h₀ A₀ B₀).f (K.refl p) (atR M.C a₀)) :=
  Or.inl (cl_of ⟨h₀, A₀, B₀, a₀, hA, hB, ha, rfl⟩)

theorem denotes_inr {m : Nat} {l : Nat} {A B b : Tm m} {p : K.P} {ρ : Valuation M.C p m} (h₀ : 1 ≤ l)
    {A₀ B₀ : (M.C.S p).U l} {b₀ : (M.C.S p).El B₀} (hA : DenotesTy M A p ρ l A₀) (hB : DenotesTy M B p ρ l B₀)
    (hb : Denotes M b p ρ l B₀ b₀) :
    Denotes M (.inr l A B b) p ρ l (M.C.resU (K.refl p) (M.sum.sum h₀ A₀ B₀))
      ((M.sum.inr h₀ A₀ B₀).f (K.refl p) (atR M.C b₀)) :=
  Or.inl (cl_of ⟨h₀, A₀, B₀, b₀, hA, hB, hb, rfl⟩)

theorem denotes_sumRec {m : Nat} {l l' : Nat} {A B e : Tm m} {C c₁ c₂ : Tm (m + 1)} {p : K.P}
    {ρ : Valuation M.C p m} (h₀ : 1 ≤ l) {A₀ B₀ : (M.C.S p).U l}
    {C₀ : KripkeFamily M.C (M.sum.sum h₀ A₀ B₀) l'}
    {L : KripkeSection M.C A₀ (fun h a => C₀.fam h ((M.sum.inl h₀ A₀ B₀).f h a))}
    {R : KripkeSection M.C B₀ (fun h b => C₀.fam h ((M.sum.inr h₀ A₀ B₀).f h b))}
    {s₀ : (M.C.S p).El (M.sum.sum h₀ A₀ B₀)}
    (hA : DenotesTy M A p ρ l A₀) (hB : DenotesTy M B p ρ l B₀)
    (hC : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.sum.sum h₀ A₀ B₀))),
      DenotesTy M C q (extendAt ρ (M.sum.sum h₀ A₀ B₀) hq y) l' (C₀.fam hq y))
    (hL : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      Denotes M c₁ q (extendAt ρ A₀ hq y) l' (C₀.fam hq ((M.sum.inl h₀ A₀ B₀).f hq y)) (L.f hq y))
    (hR : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq B₀)),
      Denotes M c₂ q (extendAt ρ B₀ hq y) l' (C₀.fam hq ((M.sum.inr h₀ A₀ B₀).f hq y)) (R.f hq y))
    (he : Denotes M e p ρ l (M.sum.sum h₀ A₀ B₀) s₀) :
    Denotes M (.sumRec l l' A B C c₁ c₂ e) p ρ l' (C₀.fam (K.refl p) (atR M.C s₀))
      ((M.sum.sumRec h₀ C₀ L R).f (K.refl p) (atR M.C s₀)) :=
  Or.inl (cl_of ⟨h₀, A₀, B₀, C₀, L, R, s₀, hA, hB, hC, hL, hR, he, rfl⟩)

/-! ## The injections as elements of the sum -/

/-- The left injection of an element at the stage itself, as an element of the sum. -/
abbrev inlAt {p : K.P} {l : Nat} (h₀ : 1 ≤ l) (A₀ B₀ : (M.C.S p).U l) (a₀ : (M.C.S p).El A₀) :
    (M.C.S p).El (M.sum.sum h₀ A₀ B₀) :=
  (M.C.S p).cast (M.C.resU_refl (M.sum.sum h₀ A₀ B₀)) ((M.sum.inl h₀ A₀ B₀).f (K.refl p) (atR M.C a₀))

/-- The right injection of an element at the stage itself, as an element of the sum. -/
abbrev inrAt {p : K.P} {l : Nat} (h₀ : 1 ≤ l) (A₀ B₀ : (M.C.S p).U l) (b₀ : (M.C.S p).El B₀) :
    (M.C.S p).El (M.sum.sum h₀ A₀ B₀) :=
  (M.C.S p).cast (M.C.resU_refl (M.sum.sum h₀ A₀ B₀)) ((M.sum.inr h₀ A₀ B₀).f (K.refl p) (atR M.C b₀))

theorem denotes_inlAt {m : Nat} {l : Nat} {A B a : Tm m} {p : K.P} {ρ : Valuation M.C p m} (h₀ : 1 ≤ l)
    {A₀ B₀ : (M.C.S p).U l} {a₀ : (M.C.S p).El A₀} (hA : DenotesTy M A p ρ l A₀) (hB : DenotesTy M B p ρ l B₀)
    (ha : Denotes M a p ρ l A₀ a₀) : Denotes M (.inl l A B a) p ρ l (M.sum.sum h₀ A₀ B₀) (inlAt h₀ A₀ B₀ a₀) :=
  elW_closed (denotes_inl h₀ hA hB ha) (valueRel_cast _ _)

theorem denotes_inrAt {m : Nat} {l : Nat} {A B b : Tm m} {p : K.P} {ρ : Valuation M.C p m} (h₀ : 1 ≤ l)
    {A₀ B₀ : (M.C.S p).U l} {b₀ : (M.C.S p).El B₀} (hA : DenotesTy M A p ρ l A₀) (hB : DenotesTy M B p ρ l B₀)
    (hb : Denotes M b p ρ l B₀ b₀) : Denotes M (.inr l A B b) p ρ l (M.sum.sum h₀ A₀ B₀) (inrAt h₀ A₀ B₀ b₀) :=
  elW_closed (denotes_inr h₀ hA hB hb) (valueRel_cast _ _)

/-- **Related elements have related left injections.** -/
theorem related_inlAt {p : K.P} {l : Nat} (h₀ : 1 ≤ l) (A₀ B₀ : (M.C.S p).U l) {a a' : (M.C.S p).El A₀}
    (r : Related (M.C.S p) a a') : Related (M.C.S p) (inlAt h₀ A₀ B₀ a) (inlAt h₀ A₀ B₀ a') :=
  Related.trans (Related.symm (Related.cast _ _))
    (Related.trans ⟨_, (M.sum.inl h₀ A₀ B₀).resp (K.refl p) (atR_congr r).eqv⟩ (Related.cast _ _))

/-- **Related elements have related right injections.** -/
theorem related_inrAt {p : K.P} {l : Nat} (h₀ : 1 ≤ l) (A₀ B₀ : (M.C.S p).U l) {b b' : (M.C.S p).El B₀}
    (r : Related (M.C.S p) b b') : Related (M.C.S p) (inrAt h₀ A₀ B₀ b) (inrAt h₀ A₀ B₀ b') :=
  Related.trans (Related.symm (Related.cast _ _))
    (Related.trans ⟨_, (M.sum.inr h₀ A₀ B₀).resp (K.refl p) (atR_congr r).eqv⟩ (Related.cast _ _))

/-- **The computation rule at a left injection**, for the injection as an element of the sum. -/
theorem related_sumRec_inlAt {p : K.P} {l l' : Nat} (h₀ : 1 ≤ l) {A₀ B₀ : (M.C.S p).U l}
    (C₀ : KripkeFamily M.C (M.sum.sum h₀ A₀ B₀) l')
    (L : KripkeSection M.C A₀ (fun h a => C₀.fam h ((M.sum.inl h₀ A₀ B₀).f h a)))
    (R : KripkeSection M.C B₀ (fun h b => C₀.fam h ((M.sum.inr h₀ A₀ B₀).f h b))) (a₀ : (M.C.S p).El A₀) :
    Related (M.C.S p) ((M.sum.sumRec h₀ C₀ L R).f (K.refl p) (atR M.C (inlAt h₀ A₀ B₀ a₀)))
      (L.f (K.refl p) (atR M.C a₀)) :=
  Related.trans
    ⟨_, (M.sum.sumRec h₀ C₀ L R).resp (K.refl p)
      (Related.eqv (Related.trans (Related.symm (Related.cast _ (inlAt h₀ A₀ B₀ a₀)))
        (Related.symm (Related.cast _ _))))⟩
    (Related.of_eqv (M.sum.sumRec_inl h₀ C₀ L R (K.refl p) (atR M.C a₀)))

/-- **The computation rule at a right injection**, for the injection as an element of the sum. -/
theorem related_sumRec_inrAt {p : K.P} {l l' : Nat} (h₀ : 1 ≤ l) {A₀ B₀ : (M.C.S p).U l}
    (C₀ : KripkeFamily M.C (M.sum.sum h₀ A₀ B₀) l')
    (L : KripkeSection M.C A₀ (fun h a => C₀.fam h ((M.sum.inl h₀ A₀ B₀).f h a)))
    (R : KripkeSection M.C B₀ (fun h b => C₀.fam h ((M.sum.inr h₀ A₀ B₀).f h b))) (b₀ : (M.C.S p).El B₀) :
    Related (M.C.S p) ((M.sum.sumRec h₀ C₀ L R).f (K.refl p) (atR M.C (inrAt h₀ A₀ B₀ b₀)))
      (R.f (K.refl p) (atR M.C b₀)) :=
  Related.trans
    ⟨_, (M.sum.sumRec h₀ C₀ L R).resp (K.refl p)
      (Related.eqv (Related.trans (Related.symm (Related.cast _ (inrAt h₀ A₀ B₀ b₀)))
        (Related.symm (Related.cast _ _))))⟩
    (Related.of_eqv (M.sum.sumRec_inr h₀ C₀ L R (K.refl p) (atR M.C b₀)))

/-! ## Replacing the summands written on a case analysis -/

theorem canon_sumRecAnn {m : Nat} {l l' : Nat} {A A' B B' e : Tm m} {C c₁ c₂ : Tm (m + 1)} {p : K.P}
    {ρ : Valuation M.C p m}
    (fA : ∀ A₀ : (M.C.S p).U l, DenotesTy M A p ρ l A₀ → DenotesTy M A' p ρ l A₀)
    (fB : ∀ B₀ : (M.C.S p).U l, DenotesTy M B p ρ l B₀ → DenotesTy M B' p ρ l B₀) {c : SemVal M.C p}
    (h : Canon M (.sumRec l l' A B C c₁ c₂ e) p ρ c) : Canon M (.sumRec l l' A' B' C c₁ c₂ e) p ρ c := by
  obtain ⟨h₀, A₀, B₀, C₀, L, R, s₀, hA, hB, hC, hL, hR, he, rfl⟩ := h
  exact ⟨h₀, A₀, B₀, C₀, L, R, s₀, fA _ hA, fB _ hB, hC, hL, hR, he, rfl⟩

/-- A case analysis denotes the same elements when its summands are replaced by types that denote the same codes. -/
theorem denotes_sumRecAnn {m : Nat} {l l' : Nat} {A A' B B' e : Tm m} {C c₁ c₂ : Tm (m + 1)} {p : K.P}
    {ρ : Valuation M.C p m}
    (fA : ∀ A₀ : (M.C.S p).U l, DenotesTy M A p ρ l A₀ → DenotesTy M A' p ρ l A₀)
    (fB : ∀ B₀ : (M.C.S p).U l, DenotesTy M B p ρ l B₀ → DenotesTy M B' p ρ l B₀) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} (h : Denotes M (.sumRec l l' A B C c₁ c₂ e) p ρ ℓ T x) :
    Denotes M (.sumRec l l' A' B' C c₁ c₂ e) p ρ ℓ T x :=
  elW_mono (fun _ hc => cl_of (canon_sumRecAnn fA fB hc)) h

/-- A case analysis denotes the same codes when its summands are replaced by types that denote the same codes. -/
theorem denotesTy_sumRecAnn {m : Nat} {l l' : Nat} {A A' B B' e : Tm m} {C c₁ c₂ : Tm (m + 1)} {p : K.P}
    {ρ : Valuation M.C p m}
    (fA : ∀ A₀ : (M.C.S p).U l, DenotesTy M A p ρ l A₀ → DenotesTy M A' p ρ l A₀)
    (fB : ∀ B₀ : (M.C.S p).U l, DenotesTy M B p ρ l B₀ → DenotesTy M B' p ρ l B₀) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} (h : DenotesTy M (.sumRec l l' A B C c₁ c₂ e) p ρ ℓ T) :
    DenotesTy M (.sumRec l l' A' B' C c₁ c₂ e) p ρ ℓ T :=
  tyW_mono (fun _ hc => cl_of (canon_sumRecAnn fA fB hc)) h

/-! ## The motive at an injection of the variable -/

/-- **`Tm.instInl`**: if `C` denotes the family `C₀` over the sum, then under the binder of `a : A` the type
`Tm.instInl l A B C` denotes the value of `C₀` at the left injection. -/
theorem denotesTy_instInl {m : Nat} {l l' : Nat} {A B : Tm m} {C : Tm (m + 1)} {p : K.P}
    {ρ : Valuation M.C p m} (h₀ : 1 ≤ l) {A₀ B₀ : (M.C.S p).U l}
    {C₀ : KripkeFamily M.C (M.sum.sum h₀ A₀ B₀) l'}
    (hA : DenotesTy M A p ρ l A₀) (hB : DenotesTy M B p ρ l B₀)
    (hC : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.sum.sum h₀ A₀ B₀))),
      DenotesTy M C q (extendAt ρ (M.sum.sum h₀ A₀ B₀) hq y) l' (C₀.fam hq y))
    (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)) :
    DenotesTy M (Tm.instInl l A B C) q (extendAt ρ A₀ hq y) l'
      (C₀.fam hq ((M.sum.inl h₀ A₀ B₀).f hq y)) := by
  have hinl : Denotes M (.inl l A.wk B.wk (.var fz)) q (extendAt ρ A₀ hq y) l
      (M.C.resU hq (M.sum.sum h₀ A₀ B₀)) ((M.sum.inl h₀ A₀ B₀).f hq y) :=
    elW_closed
      (denotes_inl h₀ (A₀ := M.C.resU hq A₀) (B₀ := M.C.resU hq B₀) (a₀ := y)
        ((denotesTy_wk A _ _).mpr (denotesTy_res hq (valuationRel_refl _) hA))
        ((denotesTy_wk B _ _).mpr (denotesTy_res hq (valuationRel_refl _) hB))
        (Or.inl (cl_of (rfl : Canon M (.var fz) q (extendAt ρ A₀ hq y) _))))
      (valueRel_iff.mpr (Related.symm (M.sum.inl_along hq h₀ ((M.C.S q).codeEq_refl _)
        ((M.C.S q).codeEq_refl _) (K.refl q) y (atR M.C y) (Related.cast _ _))))
  have hσ : SubstDenotes (M := M) (fcases (.inl l A.wk B.wk (.var fz)) (fun i => .var i.succ))
      (extendAt ρ A₀ hq y) (extendAt ρ (M.sum.sum h₀ A₀ B₀) hq ((M.sum.inl h₀ A₀ B₀).f hq y)) :=
    fcases hinl (fun i => Or.inl (cl_of (rfl : Canon M (.var i.succ) q (extendAt ρ A₀ hq y) _)))
  exact (denotesTy_subst hσ).mpr (hC q hq _)

/-- **`Tm.instInr`**: under the binder of `b : B` the type `Tm.instInr l A B C` denotes the value of `C₀` at the
right injection. -/
theorem denotesTy_instInr {m : Nat} {l l' : Nat} {A B : Tm m} {C : Tm (m + 1)} {p : K.P}
    {ρ : Valuation M.C p m} (h₀ : 1 ≤ l) {A₀ B₀ : (M.C.S p).U l}
    {C₀ : KripkeFamily M.C (M.sum.sum h₀ A₀ B₀) l'}
    (hA : DenotesTy M A p ρ l A₀) (hB : DenotesTy M B p ρ l B₀)
    (hC : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.sum.sum h₀ A₀ B₀))),
      DenotesTy M C q (extendAt ρ (M.sum.sum h₀ A₀ B₀) hq y) l' (C₀.fam hq y))
    (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq B₀)) :
    DenotesTy M (Tm.instInr l A B C) q (extendAt ρ B₀ hq y) l'
      (C₀.fam hq ((M.sum.inr h₀ A₀ B₀).f hq y)) := by
  have hinr : Denotes M (.inr l A.wk B.wk (.var fz)) q (extendAt ρ B₀ hq y) l
      (M.C.resU hq (M.sum.sum h₀ A₀ B₀)) ((M.sum.inr h₀ A₀ B₀).f hq y) :=
    elW_closed
      (denotes_inr h₀ (A₀ := M.C.resU hq A₀) (B₀ := M.C.resU hq B₀) (b₀ := y)
        ((denotesTy_wk A _ _).mpr (denotesTy_res hq (valuationRel_refl _) hA))
        ((denotesTy_wk B _ _).mpr (denotesTy_res hq (valuationRel_refl _) hB))
        (Or.inl (cl_of (rfl : Canon M (.var fz) q (extendAt ρ B₀ hq y) _))))
      (valueRel_iff.mpr (Related.symm (M.sum.inr_along hq h₀ ((M.C.S q).codeEq_refl _)
        ((M.C.S q).codeEq_refl _) (K.refl q) y (atR M.C y) (Related.cast _ _))))
  have hσ : SubstDenotes (M := M) (fcases (.inr l A.wk B.wk (.var fz)) (fun i => .var i.succ))
      (extendAt ρ B₀ hq y) (extendAt ρ (M.sum.sum h₀ A₀ B₀) hq ((M.sum.inr h₀ A₀ B₀).f hq y)) :=
    fcases hinr (fun i => Or.inl (cl_of (rfl : Canon M (.var i.succ) q (extendAt ρ B₀ hq y) _)))
  exact (denotesTy_subst hσ).mpr (hC q hq _)

/-- The element of an instance: if `b` denotes the section `f` under the binder and `a` denotes `y`, then `b.inst a`
denotes the value of `f` at `y`. -/
theorem denotes_inst_sec {m : Nat} {l₁ l₂ : Nat} {a : Tm m} {b : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l₁} {T : ∀ {q : K.P} (hq : K.le q p), (M.C.S q).El (M.C.resU hq A₀) → (M.C.S q).U l₂}
    {f : KripkeSection M.C A₀ T} {y : (M.C.S p).El A₀}
    (hb : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      Denotes M b q (extendAt ρ A₀ hq y) l₂ (T hq y) (f.f hq y))
    (ha : Denotes M a p ρ l₁ A₀ y) :
    Denotes M (b.inst a) p ρ l₂ (T (K.refl p) (atR M.C y)) (f.f (K.refl p) (atR M.C y)) :=
  (denotes_inst b a ρ (v := ⟨l₁, A₀, y⟩) ha).mpr
    (denotes_resp_env (valuationRel_extendAt_refl y) (hb p (K.refl p) (atR M.C y)))

/-! ## The body of a binder as a section -/

variable {m : Nat} {Γ : Ctx m}

namespace Interp

/-- **The body of a binder as a Kripke section**, from the first side of a judgement in an extended context, into
codes that the type of the judgement denotes. The codes need not be a Kripke family. -/
def sec₁ {A : Tm m} {B b b' : Tm (m + 1)} {l₁ l₂ : Nat} (sb : Interp M (Γ.snoc A) b b' B) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) (A₀ : (M.C.S p).U l₁) (hA : DenotesTy M A p ρ l₁ A₀)
    (T : ∀ {q : K.P} (hq : K.le q p), (M.C.S q).El (M.C.resU hq A₀) → (M.C.S q).U l₂)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (T hq y)) : KripkeSection M.C A₀ T where
  f hq y := sb.el₁ _ _ (valid_extendAt h hA hq y) _ (hB _ hq y)
  coh := fun {_ _} hq h' y _ r => valueRel_iff.mp (sb.el₁_res h' _ _
    (valuationRel_trans (valuationRel_extendAt_res A₀ hq h' y)
      (valuationRel_extendValuation (valuationRel_refl _)
        (valueRel_iff.mpr (Related.trans (Related.symm (Related.cast _ _)) r)))) _ _ _ _)

/-- The body of a binder as a Kripke section, from the second side. -/
def sec₂ {A : Tm m} {B b b' : Tm (m + 1)} {l₁ l₂ : Nat} (sb : Interp M (Γ.snoc A) b b' B) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) (A₀ : (M.C.S p).U l₁) (hA : DenotesTy M A p ρ l₁ A₀)
    (T : ∀ {q : K.P} (hq : K.le q p), (M.C.S q).El (M.C.resU hq A₀) → (M.C.S q).U l₂)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (T hq y)) : KripkeSection M.C A₀ T where
  f hq y := sb.el₂ _ _ (valid_extendAt h hA hq y) _ (hB _ hq y)
  coh := fun {_ _} hq h' y _ r => valueRel_iff.mp (sb.el₂_res h' _ _
    (valuationRel_trans (valuationRel_extendAt_res A₀ hq h' y)
      (valuationRel_extendValuation (valuationRel_refl _)
        (valueRel_iff.mpr (Related.trans (Related.symm (Related.cast _ _)) r)))) _ _ _ _)

/-- The sections of the two sides of a judgement are related. -/
theorem sectionAlong_sec {A : Tm m} {B b b' : Tm (m + 1)} {l₁ l₂ : Nat} (sb : Interp M (Γ.snoc A) b b' B)
    (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) (A₀ : (M.C.S p).U l₁)
    (hA : DenotesTy M A p ρ l₁ A₀)
    (T : ∀ {q : K.P} (hq : K.le q p), (M.C.S q).El (M.C.resU hq A₀) → (M.C.S q).U l₂)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (T hq y)) :
    SectionAlong M.C (K.refl p) (sb.sec₁ p ρ h A₀ hA T hB) (sb.sec₂ p ρ h A₀ hA T hB) :=
  fun h' y y₁ r => Related.trans
    (valueRel_iff.mp (sb.el₁_congr (valid_extendAt h hA (K.trans h' (K.refl p)) y) (valid_extendAt h hA h' y₁)
      (valuationRel_extendValuation (valuationRel_refl _) (valueRel_iff.mpr r)) _ _
      (hB _ (K.trans h' (K.refl p)) y) (hB _ h' y₁)))
    (sb.el_rel _ _ (valid_extendAt h hA h' y₁) _ (hB _ h' y₁))

end Interp

/-! ## The rules of the unit type -/

/-- `Der.unitDF`. -/
def unitDF (l : Nat) (h₀ : 1 ≤ l) : Interp M Γ (.unit l) (.unit l) (.sort l) :=
  Interp.mkTy (fun p _ _ => M.unit.unit p h₀) (fun p _ _ => M.unit.unit p h₀)
    (fun p ρ _ => denotesTy_unit h₀ p ρ) (fun p ρ _ => denotesTy_unit h₀ p ρ)
    (fun p _ _ => (M.C.S p).codeEq_refl _)

/-- `Der.starDF`. -/
def starDF (l : Nat) (h₀ : 1 ≤ l) : Interp M Γ (.star l) (.star l) (.unit l) :=
  Interp.mk (fun p _ _ => M.unit.unit p h₀) (fun p _ _ => M.unit.star p h₀) (fun p _ _ => M.unit.star p h₀)
    (fun p ρ _ => denotesTy_unit h₀ p ρ) (fun p ρ _ => denotes_star h₀ p ρ) (fun p ρ _ => denotes_star h₀ p ρ)
    (fun _ _ _ => Related.refl _)

/-- `Der.unitEta`: every element of the unit type is `star`. -/
def unitEta (l : Nat) (h₀ : 1 ≤ l) {e : Tm m} (s : Interp M Γ e e (.unit l)) :
    Interp M Γ e (.star l) (.unit l) :=
  Interp.mk (fun p _ _ => M.unit.unit p h₀)
    (fun p ρ h => s.el₁ p ρ h (M.unit.unit p h₀) (denotesTy_unit h₀ p ρ)) (fun p _ _ => M.unit.star p h₀)
    (fun p ρ _ => denotesTy_unit h₀ p ρ) (fun p ρ h => s.den_el₁ p ρ h _ _) (fun p ρ _ => denotes_star h₀ p ρ)
    (fun _ _ _ => Related.of_eqv (M.unit.unit_eqv h₀ _ _))

/-! ## The rules of sums -/

/-- The code of a sum from the interpretations of the summands. -/
abbrev sumCode {l : Nat} (h₀ : 1 ≤ l) {A₁ A₂ B₁ B₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l))
    (sB : Interp M Γ B₁ B₂ (.sort l)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) : (M.C.S p).U l :=
  M.sum.sum h₀ (sA.code₁ p ρ h) (sB.code₁ p ρ h)

theorem den_sumCode {l : Nat} (h₀ : 1 ≤ l) {A₁ A₂ B₁ B₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l))
    (sB : Interp M Γ B₁ B₂ (.sort l)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    DenotesTy M (.sum l A₁ B₁) p ρ l (sumCode h₀ sA sB p ρ h) :=
  denotesTy_sum h₀ (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h)

/-- `Der.sumDF`. -/
def sumDF (l : Nat) (h₀ : 1 ≤ l) {A₁ A₂ B₁ B₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l))
    (sB : Interp M Γ B₁ B₂ (.sort l)) : Interp M Γ (.sum l A₁ B₁) (.sum l A₂ B₂) (.sort l) :=
  Interp.mkTy (sumCode h₀ sA sB) (sumCode h₀ sA sB) (den_sumCode h₀ sA sB)
    (fun p ρ h => denotesTy_sum h₀ (sA.den_code₁₂ p ρ h) (sB.den_code₁₂ p ρ h))
    (fun p _ _ => (M.C.S p).codeEq_refl _)

/-- `Der.inlDF`. -/
def inlDF (l : Nat) (h₀ : 1 ≤ l) {A₁ A₂ B₁ B₂ a₁ a₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l))
    (sB : Interp M Γ B₁ B₂ (.sort l)) (sa : Interp M Γ a₁ a₂ A₁) :
    Interp M Γ (.inl l A₁ B₁ a₁) (.inl l A₂ B₂ a₂) (.sum l A₁ B₁) :=
  Interp.mk (sumCode h₀ sA sB)
    (fun p ρ h => inlAt h₀ _ _ (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h)))
    (fun p ρ h => inlAt h₀ _ _ (sa.el₂ p ρ h _ (sA.den_code₁ p ρ h)))
    (den_sumCode h₀ sA sB)
    (fun p ρ h => denotes_inlAt h₀ (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h) (sa.den_el₁ p ρ h _ _))
    (fun p ρ h => denotes_inlAt h₀ (sA.den_code₁₂ p ρ h) (sB.den_code₁₂ p ρ h) (sa.den_el₂ p ρ h _ _))
    (fun p ρ h => related_inlAt h₀ _ _ (sa.el_rel p ρ h _ _))

/-- `Der.inrDF`. -/
def inrDF (l : Nat) (h₀ : 1 ≤ l) {A₁ A₂ B₁ B₂ b₁ b₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l))
    (sB : Interp M Γ B₁ B₂ (.sort l)) (sb : Interp M Γ b₁ b₂ B₁) :
    Interp M Γ (.inr l A₁ B₁ b₁) (.inr l A₂ B₂ b₂) (.sum l A₁ B₁) :=
  Interp.mk (sumCode h₀ sA sB)
    (fun p ρ h => inrAt h₀ _ _ (sb.el₁ p ρ h _ (sB.den_code₁ p ρ h)))
    (fun p ρ h => inrAt h₀ _ _ (sb.el₂ p ρ h _ (sB.den_code₁ p ρ h)))
    (den_sumCode h₀ sA sB)
    (fun p ρ h => denotes_inrAt h₀ (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h) (sb.den_el₁ p ρ h _ _))
    (fun p ρ h => denotes_inrAt h₀ (sA.den_code₁₂ p ρ h) (sB.den_code₁₂ p ρ h) (sb.den_el₂ p ρ h _ _))
    (fun p ρ h => related_inrAt h₀ _ _ (sb.el_rel p ρ h _ _))

/-- The second side of a judgement of types denotes every code that the first side denotes. -/
theorem Interp.den_conv {A A' : Tm m} {l : Nat} (s : Interp M Γ A A' (.sort l)) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) (A₀ : (M.C.S p).U l) (hA : DenotesTy M A p ρ l A₀) :
    DenotesTy M A' p ρ l A₀ :=
  tyW_closed (s.den_code₁₂ p ρ h) (denotesTy_functional (valuationRel_refl ρ) (s.den_code₁ p ρ h) hA)

/-- `Der.sumRecAnn`: the summands written on a case analysis may be replaced by equal ones. -/
def sumRecAnn (l l' : Nat) {A A' B B' : Tm m} {C c₁ c₂ : Tm (m + 1)} {x e t : Tm m}
    (sA : Interp M Γ A A' (.sort l)) (sB : Interp M Γ B B' (.sort l)) :
    Interp M Γ x (.sumRec l l' A B C c₁ c₂ e) t → Interp M Γ x (.sumRec l l' A' B' C c₁ c₂ e) t
  | .el s => .el
      { val₁ := s.val₁
        val₂ := s.val₂
        den₁ := s.den₁
        den₂ := fun p ρ h => denotes_sumRecAnn (sA.den_conv p ρ h) (sB.den_conv p ρ h) (s.den₂ p ρ h)
        rel := s.rel
        ty := s.ty }
  | .ty s => .ty
      { code₁ := s.code₁
        code₂ := s.code₂
        den₁ := s.den₁
        den₂ := fun p ρ h => denotesTy_sumRecAnn (sA.den_conv p ρ h) (sB.den_conv p ρ h) (s.den₂ p ρ h)
        rel := s.rel }

/-- The motive of a case analysis: the Kripke family of the codes of the first side over the code of the sum. -/
abbrev sumMotive {l l' : Nat} (h₀ : 1 ≤ l) {A B : Tm m} {C₁ C₂ : Tm (m + 1)} (sA : Interp M Γ A A (.sort l))
    (sB : Interp M Γ B B (.sort l)) (sC : Interp M (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l')) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) : KripkeFamily M.C (sumCode h₀ sA sB p ρ h) l' :=
  sC.fam₁ p ρ h _ (den_sumCode h₀ sA sB p ρ h)

theorem den_instInl {l l' : Nat} (h₀ : 1 ≤ l) {A B : Tm m} {C₁ C₂ : Tm (m + 1)}
    (sA : Interp M Γ A A (.sort l)) (sB : Interp M Γ B B (.sort l))
    (sC : Interp M (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l')) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (sA.code₁ p ρ h))) :
    DenotesTy M (Tm.instInl l A B C₁) q (extendAt ρ (sA.code₁ p ρ h) hq y) l'
      ((sumMotive h₀ sA sB sC p ρ h).fam hq ((M.sum.inl h₀ (sA.code₁ p ρ h) (sB.code₁ p ρ h)).f hq y)) :=
  denotesTy_instInl h₀ (C₀ := sumMotive h₀ sA sB sC p ρ h) (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h)
    (sC.den_fam₁ p ρ h _ _) q hq y

theorem den_instInr {l l' : Nat} (h₀ : 1 ≤ l) {A B : Tm m} {C₁ C₂ : Tm (m + 1)}
    (sA : Interp M Γ A A (.sort l)) (sB : Interp M Γ B B (.sort l))
    (sC : Interp M (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l')) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (sB.code₁ p ρ h))) :
    DenotesTy M (Tm.instInr l A B C₁) q (extendAt ρ (sB.code₁ p ρ h) hq y) l'
      ((sumMotive h₀ sA sB sC p ρ h).fam hq ((M.sum.inr h₀ (sA.code₁ p ρ h) (sB.code₁ p ρ h)).f hq y)) :=
  denotesTy_instInr h₀ (C₀ := sumMotive h₀ sA sB sC p ρ h) (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h)
    (sC.den_fam₁ p ρ h _ _) q hq y

/-- The left branch of a case analysis as a section, from the first side. -/
abbrev secInl₁ {l l' : Nat} (h₀ : 1 ≤ l) {A B : Tm m} {C₁ C₂ c₁ c₁' : Tm (m + 1)}
    (sA : Interp M Γ A A (.sort l)) (sB : Interp M Γ B B (.sort l))
    (sC : Interp M (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l'))
    (sc₁ : Interp M (Γ.snoc A) c₁ c₁' (Tm.instInl l A B C₁)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) :
    KripkeSection M.C (sA.code₁ p ρ h) (fun hq a => (sumMotive h₀ sA sB sC p ρ h).fam hq
      ((M.sum.inl h₀ (sA.code₁ p ρ h) (sB.code₁ p ρ h)).f hq a)) :=
  sc₁.sec₁ p ρ h _ (sA.den_code₁ p ρ h) _ (den_instInl h₀ sA sB sC p ρ h)

/-- The left branch of a case analysis as a section, from the second side. -/
abbrev secInl₂ {l l' : Nat} (h₀ : 1 ≤ l) {A B : Tm m} {C₁ C₂ c₁ c₁' : Tm (m + 1)}
    (sA : Interp M Γ A A (.sort l)) (sB : Interp M Γ B B (.sort l))
    (sC : Interp M (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l'))
    (sc₁ : Interp M (Γ.snoc A) c₁ c₁' (Tm.instInl l A B C₁)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) :
    KripkeSection M.C (sA.code₁ p ρ h) (fun hq a => (sumMotive h₀ sA sB sC p ρ h).fam hq
      ((M.sum.inl h₀ (sA.code₁ p ρ h) (sB.code₁ p ρ h)).f hq a)) :=
  sc₁.sec₂ p ρ h _ (sA.den_code₁ p ρ h) _ (den_instInl h₀ sA sB sC p ρ h)

/-- The right branch of a case analysis as a section, from the first side. -/
abbrev secInr₁ {l l' : Nat} (h₀ : 1 ≤ l) {A B : Tm m} {C₁ C₂ c₂ c₂' : Tm (m + 1)}
    (sA : Interp M Γ A A (.sort l)) (sB : Interp M Γ B B (.sort l))
    (sC : Interp M (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l'))
    (sc₂ : Interp M (Γ.snoc B) c₂ c₂' (Tm.instInr l A B C₁)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) :
    KripkeSection M.C (sB.code₁ p ρ h) (fun hq b => (sumMotive h₀ sA sB sC p ρ h).fam hq
      ((M.sum.inr h₀ (sA.code₁ p ρ h) (sB.code₁ p ρ h)).f hq b)) :=
  sc₂.sec₁ p ρ h _ (sB.den_code₁ p ρ h) _ (den_instInr h₀ sA sB sC p ρ h)

/-- The right branch of a case analysis as a section, from the second side. -/
abbrev secInr₂ {l l' : Nat} (h₀ : 1 ≤ l) {A B : Tm m} {C₁ C₂ c₂ c₂' : Tm (m + 1)}
    (sA : Interp M Γ A A (.sort l)) (sB : Interp M Γ B B (.sort l))
    (sC : Interp M (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l'))
    (sc₂ : Interp M (Γ.snoc B) c₂ c₂' (Tm.instInr l A B C₁)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) :
    KripkeSection M.C (sB.code₁ p ρ h) (fun hq b => (sumMotive h₀ sA sB sC p ρ h).fam hq
      ((M.sum.inr h₀ (sA.code₁ p ρ h) (sB.code₁ p ρ h)).f hq b)) :=
  sc₂.sec₂ p ρ h _ (sB.den_code₁ p ρ h) _ (den_instInr h₀ sA sB sC p ρ h)

/-- `Der.sumRecDF`. -/
def sumRecDF (l l' : Nat) (h₀ : 1 ≤ l) {A B e₁ e₂ : Tm m} {C₁ C₂ c₁ c₁' c₂ c₂' : Tm (m + 1)}
    (sA : Interp M Γ A A (.sort l)) (sB : Interp M Γ B B (.sort l))
    (sC : Interp M (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l'))
    (sc₁ : Interp M (Γ.snoc A) c₁ c₁' (Tm.instInl l A B C₁))
    (sc₂ : Interp M (Γ.snoc B) c₂ c₂' (Tm.instInr l A B C₁)) (se : Interp M Γ e₁ e₂ (.sum l A B)) :
    Interp M Γ (.sumRec l l' A B C₁ c₁ c₂ e₁) (.sumRec l l' A B C₂ c₁' c₂' e₂) (C₁.inst e₁) :=
  .el
    { val₁ := fun p ρ h => ⟨l', _, (M.sum.sumRec h₀ (sumMotive h₀ sA sB sC p ρ h)
        (secInl₁ h₀ sA sB sC sc₁ p ρ h) (secInr₁ h₀ sA sB sC sc₂ p ρ h)).f (K.refl p)
        (atR M.C (se.el₁ p ρ h _ (den_sumCode h₀ sA sB p ρ h)))⟩
      val₂ := fun p ρ h => ⟨l', _, (M.sum.sumRec h₀ (sumMotive h₀ sA sB sC p ρ h)
        (secInl₂ h₀ sA sB sC sc₁ p ρ h) (secInr₂ h₀ sA sB sC sc₂ p ρ h)).f (K.refl p)
        (atR M.C (se.el₂ p ρ h _ (den_sumCode h₀ sA sB p ρ h)))⟩
      den₁ := fun p ρ h => denotes_sumRec h₀ (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h)
        (sC.den_fam₁ p ρ h _ _)
        (fun _ hq y => sc₁.den_el₁ _ _ (valid_extendAt h (sA.den_code₁ p ρ h) hq y) _ _)
        (fun _ hq y => sc₂.den_el₁ _ _ (valid_extendAt h (sB.den_code₁ p ρ h) hq y) _ _)
        (se.den_el₁ p ρ h _ _)
      den₂ := fun p ρ h => denotes_sumRec h₀ (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h)
        (sC.den_fam₁₂ p ρ h _ _)
        (fun _ hq y => sc₁.den_el₂ _ _ (valid_extendAt h (sA.den_code₁ p ρ h) hq y) _ _)
        (fun _ hq y => sc₂.den_el₂ _ _ (valid_extendAt h (sB.den_code₁ p ρ h) hq y) _ _)
        (se.den_el₂ p ρ h _ _)
      rel := fun p ρ h => valueRel_iff.mpr (M.sum.sumRec_along (K.refl p) h₀
        (codeAlong_refl ((M.C.S p).codeEq_refl _)) (codeAlong_refl ((M.C.S p).codeEq_refl _))
        (familyAlong_refl _) (sc₁.sectionAlong_sec p ρ h _ _ _ _) (sc₂.sectionAlong_sec p ρ h _ _ _ _)
        (K.refl p) _ _ (atR_congr (se.el_rel p ρ h _ _)))
      ty := fun p ρ h => denotesTy_inst_fam (B₀ := sumMotive h₀ sA sB sC p ρ h) (sC.den_fam₁ p ρ h _ _)
        (se.den_el₁ p ρ h _ _) }

/-- `Der.iotaInl`. -/
def iotaInl (l l' : Nat) (h₀ : 1 ≤ l) {A B a : Tm m} {C c₁ c₂ : Tm (m + 1)}
    (sA : Interp M Γ A A (.sort l)) (sB : Interp M Γ B B (.sort l))
    (sC : Interp M (Γ.snoc (.sum l A B)) C C (.sort l'))
    (sc₁ : Interp M (Γ.snoc A) c₁ c₁ (Tm.instInl l A B C))
    (sc₂ : Interp M (Γ.snoc B) c₂ c₂ (Tm.instInr l A B C)) (sa : Interp M Γ a a A) :
    Interp M Γ (.sumRec l l' A B C c₁ c₂ (.inl l A B a)) (c₁.inst a) (C.inst (.inl l A B a)) :=
  .el
    { val₁ := fun p ρ h => ⟨l', _, (M.sum.sumRec h₀ (sumMotive h₀ sA sB sC p ρ h)
        (secInl₁ h₀ sA sB sC sc₁ p ρ h) (secInr₁ h₀ sA sB sC sc₂ p ρ h)).f (K.refl p)
        (atR M.C (inlAt h₀ _ _ (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h))))⟩
      val₂ := fun p ρ h => ⟨l', _, (secInl₁ h₀ sA sB sC sc₁ p ρ h).f (K.refl p)
        (atR M.C (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h)))⟩
      den₁ := fun p ρ h => denotes_sumRec h₀ (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h)
        (sC.den_fam₁ p ρ h _ _)
        (fun _ hq y => sc₁.den_el₁ _ _ (valid_extendAt h (sA.den_code₁ p ρ h) hq y) _ _)
        (fun _ hq y => sc₂.den_el₁ _ _ (valid_extendAt h (sB.den_code₁ p ρ h) hq y) _ _)
        (denotes_inlAt h₀ (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h) (sa.den_el₁ p ρ h _ _))
      den₂ := fun p ρ h => denotes_inst_sec (f := secInl₁ h₀ sA sB sC sc₁ p ρ h)
        (fun _ hq y => sc₁.den_el₁ _ _ (valid_extendAt h (sA.den_code₁ p ρ h) hq y) _ _)
        (sa.den_el₁ p ρ h _ _)
      rel := fun _ _ _ => valueRel_iff.mpr (related_sumRec_inlAt h₀ _ _ _ _)
      ty := fun p ρ h => denotesTy_inst_fam (B₀ := sumMotive h₀ sA sB sC p ρ h) (sC.den_fam₁ p ρ h _ _)
        (denotes_inlAt h₀ (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h) (sa.den_el₁ p ρ h _ _)) }

/-- `Der.iotaInr`. -/
def iotaInr (l l' : Nat) (h₀ : 1 ≤ l) {A B b : Tm m} {C c₁ c₂ : Tm (m + 1)}
    (sA : Interp M Γ A A (.sort l)) (sB : Interp M Γ B B (.sort l))
    (sC : Interp M (Γ.snoc (.sum l A B)) C C (.sort l'))
    (sc₁ : Interp M (Γ.snoc A) c₁ c₁ (Tm.instInl l A B C))
    (sc₂ : Interp M (Γ.snoc B) c₂ c₂ (Tm.instInr l A B C)) (sb : Interp M Γ b b B) :
    Interp M Γ (.sumRec l l' A B C c₁ c₂ (.inr l A B b)) (c₂.inst b) (C.inst (.inr l A B b)) :=
  .el
    { val₁ := fun p ρ h => ⟨l', _, (M.sum.sumRec h₀ (sumMotive h₀ sA sB sC p ρ h)
        (secInl₁ h₀ sA sB sC sc₁ p ρ h) (secInr₁ h₀ sA sB sC sc₂ p ρ h)).f (K.refl p)
        (atR M.C (inrAt h₀ _ _ (sb.el₁ p ρ h _ (sB.den_code₁ p ρ h))))⟩
      val₂ := fun p ρ h => ⟨l', _, (secInr₁ h₀ sA sB sC sc₂ p ρ h).f (K.refl p)
        (atR M.C (sb.el₁ p ρ h _ (sB.den_code₁ p ρ h)))⟩
      den₁ := fun p ρ h => denotes_sumRec h₀ (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h)
        (sC.den_fam₁ p ρ h _ _)
        (fun _ hq y => sc₁.den_el₁ _ _ (valid_extendAt h (sA.den_code₁ p ρ h) hq y) _ _)
        (fun _ hq y => sc₂.den_el₁ _ _ (valid_extendAt h (sB.den_code₁ p ρ h) hq y) _ _)
        (denotes_inrAt h₀ (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h) (sb.den_el₁ p ρ h _ _))
      den₂ := fun p ρ h => denotes_inst_sec (f := secInr₁ h₀ sA sB sC sc₂ p ρ h)
        (fun _ hq y => sc₂.den_el₁ _ _ (valid_extendAt h (sB.den_code₁ p ρ h) hq y) _ _)
        (sb.den_el₁ p ρ h _ _)
      rel := fun _ _ _ => valueRel_iff.mpr (related_sumRec_inrAt h₀ _ _ _ _)
      ty := fun p ρ h => denotesTy_inst_fam (B₀ := sumMotive h₀ sA sB sC p ρ h) (sC.den_fam₁ p ρ h _ _)
        (denotes_inrAt h₀ (sA.den_code₁ p ρ h) (sB.den_code₁ p ρ h) (sb.den_el₁ p ρ h _ _)) }

end Full

end SheafModel
