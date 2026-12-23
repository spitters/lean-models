/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.StageFormula.Sound

/-!
# Completeness of the witnesses of `z = Def(A)`

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`.

* `closedS_codes`: the set of all codes of formulas is code-closed;
* `correct_of_sat`: the satisfaction relation of `A` obeys Tarski's clauses on all codes;
* `defEqSem_complete`: **the witnesses of `z = Def(A)` exist**: with the set `X` of the valuation
  codes over `A` and the satisfaction relation `T` of `A` in the domain `D`, `N.DefEqSem` holds for
  `Def(A)`;
* `defEqSem_iff`: in a domain holding valuation codes, `X` and `T`, the statement `N.DefEqSem`
  is equivalent to `z = Def(A)`.

Counterpart: Devlin, *Constructibility*, II.2 (the function `M ↦ Def(M)` is `Δ₁` over limit
levels, completeness direction); Jech, *Set Theory*, Lemma 13.14.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ.NatStages

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S} (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w)) {K A X T : S}
  (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ))

include noLast hK

/-- The set of all codes of formulas is code-closed. -/
theorem closedS_codes : N.ClosedS K := N.closedS_iff.2 fun d hd => by
  jobtain ⟨ψ, hψ⟩ := (hK d).1 hd
  exact N.closed_of_code noLast ψ hψ fun χ d' hd' _ => (hK d').2 (ret ⟨χ, hd'⟩)

variable (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
  (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v))
  (hT : ∀ ψ d s v, N.IsCode d ψ → N.IsValCode s v → (∀ x ∈ v, M.mem x A) → (M.Rel T d s ↔ M.SatIn A ψ v))

include hX hcode hT

/-- The satisfaction relation of `A` obeys Tarski's clauses on the set of all codes. -/
theorem correct_of_sat :
    M.CorrectSem T K X A N.omega (N.numeral 0) (N.numeral 1) (N.numeral 2) (N.numeral 3) (N.numeral 4) := by
  refine ⟨N.closedS_codes noLast hK, fun d hd s hs => ?_⟩
  jobtain ⟨ψ, hψ⟩ := (hK d).1 hd
  jobtain ⟨v, hv, hsv⟩ := (hX s).1 hs
  have hcl := N.clause_iff noLast hX hcode ψ d hψ (fun χ d' hd' _ =>
    ⟨(hK d').2 (ret ⟨χ, hd'⟩), fun s' v' hs' hv' => hT χ d' s' v' hd' hs' hv'⟩) s v hsv hv
  exact (hT ψ d s v hψ hsv hv).trans hcl.symm

/-- **The witnesses of `z = Def(A)` exist**: the set `X` of all valuation codes over `A` and the
satisfaction relation `T` of `A` witness `N.DefEqSem` for `Def(A)` in any domain containing them. -/
theorem defEqSem_complete {D : S → Prop} {z : S} (hz : ∀ y, M.mem y z ↔ M.DefMem A y) (hDX : D X) (hDT : D T) :
    N.DefEqSem D K z A := by
  have hiff := N.defSem_iff noLast hT hX hcode hK
  refine ret ⟨X, hDX, T, hDT, fun s hs => ?_, fun s _ h => ?_,
    N.correct_of_sat noLast hK hX hcode hT, fun y' hy' => (hiff y').2 ((hz y').1 hy'),
    fun c hc a ha => ?_⟩
  · exact map (fun ⟨v, hvA, hcv⟩ =>
        ⟨N.numeral v.length, (N.mem_omega _).2 (ret ⟨_, rfl⟩), N.valCode_isFun noLast hcv hvA⟩)
      ((hX s).1 hs)
  · jobtain ⟨n, hn, hf⟩ := h
    jobtain ⟨k, rfl⟩ := (N.mem_omega n).1 hn
    exact (hX s).2 (map (fun ⟨v, _, hvA, hcv⟩ => ⟨v, hvA, hcv⟩) (N.isFun_valCode noLast hf))
  · jobtain ⟨φ, hcφ⟩ := (hK c).1 hc
    jobtain ⟨av, hav, ha'⟩ := (hX a).1 ha
    jobtain ⟨y', hy'⟩ := M.exists_defPhi noLast φ A av
    refine ret ⟨y', (hz y').2 (ret ⟨φ, av, hav, hy'⟩), fun x hx => ((hy' x).1 hx).1, fun x hxA =>
      (hy' x).trans ⟨fun ⟨_, hsat⟩ => ?_, fun h => ⟨hxA, ?_⟩⟩⟩
    · have hxav := cons_mem hxA hav
      exact map (fun ⟨s', hs'⟩ => ⟨s', (hX s').2 (ret ⟨_, hxav, hs'⟩), (N.consF_iff noLast ha' hav).2 hs',
        (hT φ c s' (x :: av) hcφ hs' hxav).2 hsat⟩) (hcode (x :: av) hxav)
    · jobtain ⟨s', _, hcons, hrel⟩ := h
      exact (hT φ c s' (x :: av) hcφ ((N.consF_iff noLast ha' hav).1 hcons) (cons_mem hxA hav)).1 hrel

omit hcode in
/-- In a domain `D` holding the valuation codes over `A`, the set `X` of them and the satisfaction
relation `T` of `A`, **`N.DefEqSem` says `z = Def(A)`**. -/
theorem defEqSem_iff {D : S → Prop} {z : S}
    (hcodeD : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v ∧ D s)) (hDX : D X) (hDT : D T) :
    N.DefEqSem D K z A ↔ ∀ y, M.mem y z ↔ M.DefMem A y :=
  ⟨N.defEqSem_sound_dom noLast hK hcodeD, fun hz => N.defEqSem_complete noLast hK hX
    (fun v hv => map (fun ⟨s, hs, _⟩ => ⟨s, hs⟩) (hcodeD v hv)) hT hz hDX hDT⟩

end Constructible.Univ.NatStages
