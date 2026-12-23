/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.Pi
import Constructive.Interpretation.Nat
import Constructive.Interpretation.Substitution
import Constructive.Interpretation.Coherence
import Constructive.Interpretation.Sigma
import Constructive.Interpretation.Sum
import Constructive.Interpretation.Quotient
import Constructive.Interpretation.Occurrence
import Constructive.Interpretation.Irrelevance
import Constructive.TypeTheory.ShapeConditions

/-!
# Soundness of the type theory over the interface

`sound`: **every bounded derivation is valid over the interface** (`Sem`): equal values, membership,
definability, and a majorant. All rules of `Der` are treated, and the only hypothesis on the derivation is
`Der.Bounded 5`.

The judgement is interpreted in the context `Γ.fix`: the variables that a bounded derivation cannot use
(`Ctx.bad`: the type is a sort from `Sort 2` on, or mentions such a variable) get the type `Nat`. Such
variables arise only from the contexts of `instDF` and `substDF`, whose types are not checked; they do not occur
in the judgement (`noBad`, `Constructive.Interpretation.Occurrence`), and the value does not depend on them
(`Constructive.Interpretation.Irrelevance`). A context whose
types are derived is not changed by `Ctx.fix` (`fixT`).

The side conditions of the rule lemmas (shapes of types and of substituents) are discharged by the syntactic
theorems of `Constructive.TypeTheory.Shape`, `Constructive.TypeTheory.ShapeConditions` and `Constructive.Interpretation.Occurrence`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

variable [Truth] {S : Type v} {Bt : Type u} {M : GFrame S Bt}

theorem lv {l : Nat} (h : l + 2 < 5) : l ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_right h)

/-- A context extended by a derived type is not changed by `Ctx.fix` at the new variable. -/
theorem fixT {n : Nat} {Γ : Ctx n} {A A' : Tm n} {l : Nat} (d : Der Γ A A' (.sort l)) (hd : d.Bounded 5)
    (hl : l + 2 < 5) : (Γ.snoc A).fix = Γ.fix.snoc A := Ctx.fix_snoc_good (ty_good d hd (lv hl)).1

theorem fixT' {n : Nat} {Γ : Ctx n} {A A' : Tm n} {l : Nat} (d : Der Γ A A' (.sort l)) (hd : d.Bounded 5)
    (hl : l + 2 < 5) : (Γ.snoc A').fix = Γ.fix.snoc A' := Ctx.fix_snoc_good (ty_good d hd (lv hl)).2

theorem fixNat {n : Nat} (Γ : Ctx n) : (Γ.snoc .nat).fix = Γ.fix.snoc .nat := Ctx.fix_snoc_good rfl

theorem Sem.cast {n : Nat} {Γ Γ' : Ctx n} {x y t : Tm n} (s : Sem M Γ x y t) (h : Γ = Γ') : Sem M Γ' x y t :=
  h ▸ s

/-- **Soundness over the interface, with majorants**: every bounded derivation of a judgement in `Γ` gives a valid
judgement in `Γ.fix`. -/
theorem sound : ∀ {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t), d.Bounded 5 →
    Sem M Γ.fix e₁ e₂ t := by
  intro n Γ e₁ e₂ t d
  induction d with
  | @var n Γ i l d ih =>
    intro hd
    have h : Γ.bad i = false := (noBad (Der.var i l d) hd).1
    have s := Sem.var (M := M) (Γ := Γ.fix) i
    rwa [get_fix h] at s
  | symm d ih => intro hd; exact (ih hd).symm
  | trans d₁ d₂ ih₁ ih₂ => intro hd; exact (ih₁ hd.1).trans (ih₂ hd.2)
  | sortDF l => intro _; exact Sem.sort l
  | piDF l₁ l₂ dA dB₁ dB₂ ihA ih₁ ih₂ =>
    intro hd
    obtain ⟨h1, _, hA, hB, _⟩ := hd
    exact Sem.pi (ty_sh_eq dA hA) (ty_sh_eq dB₁ hB) (fun h => (ty_small dA hA h).1) (ihA hA)
      ((ih₁ hB).cast (fixT dA hA h1))
  | lamDF l₁ l₂ dA dB₁ dB₂ db₁ db₂ ihA ihB₁ ihB₂ ihb₁ ihb₂ =>
    intro hd
    obtain ⟨h1, h2, hA, hB, _, hb, _⟩ := hd
    exact Sem.lam (fun h => (ty_small dA hA h).1) (fun h => (ty_small dB₁ hB h).1)
      (ty_ne_sort dB₁ hB (lv h2)).1 (ihA hA) ((ihB₁ hB).cast (fixT dA hA h1))
      ((ihb₁ hb).cast (fixT dA hA h1))
  | appDF l₁ l₂ dA dB df da ihA ihB ihf iha =>
    intro hd
    obtain ⟨h1, _, hA, hB, hf, ha⟩ := hd
    exact Sem.app (fun h => (ty_small dA hA h).1) (fun h => (ty_small dB hB h).1)
      (elt_small da ha dA hA (lv h1)).1 (ty_ne_sort dA hA (lv h1)).1 (lv h1) (ihf hf) (iha ha)
  | defeqDF l dt d iht ih =>
    intro hd
    obtain ⟨hl, ht, hd'⟩ := hd
    exact (ih hd').conv (ty_ne_sort dt ht (lv hl)).1 (fun ρ h => (iht ht).eq ρ h)
      (congrArg toR (ty_sh_eq dt ht))
  | beta l₁ l₂ dA dB db da ihA ihB ihb iha =>
    intro hd
    obtain ⟨h1, h2, hA, hB, hb, ha⟩ := hd
    exact Sem.beta (elt_small da ha dA hA (lv h1)).1 (ty_ne_sort dA hA (lv h1)).1
      (ty_ne_sort dB hB (lv h2)).1 ((ihB hB).cast (fixT dA hA h1)) ((ihb hb).cast (fixT dA hA h1)) (iha ha)
  | eta l₁ l₂ dA dB df ihA ihB ihf =>
    intro hd
    exact Sem.eta (ihf hd.2.2.2.2)
  | proofIrrel dp d₁ d₂ ihp ih₁ ih₂ =>
    intro hd
    obtain ⟨_, hp, h1, h2⟩ := hd
    exact Sem.proofIrrel (ty_ne_sort dp hp (Nat.zero_le 2)).1 (ihp hp) (ih₁ h1) (ih₂ h2)
  | zeta l₁ l₂ dA dv dr db ihA ihv ihr ihb =>
    intro hd
    obtain ⟨h1, _, hA, hv, _, hb⟩ := hd
    exact Sem.zeta (elt_small dv hv dA hA (lv h1)).1 (ihb hb)
  | eqDF l dA da db ihA iha ihb =>
    intro hd
    exact Sem.eqTy (iha hd.2.2.1) (ihb hd.2.2.2)
  | reflDF l dA da ihA iha => intro _; exact Sem.refl
  | eqRecDF l₁ l dA da dC dr db dp ihA iha ihC ihr ihb ihp =>
    intro hd
    obtain ⟨h1, hl, hA, ha, hC, hr, hb, hp⟩ := hd
    exact Sem.eqRec (elt_small da ha dA hA (lv h1)).1 (elt_small db hb dA hA (lv h1)).1
      (elt_small_of_ne dp hp (fun e => by cases e)).1
      (inst2_ne_big (ty_ne_sort dC hC (lv hl)).1 (elt_ne_sort da ha dA hA).1 (fun k e => by cases e))
      (ihr hr) (ihp hp)
  | eqIota l₁ l dA da dC dr ihA iha ihC ihr =>
    intro hd
    exact Sem.eqIota (ihr hd.2.2.2.2.2)
  | sigDF l₁ l₂ dA dB₁ dB₂ ihA ih₁ ih₂ =>
    intro hd
    obtain ⟨h1, _, _, hA, hB, _⟩ := hd
    exact Sem.sig (ty_sh_eq dA hA) (ty_sh_eq dB₁ hB) (fun h => (ty_small dA hA h).1) (ihA hA)
      ((ih₁ hB).cast (fixT dA hA h1))
  | pairDF l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd
    obtain ⟨h1, h2, _, hA, hB, ha, hb⟩ := hd
    exact Sem.pair (fun h => (ty_small dA hA h).1) (fun h => (ty_small dB hB h).1)
      (elt_small da ha dA hA (lv h1)).1 (ty_ne_sort dA hA (lv h1)).1
      (inst_ne_big (ty_ne_sort dB hB (lv h2)).1 (elt_ne_sort da ha dA hA).1)
      ((ihB hB).cast (fixT dA hA h1)) (iha ha) (ihb hb)
  | fstDF l₁ l₂ dA dB dp ihA ihB ihp =>
    intro hd
    obtain ⟨_, h2, _, hA, hB, hp⟩ := hd
    exact Sem.fst (fun h => (ty_small dA hA h).1) (fun h => (ty_small dB hB h).1) (lv h2) (ihp hp)
  | sndDF l₁ l₂ dA dB dp ihA ihB ihp =>
    intro hd
    obtain ⟨h1, _, _, hA, hB, hp⟩ := hd
    exact Sem.snd (fun h => (ty_small dA hA h).1) (fun h => (ty_small dB hB h).1) (lv h1) (ihp hp)
  | fstBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd
    exact Sem.fstBeta (iha hd.2.2.2.2.2.1)
  | sndBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd
    exact Sem.sndBeta (ihb hd.2.2.2.2.2.2)
  | sigEta l₁ l₂ dA dB dp ihA ihB ihp =>
    intro hd
    exact Sem.sigEta (ihp hd.2.2.2.2.2)
  | quotDF l dA dr ihA ihr =>
    intro hd
    obtain ⟨_, _, hA, hr⟩ := hd
    exact Sem.quot (ty_sh_eq dA hA) (ihA hA) (ihr hr)
  | quotMkDF l dA dr da ihA ihr iha =>
    intro hd
    obtain ⟨hl, _, hA, hr, ha⟩ := hd
    exact Sem.quotMk (ty_ne_sort dA hA (lv hl)).1 (ihA hA) (ihr hr) (iha ha)
  | quotSoundDF l dA dr da db dp ihA ihr iha ihb ihp =>
    intro hd
    obtain ⟨hl, _, hA, hr, ha, hb, hp⟩ := hd
    exact Sem.quotSound (ty_ne_sort dA hA (lv hl)).1 (ihA hA) (ihr hr) (iha ha) (ihb hb) (ihp hp)
  | quotLiftDF l l₂ dA dr dB df dh dq ihA ihr ihB ihf ihh ihq =>
    intro hd
    obtain ⟨hl, _, _, hA, hr, hB, hf, hh, hq⟩ := hd
    exact Sem.quotLift (fun h => (ty_small dA hA h).1) (fun h => (ty_small dB hB h).1) (lv hl)
      (ihf hf) (ihh hh) (ihq hq)
  | quotIndDF l dA dr dβ dh dq ihA ihr ihβ ihh ihq =>
    intro hd
    obtain ⟨_, _, hA, hr, hβ, hh, hq⟩ := hd
    exact Sem.quotInd (ty_small dβ hβ (by decide)).1 (elt_small_of_ne dq hq (fun e => by cases e)).1
      (ihh hh) (ihq hq)
  | quotLiftIota l l₂ dA dr dB df dh da ihA ihr ihB ihf ihh iha =>
    intro hd
    obtain ⟨hl, _, _, hA, hr, hB, hf, hh, ha⟩ := hd
    exact Sem.quotLiftIota (ty_ne_sort dA hA (lv hl)).1 (fun h => (ty_small dA hA h).1)
      (fun h => (ty_small dB hB h).1) (lv hl) (ihA hA) (ihr hr) (ihf hf) (ihh hh) (iha ha)
  | natDF => intro _; exact Sem.nat
  | zeroDF => intro _; exact Sem.zero
  | succDF d ih => intro hd; exact (ih hd.2).succ
  | @recDF n Γ l C₁ C₂ z₁ z₂ e₁ e₂ s₁ s₂ dC dz ds de ihC ihz ihs ihe =>
    intro hd
    obtain ⟨_, hl, hC, hz, hs, he⟩ := hd
    exact Sem.natRec (ty_ne_sort dC hC (lv hl)).1 (ihz hz)
      ((ihs hs).cast ((fixT dC hC hl).trans (congrArg (fun X => Ctx.snoc X C₁) (fixNat Γ))))
      ((ihC hC).cast (fixNat Γ)) (elt_small_of_ne de he (fun e => by cases e)).1 (ihe he)
  | iotaZero l dC dz ds ihC ihz ihs =>
    intro hd
    exact Sem.iotaZero (ihz hd.2.2.2.1)
  | @iotaSucc n Γ l C z e s dC dz ds de ihC ihz ihs ihe =>
    intro hd
    obtain ⟨_, hl, hC, hz, hs, he⟩ := hd
    exact Sem.iotaSucc (ty_ne_sort dC hC (lv hl)).1 (ihz hz)
      ((ihs hs).cast ((fixT dC hC hl).trans (congrArg (fun X => Ctx.snoc X C) (fixNat Γ))))
      ((ihC hC).cast (fixNat Γ)) (elt_small_of_ne de he (fun e => by cases e)).1 (ihe he)
  | sumDF l dA dB ihA ihB =>
    intro hd
    obtain ⟨h1, _, hA, hB⟩ := hd
    exact Sem.sum h1 (ty_sh_eq dA hA) (ty_sh_eq dB hB) (ihA hA) (ihB hB)
  | inlDF l dA dB da ihA ihB iha =>
    intro hd
    obtain ⟨_, hl, hA, hB, ha⟩ := hd
    exact Sem.inl (ty_ne_sort dA hA (lv hl)).1 (iha ha)
  | inrDF l dA dB db ihA ihB ihb =>
    intro hd
    obtain ⟨_, hl, hA, hB, hb⟩ := hd
    exact Sem.inr (ty_ne_sort dB hB (lv hl)).1 (ihb hb)
  | sumRecDF l l' dA dB dC dc₁ dc₂ de ihA ihB ihC ih₁ ih₂ ihe =>
    intro hd
    obtain ⟨_, hl, hl', hA, hB, hC, h1, h2, he⟩ := hd
    exact Sem.sumRec (ty_ne_sort dC hC (lv hl')).1 ((ih₁ h1).cast (fixT dA hA hl))
      ((ih₂ h2).cast (fixT dB hB hl))
      (fun h => (ty_small dA hA h).1) (fun h => (ty_small dB hB h).1)
      (elt_small_of_ne de he (fun e => by cases e)).1 (ihA hA) (ihB hB) (ihe he)
  | iotaInl l l' dA dB dC dc₁ dc₂ da ihA ihB ihC ih₁ ih₂ iha =>
    intro hd
    obtain ⟨_, hl, hl', hA, hB, hC, h1, h2, ha⟩ := hd
    exact Sem.iotaInl (ty_ne_sort dC hC (lv hl')).1 ((ih₁ h1).cast (fixT dA hA hl))
      ((ih₂ h2).cast (fixT dB hB hl))
      (fun h => (ty_small dA hA h).1) (fun h => (ty_small dB hB h).1)
      (elt_small da ha dA hA (lv hl)).1 (ty_ne_sort dA hA (lv hl)).1 (ihA hA) (ihB hB) (iha ha)
  | iotaInr l l' dA dB dC dc₁ dc₂ db ihA ihB ihC ih₁ ih₂ ihb =>
    intro hd
    obtain ⟨_, hl, hl', hA, hB, hC, h1, h2, hb⟩ := hd
    exact Sem.iotaInr (ty_ne_sort dC hC (lv hl')).1 ((ih₁ h1).cast (fixT dA hA hl))
      ((ih₂ h2).cast (fixT dB hB hl))
      (fun h => (ty_small dA hA h).1) (fun h => (ty_small dB hB h).1)
      (elt_small db hb dB hB (lv hl)).1 (ty_ne_sort dB hB (lv hl)).1 (ihA hA) (ihB hB) (ihb hb)
  | unitDF l => intro _; exact Sem.unit l
  | starDF l => intro _; exact Sem.star l
  | unitEta l d ih => intro hd; exact Sem.unitEta (ih hd.2.2)
  | appAnn l₁ l₂ dA dB d ihA ihB ih =>
    intro hd
    exact Sem.appAnn (ih hd.2.2.2.2)
  | lamAnn l₁ l₂ dA dB d ihA ihB ih =>
    intro hd
    exact Sem.lamAnn (ihA hd.2.2.1) (ih hd.2.2.2.2)
  | sumRecAnn l l' dA dB d ihA ihB ih =>
    intro hd
    exact Sem.sumRecAnn (ihA hd.2.2.1) (ihB hd.2.2.2.1) (ih hd.2.2.2.2)
  | annCoh hx hy hs dx dy ihx ihy => intro hd; exact (ihx hd.1).annCoh hs
  | annCohSig hx hy hs dx dy ihx ihy => intro hd; exact (ihx hd.1).annCohSig hs
  | annCohQ hx hy hs dx dy ihx ihy => intro hd; exact (ihx hd.1).annCohQ hs
  | wkDF l dA d ihA ih =>
    intro hd
    exact ((ih hd.2.2).wk).cast (fixT dA hd.2.1 hd.1).symm
  | instDF da d iha ih =>
    intro hd
    have hb := noBad d hd.2
    exact Sem.instB hb.1 hb.2.1 hb.2.2 (inst_small da hd.1) (iha hd.1) (ih hd.2)
  | ctxConv l dA d ihA ih =>
    intro hd
    exact (Sem.ctxConv (congrArg toR (ty_sh_eq dA hd.2.1)) (ihA hd.2.1)
      ((ih hd.2.2).cast (fixT dA hd.2.1 hd.1))).cast (fixT' dA hd.2.1 hd.1).symm
  | substDF σ dσ d ihσ ih =>
    intro hd
    have hb := noBad d hd.2
    exact Sem.substB σ hb.1 hb.2.1 hb.2.2 (fun _ h => subst_small dσ hd.1 h)
      (fun _ h => subst_get_ne_big dσ hd.1 h) (fun _ h => get_good h) (fun i _ => ihσ i (hd.1 i))
      (ih hd.2)

end Constructive
