/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.SkolemTerm
import Constructible.Condensation.StageIsomorphism
import Constructive.Bound.Next

/-!
# `pow` for data

**`powData`: the statement `PowData` of `Constructive.Bound.Next` holds**: a set of `L Θ` whose members lie in the
stage of a datum `b` lies in the stage of `nxt b`.

Let `x` have its members in the stage `a` of `b`, and suppose that `x` is not in the stage `a'` of `nxt b`. Take a
stage `δ` containing `x`. The stage-closed hull of `L_a ∪ {x}` in `L_δ` collapses onto a stage, by an isomorphism
that is the identity on `L_a ∪ {x}` (`UnivC.condensation_good`), so every `d < a'` is the collapse of the value of a
Skolem term over `L_a` and `x` (`UnivC.exists_term_of_lt`).

* The base indices of the terms are the sets of `L (den b)`: `den b` is isomorphic to the initial segment of `Θ`
  below `a`, so each set of `L_a` has a partner in `L (den b)` (`Constructible.Condensation.StageIsomorphism`).
* `encF`, `encL`, `enc_inj`: **a Skolem term is a formula and a list of parameters**. The terms are finite trees; the
  formula codes the tree with its formulas, the list has the base indices at the leaves. This gives the terms of
  the hull, which are nested, as elements of `SkT (den b)`.
* So the segment below `a'` is an image of `SkT (den b)`, and is below `nxtW (den b)` (`lt_nxtW_of_surj`); but it is
  isomorphic to `nxtW (den b)`.

The proof uses the stage-closed hull and its collapse, not `UnivC.condensation`.

Counterpart: Gödel's proof of GCH in `L`: `P(L_α) ∩ L ⊆ L_{α⁺}` (Devlin, *Constructibility*, II.5.5); the bound is
the Hartogs datum in place of the cardinal successor.
-/

set_option linter.concreteInstances false

namespace Constructible.Modal

open Truth
open Hierarchy.L (SkolemTerm)

universe i

/-! ## A Skolem term as a formula and a list -/

section Enc

variable {B : Type i}

/-- The tree of a term, with its formulas, as a formula. -/
def encF : SkolemTerm B → Form
  | .base _ => .eq 0 0
  | .param => .eq 0 1
  | .nil => .eq 0 2
  | .cons t ts => .and (encF t) (encF ts)
  | .wit φ ts => .neg (.and (Rel.toModal φ) (encF ts))
  | .stage t => .ex (encF t)

/-- The base indices of a term, from left to right. -/
def encL : SkolemTerm B → List (Option B)
  | .base b => [some b]
  | .param => []
  | .nil => []
  | .cons t ts => encL t ++ encL ts
  | .wit _ ts => encL ts
  | .stage t => encL t

theorem enc_append (t : SkolemTerm B) : ∀ (t' : SkolemTerm B) (r r' : List (Option B)), encF t = encF t' →
    encL t ++ r = encL t' ++ r' → t = t' ∧ r = r' := by
  induction t with
  | base b =>
    intro t' r r' h hl
    cases t' with
    | base b' =>
      injection hl with h1 h2
      cases h1
      exact ⟨rfl, h2⟩
    | param => cases h
    | nil => cases h
    | cons t ts => cases h
    | wit φ ts => cases h
    | stage t => cases h
  | param =>
    intro t' r r' h hl
    cases t' with
    | base b' => cases h
    | param => exact ⟨rfl, hl⟩
    | nil => cases h
    | cons t ts => cases h
    | wit φ ts => cases h
    | stage t => cases h
  | nil =>
    intro t' r r' h hl
    cases t' with
    | base b' => cases h
    | param => cases h
    | nil => exact ⟨rfl, hl⟩
    | cons t ts => cases h
    | wit φ ts => cases h
    | stage t => cases h
  | cons t ts ih₁ ih₂ =>
    intro t' r r' h hl
    cases t' with
    | base b' => cases h
    | param => cases h
    | nil => cases h
    | cons t' ts' =>
      injection h with h1 h2
      simp only [encL, List.append_assoc] at hl
      obtain ⟨rfl, hl'⟩ := ih₁ t' _ _ h1 hl
      obtain ⟨rfl, hr⟩ := ih₂ ts' _ _ h2 hl'
      exact ⟨rfl, hr⟩
    | wit φ ts => cases h
    | stage t => cases h
  | wit φ ts ih =>
    intro t' r r' h hl
    cases t' with
    | base b' => cases h
    | param => cases h
    | nil => cases h
    | cons t ts => cases h
    | wit φ' ts' =>
      injection h with h
      injection h with h1 h2
      cases Rel.toModal_inj h1
      obtain ⟨rfl, hr⟩ := ih ts' _ _ h2 hl
      exact ⟨rfl, hr⟩
    | stage t => cases h
  | stage t ih =>
    intro t' r r' h hl
    cases t' with
    | base b' => cases h
    | param => cases h
    | nil => cases h
    | cons t ts => cases h
    | wit φ ts => cases h
    | stage t' =>
      injection h with h
      obtain ⟨rfl, hr⟩ := ih t' _ _ h hl
      exact ⟨rfl, hr⟩

/-- **A term is determined by its formula and its list.** -/
theorem enc_inj {t t' : SkolemTerm B} (h : (encF t, encL t) = (encF t', encL t')) : t = t' :=
  (enc_append t t' [] [] (congrArg Prod.fst h) (congrArg (· ++ []) (congrArg Prod.snd h))).1

end Enc

/-! ## The subsets of a stage, from a bound for the images of the terms -/

section Low

variable [Truth] [HasUC.{i}]

/-- `PowAt` is closed. -/
theorem powAt_of_J {W : Type i} {o : WO W} {a a' : W} (h : J (PowAt o a a')) : PowAt o a a' := fun x hx =>
  have : Closed (stageAt o a' x) := inferInstanceAs (Closed (U.stageLt o (Val.of a') x))
  Closed.out (map (fun k => k x hx) h)

/-- **A set whose members lie in the stage of `a` lies in the stage of `a'`**, when `Θ` has no last element, `W` is
isomorphic to the segment below `a`, and the segment below `a'` is not the image of the Skolem terms over `L W` under
a closed, functional relation. -/
theorem powAt_of_no_surj (W Θ : WellOrderType.{i}) (a a' : Θ.carrier) (f : WellOrderType.Iso W (Θ.seg a))
    (hub : ∀ c, J (∃ d, Θ.wo.lt c d))
    (hno : ∀ R : SkT W → (Θ.seg a').carrier → Prop, (∀ t b, Closed (R t b)) → (∀ t b b', R t b → R t b' → b = b') →
      (∀ b, J (∃ t, R t b)) → J False) : PowAt Θ.wo a a' := by
  intro x hx
  let M₁ := Univ.values W.wo
  let M := UnivC.values Θ.wo
  have := M.eqS_closed
  -- the stage of `a` and `L W`
  let E : HasUC.Val W.carrier → HasUC.Val Θ.carrier → Prop := fun v₁ v₂ =>
    J (∃ w, v₁ = Val.of w ∧ v₂ = Val.of (f.toEquiv w).1)
  have low : ∀ w₂, M.o.lt w₂ (Val.of a) → J (∃ w, w₂ = Val.of (f.toEquiv w).1) := by
    intro w₂ hw₂
    jobtain ⟨e, rfl⟩ := Val.exists_of w₂
    have he : Θ.wo.lt e a := (Θ.wo.val_lt e a).1 hw₂
    let e' : (Θ.seg a).carrier := ⟨e, he⟩
    exact ret ⟨f.toEquiv.symm e',
      congrArg (fun c : (Θ.seg a).carrier => Val.of c.1) (f.toEquiv.apply_symm_apply e').symm⟩
  have hE : ∀ v₂ v₁, E v₁ v₂ → Univ.StageSim M₁ M.toUniv v₁ v₂ := by
    refine Univ.stageSim_of (E := E) (fun v₁ v₂ w₁ hv hw => ?_) fun v₁ v₂ w₂ hv hw => ?_
    · jobtain ⟨w, rfl, rfl⟩ := hv
      jobtain ⟨e, rfl⟩ := Val.exists_of w₁
      exact ret ⟨Val.of (f.toEquiv e).1, (Θ.wo.val_lt _ _).2 ((f.map_lt e w).1 ((W.wo.val_lt e w).1 hw)),
        ret ⟨e, rfl, rfl⟩⟩
    · jobtain ⟨w, rfl, rfl⟩ := hv
      jobtain ⟨e, rfl⟩ := low w₂ (M.o.trans hw ((Θ.wo.val_lt _ _).2 (f.toEquiv w).2))
      exact ret ⟨Val.of e, (W.wo.val_lt _ _).2 ((f.map_lt e w).2 ((Θ.wo.val_lt _ _).1 hw)), ret ⟨e, rfl, rfl⟩⟩
  have hbase : ∀ z, M.stageLt (Val.of a) z → J (∃ u, Univ.Sim M₁ M.toUniv u z) := fun z hz =>
    map (fun ⟨u, _, _, _, hs⟩ => ⟨u, hs⟩) (Univ.exists_sim (M₁ := M₁) (P := fun _ => True) (fun w₂ hw₂ => by
      jobtain ⟨w, rfl⟩ := low w₂ hw₂
      exact ret ⟨Val.of w, trivial, hE _ _ (ret ⟨w, rfl, rfl⟩)⟩) hz)
  -- suppose that `x` is not in the stage of `a'`
  show M.stageLt (Val.of a') x
  jcases em (M.stageLt (Val.of a') x) with h | hno'
  · exact h
  refine absurd' ?_
  -- a stage above `a` with `x`
  jobtain ⟨n, rfl⟩ := M.denote_surj x
  jobtain ⟨d, had, hnd, _⟩ := M.o.exists_max (Val.of a) (M.stage n)
  jobtain ⟨d, rfl⟩ := Val.exists_of d
  jobtain ⟨δ, hdδ⟩ := hub d
  have hdδ' : M.o.lt (Val.of d) (Val.of δ) := (Θ.wo.val_lt _ _).2 hdδ
  have haδ : M.o.le (Val.of a) (Val.of δ) := M.o.le_of_lt (M.o.lt_of_le_of_lt had hdδ')
  have hxδ : M.stageLt (Val.of δ) (M.denote n) := ret ⟨n, rfl, M.o.lt_of_le_of_lt hnd hdδ'⟩
  let H := M.StageHull (Val.of δ) (M.hullBase (Val.of a) (M.denote n))
  -- the terms are mapped onto the segment below `a'`
  refine hno (fun s e => J (∃ t : SkolemTerm (U W.wo), (encF t, encL t) = s ∧
    ∃ y, M.Val (Val.of δ) (Univ.Sim M₁ M.toUniv) (M.denote n) t [y] ∧ M.coll H y = M.ordL (Val.of e.1)))
    (fun _ _ => inferInstance) ?_ ?_
  · intro s e e' h h'
    jobtain ⟨t, ht, y, hy, hc⟩ := h
    jobtain ⟨t', ht', y', hy', hc'⟩ := h'
    obtain rfl := enc_inj (ht.trans ht'.symm)
    have hyy : y = y' := (List.cons.inj (UnivC.val_func (M := M) (c := Univ.Sim M₁ M.toUniv)
      (fun _ _ _ h h' => Univ.sim_func h h') t _ _ hy hy')).1
    subst hyy
    have hp := M.ordL_injective (hc.symm.trans hc')
    jobtain hp := Val.of_eq.1 hp
    exact Subtype.ext hp
  · intro e
    exact map (fun ⟨t, y, hy, hc⟩ => ⟨_, ret ⟨t, rfl, y, hy, hc⟩⟩)
      (M.exists_term_of_lt haδ hx hxδ hno' (c := Univ.Sim M₁ M.toUniv) hbase ((Θ.wo.val_lt _ _).2 e.2))

end Low

/-! ## The data -/

section Data

variable [Truth] [HasUC.{i + 1}] (uc0 : LowUC.{i})

/-- `Θ` has no last element. -/
theorem theta_hub (c : (theta uc0).carrier) : J (∃ d, (theta uc0).wo.lt c d) := by
  jobtain ⟨⟨b⟩, hb⟩ := (Omega.lt_ssup _ _).1 (Omega.seg_lt (theta uc0) c)
  refine ret ⟨Dat.pos uc0 (.nxt b), ?_⟩
  have h : Omega.lt (Omega.mk ((theta uc0).seg c)) (Omega.mk ((theta uc0).seg (Dat.pos uc0 (.nxt b)))) := by
    rw [← Dat.pos_spec]
    exact Omega.lt_of_le_of_lt hb (den_lt_nxt uc0 b)
  jcases (theta uc0).wo.tri c (Dat.pos uc0 (.nxt b)) with h1 | h1 | h1
  · exact h1
  · rw [h1] at h
    exact absurd' (Omega.irrefl _ h)
  · exact absurd' (Omega.irrefl _ (Omega.lt_trans h (Omega.seg_mono _ h1)))

/-- The well-order of a datum is isomorphic to the segment of `Θ` below its position. -/
theorem den_iso (b : Dat) : J (Nonempty (WellOrderType.Iso (Dat.den uc0 b) ((theta uc0).seg (Dat.pos uc0 b)))) := by
  jobtain ⟨c, ⟨f⟩⟩ := (Omega.lt_mk _ _).1 (den_lt_theta uc0 b)
  have e : c = Dat.pos uc0 b := Omega.seg_inj _ ((Omega.sound f).symm.trans (Dat.pos_spec uc0 b))
  exact ret ⟨e ▸ f⟩

/-- **`pow` for data.** -/
theorem powData : PowData uc0 := by
  intro b
  have key : ∀ f : WellOrderType.Iso (Dat.den uc0 b) ((theta uc0).seg (Dat.pos uc0 b)),
      @PowAt _ uc0.uc _ (theta uc0).wo (Dat.pos uc0 b) (Dat.pos uc0 (.nxt b)) := fun f =>
    @powAt_of_no_surj _ uc0.uc (Dat.den uc0 b) (theta uc0) _ _ f (theta_hub uc0) fun R hR hfun hsur => by
      have h := @lt_nxtW_of_surj _ _ uc0 (Dat.den uc0 b) _ R hR hfun hsur
      rw [← Dat.pos_spec] at h
      exact Omega.irrefl _ h
  exact @powAt_of_J _ uc0.uc _ _ _ _ (map (fun ⟨f⟩ => key f) (den_iso uc0 b))

end Data

end Constructible.Modal
