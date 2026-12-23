/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.UniverseTower
import Constructive.Majorant.OperationFormulas

/-!
# The operations of `Base` over `U o` by formulas

`StageData` and `TowerData` leave `pr`, `fst`, `snd`, `app`, `emp`, `one` as data, with their formulas and the
closure of the stage `lev 0` as hypotheses. Here they are defined, over every `U o` whose order has no greatest
stage (`unb`):

* `prU a b` is the Kuratowski pair `{{a}, {a, b}}` (`KpU`); it exists for all `a`, `b` because every set lies
  in a stage and separation at that stage makes the unordered pair (`up_ex`);
* `fstU x` is the set of the members of the first component of `x` if `x` is a pair, and is empty otherwise;
  `sndU` in the same way;
* `appU f y` is the set of the members of `z` if `z` is the only value of `f` at `y` (`FunAt`), and is empty
  otherwise;
* `empU` is the empty set and `oneU` its singleton.

No case distinction occurs in a definition: `fstU x`, `sndU x` and `appU f y` are the sets of the `w` with a
closed property, and excluded middle of the modality shows that these sets exist.

The laws: `kpairU_inj`, `prU_inj`, `fstU_pr`, `sndU_pr`, `appU_fun`, `emp_ne_one`.

All quantifiers of the formulas `F.kp`, `opFst`, `opSnd`, `opApp`, `opDom` range over a transitive stage; the
lemmas `sat_prU`, `sat_fstU`, `sat_sndU`, `sat_appU`, `sat_domU` hold at every stage.

`TowerCore` is what is left of `StageData` and `TowerData`: stages, `pow`, suprema, and `unb`. `TowerCore.data`
and `TowerCore.tower` are the instances.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} (o : WO W)

/-- Equality of sets of `U o` is closed. -/
theorem uEqCl (x y : U o) : Closed (x = y) :=
  have : Closed (∀ z, U.mem o z x ↔ U.mem o z y) := inferInstance
  Closed.of_iff (Q := ∀ z, U.mem o z x ↔ U.mem o z y) ⟨fun h z => by rw [h], U.ext o x y⟩

attribute [local instance] uEqCl

/-! ## Pairs -/

def SingU (u a : U o) : Prop := ∀ z, U.mem o z u ↔ z = a

def UpU (u a b : U o) : Prop := ∀ z, U.mem o z u ↔ J (z = a ∨ z = b)

/-- `p` is the ordered pair of `a` and `b`. This is `TKp` of `Constructive.Majorant.Separation` over `U o`. -/
def KpU (p a b : U o) : Prop := J (∃ u, SingU o u a ∧ J (∃ w, UpU o w a b ∧ UpU o p u w))

instance (p a b : U o) : Closed (KpU o p a b) := inferInstanceAs (Closed (J _))

/-- `z` is a value of `f` at `y`. -/
def ValU (f y z : U o) : Prop := J (∃ p, KpU o p y z ∧ U.mem o p f)

instance (f y z : U o) : Closed (ValU o f y z) := inferInstanceAs (Closed (J _))

/-- `z` is the only value of `f` at `y`. -/
def FunAt (f y z : U o) : Prop := ValU o f y z ∧ ∀ z', ValU o f y z' → z' = z

instance (f y z : U o) : Closed (FunAt o f y z) :=
  inferInstanceAs (Closed (ValU o f y z ∧ ∀ z', ValU o f y z' → z' = z))

theorem kp_uniq {p p' a b : U o} (h : KpU o p a b) (h' : KpU o p' a b) : p = p' := by
  jobtain ⟨u, hu, h⟩ := h
  jobtain ⟨w, hw, hp⟩ := h
  jobtain ⟨u', hu', h'⟩ := h'
  jobtain ⟨w', hw', hp'⟩ := h'
  have e1 : u = u' := U.ext o _ _ fun z => (hu z).trans (hu' z).symm
  have e2 : w = w' := U.ext o _ _ fun z => (hw z).trans (hw' z).symm
  rw [← e1, ← e2] at hp'
  exact U.ext o _ _ fun z => (hp z).trans (hp' z).symm

/-- **The ordered pair is injective.** -/
theorem kpairU_inj {p a b a' b' : U o} (h : KpU o p a b) (h' : KpU o p a' b') : a = a' ∧ b = b' := by
  jobtain ⟨u, hu, h⟩ := h
  jobtain ⟨w, hw, hp⟩ := h
  jobtain ⟨u', hu', h'⟩ := h'
  jobtain ⟨w', hw', hp'⟩ := h'
  have ea : a' = a := by
    jcases (hp' u).1 ((hp u).2 (ret (Or.inl rfl))) with e | e
    · exact (hu a').1 (e ▸ (hu' a').2 rfl)
    · exact (hu a').1 (e ▸ (hw' a').2 (ret (Or.inl rfl)))
  rw [ea] at hu' hw'
  have eu : u = u' := U.ext o _ _ fun z => (hu z).trans (hu' z).symm
  rw [← eu] at hp'
  refine ⟨ea.symm, ?_⟩
  jcases (hp' w).1 ((hp w).2 (ret (Or.inr rfl))) with e | e
  · rw [e] at hw
    have e1 : b = a := (hu b).1 ((hw b).2 (ret (Or.inr rfl)))
    have ew' : w' = u := by
      jcases (hp w').1 ((hp' w').2 (ret (Or.inr rfl))) with e' | e'
      · exact e'
      · exact e'.trans e
    rw [ew'] at hw'
    have e2 : b' = a := (hu b').1 ((hw' b').2 (ret (Or.inr rfl)))
    exact e1.trans e2.symm
  · rw [← e] at hw'
    jcases (hw' b).1 ((hw b).2 (ret (Or.inr rfl))) with e1 | e1
    · jcases (hw b').1 ((hw' b').2 (ret (Or.inr rfl))) with e2 | e2
      · exact e1.trans e2.symm
      · exact e2.symm
    · exact e1

/-- The components of a pair of a stage are in the stage. -/
theorem kp_st {v : HasUC.Val W} {p a b : U o} (h : KpU o p a b) (hp : U.stageLt o v p) :
    U.stageLt o v a ∧ U.stageLt o v b := by
  jobtain ⟨u, hu, h⟩ := h
  jobtain ⟨w, hw, hp'⟩ := h
  have eu := U.trans_stage o hp ((hp' u).2 (ret (Or.inl rfl)))
  have ew := U.trans_stage o hp ((hp' w).2 (ret (Or.inr rfl)))
  exact ⟨U.trans_stage o eu ((hu a).2 rfl), U.trans_stage o ew ((hw b).2 (ret (Or.inr rfl)))⟩

theorem val_st {v : HasUC.Val W} {f y z : U o} (h : ValU o f y z) (hf : U.stageLt o v f) :
    U.stageLt o v y ∧ U.stageLt o v z := by
  jobtain ⟨p, hk, hm⟩ := h
  exact kp_st o hk (U.trans_stage o hf hm)

/-! ## The set of the `z` with a closed property, and the empty set -/

/-- The set of the `z` with `P z`, if there is one. -/
def setU (P : U o → Prop) [∀ z, Closed (P z)] (h : J (∃ s, ∀ z, U.mem o z s ↔ P z)) : U o :=
  U.the o (fun s => ∀ z, U.mem o z s ↔ P z) h fun s t hs ht => U.ext o s t fun z => (hs z).trans (ht z).symm

theorem setU_iff (P : U o → Prop) [∀ z, Closed (P z)] (h : J (∃ s, ∀ z, U.mem o z s ↔ P z)) (z : U o) :
    U.mem o z (setU o P h) ↔ P z :=
  U.the_spec o (fun s => ∀ z, U.mem o z s ↔ P z) h _ z

theorem emp_ex (w : HasUC.Val W) : ∃ e : U o, ∀ z, U.mem o z e → J False := by
  obtain ⟨x, hx⟩ := U.sep o w (.neg (.eq 0 0)) [] all_nil
  exact ⟨x, fun z hz => ((hx z).1 hz).2 ((SatR_eq_at (a := z) (b := z) rfl rfl).2 rfl)⟩

/-- **The empty set.** The stage `w0` is only used to make it. -/
def empU (w0 : HasUC.Val W) : U o :=
  U.the o (fun e => ∀ z, U.mem o z e → J False) (ret (emp_ex o w0))
    fun x y hx hy => U.ext o x y fun z => ⟨fun h => absurd' (hx z h), fun h => absurd' (hy z h)⟩

theorem empU_spec (w0 : HasUC.Val W) : ∀ z, U.mem o z (empU o w0) → J False :=
  U.the_spec o (fun e => ∀ z, U.mem o z e → J False) (ret (emp_ex o w0)) _

theorem eq_empU (w0 : HasUC.Val W) {x : U o} (h : ∀ z, U.mem o z x → J False) : x = empU o w0 :=
  U.ext o _ _ fun z => ⟨fun hz => absurd' (h z hz), fun hz => absurd' (empU_spec o w0 z hz)⟩

/-- **The singleton of the empty set exists**, under the modality. -/
theorem one_ex (w0 : HasUC.Val W) (unb : ∀ w : HasUC.Val W, J (∃ w', o.val.lt w w')) :
    J (∃ s : U o, ∀ z, U.mem o z s ↔ z = empU o w0) := by
  jobtain ⟨n, hn⟩ := U.mk_surj o (empU o w0)
  jobtain ⟨w, hw⟩ := unb (Val.of n.1.stage)
  have he : U.stageLt o w (empU o w0) := ret ⟨n, hn, hw⟩
  obtain ⟨x, hx⟩ := U.sep o w (.eq 0 1) [empU o w0] (all_cons he all_nil)
  refine ret ⟨x, fun z => (hx z).trans ?_⟩
  rw [SatR_eq_at (a := z) (b := empU o w0) rfl rfl]
  exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact he, h⟩⟩

def oneU (w0 : HasUC.Val W) (unb : ∀ w : HasUC.Val W, J (∃ w', o.val.lt w w')) : U o :=
  setU o (fun z => z = empU o w0) (one_ex o w0 unb)

theorem oneU_iff (w0 : HasUC.Val W) (unb : ∀ w : HasUC.Val W, J (∃ w', o.val.lt w w')) (z : U o) :
    U.mem o z (oneU o w0 unb) ↔ z = empU o w0 :=
  setU_iff o (fun z => z = empU o w0) (one_ex o w0 unb) z

/-- The two tags are different. -/
theorem emp_ne_one (w0 : HasUC.Val W) (unb : ∀ w : HasUC.Val W, J (∃ w', o.val.lt w w'))
    (h : empU o w0 = oneU o w0 unb) : J False := by
  have h1 : U.mem o (empU o w0) (oneU o w0 unb) := (oneU_iff o w0 unb _).2 rfl
  rw [← h] at h1
  exact empU_spec o w0 _ h1

/-! ## The operations -/

section Ops

variable (unb : ∀ w : HasUC.Val W, J (∃ w', o.val.lt w w'))

include unb

/-- **Every set lies in a stage.** -/
theorem in_stage (x : U o) : J (∃ w, U.stageLt o w x) := by
  jobtain ⟨n, hn⟩ := U.mk_surj o x
  jobtain ⟨w, hw⟩ := unb (Val.of n.1.stage)
  exact ret ⟨w, ret ⟨n, hn, hw⟩⟩

theorem in_stage2 (x y : U o) : J (∃ w, U.stageLt o w x ∧ U.stageLt o w y) := by
  jobtain ⟨w1, h1⟩ := in_stage o unb x
  jobtain ⟨w2, h2⟩ := in_stage o unb y
  jobtain ⟨c, hc1, hc2, _⟩ := o.val.exists_max w1 w2
  exact ret ⟨c, U.stageLt_mono o hc1 h1, U.stageLt_mono o hc2 h2⟩

/-- **Unordered pairs exist.** -/
theorem up_ex (a b : U o) : ∃ u, UpU o u a b := by
  refine U.desc o (fun z => J (z = a ∨ z = b)) ?_
  jobtain ⟨w, ha, hb⟩ := in_stage2 o unb a b
  obtain ⟨x, hx⟩ := U.sep o w (.or (.eq 0 1) (.eq 0 2)) [a, b] (all_cons ha (all_cons hb all_nil))
  refine ret ⟨x, fun z => (hx z).trans ?_⟩
  rw [SatR_or, SatR_eq_at (a := z) (b := a) rfl rfl, SatR_eq_at (a := z) (b := b) rfl rfl]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  jcases h with h | h
  · rw [h]; exact ha
  · rw [h]; exact hb

theorem sing_ex (a : U o) : ∃ u, SingU o u a := by
  obtain ⟨u, hu⟩ := up_ex o unb a a
  refine ⟨u, fun z => ⟨fun h => ?_, fun e => (hu z).2 (ret (Or.inl e))⟩⟩
  jcases (hu z).1 h with e | e
  · exact e
  · exact e

/-- **Ordered pairs exist.** -/
theorem kp_ex (a b : U o) : ∃ p, KpU o p a b := by
  obtain ⟨u, hu⟩ := sing_ex o unb a
  obtain ⟨w, hw⟩ := up_ex o unb a b
  obtain ⟨p, hp⟩ := up_ex o unb u w
  exact ⟨p, ret ⟨u, hu, ret ⟨w, hw, hp⟩⟩⟩

omit unb in
/-- **The ordered pair.** -/
def prU (a b : U o) : U o :=
  U.the o (fun p => KpU o p a b) (ret (kp_ex o unb a b)) fun _ _ h h' => kp_uniq o h h'

theorem prU_spec (a b : U o) : KpU o (prU o unb a b) a b :=
  U.the_spec o (fun p => KpU o p a b) (ret (kp_ex o unb a b)) _

theorem eq_prU {p a b : U o} (h : KpU o p a b) : p = prU o unb a b := kp_uniq o h (prU_spec o unb a b)

theorem prU_inj {a b a' b' : U o} (h : prU o unb a b = prU o unb a' b') : a = a' ∧ b = b' :=
  kpairU_inj o (prU_spec o unb a b) (h ▸ prU_spec o unb a' b')

theorem val_iff (f y z : U o) : ValU o f y z ↔ U.mem o (prU o unb y z) f :=
  ⟨fun h => by
    jobtain ⟨p, hk, hm⟩ := h
    rw [← eq_prU o unb hk]
    exact hm, fun h => ret ⟨_, prU_spec o unb y z, h⟩⟩

theorem fst_ex (x : U o) : J (∃ s : U o, ∀ z, U.mem o z s ↔ J (∃ a b, KpU o x a b ∧ U.mem o z a)) := by
  jobtain ⟨w0, _⟩ := in_stage o unb x
  jcases Truth.em (∃ a b, KpU o x a b) with h | hn
  · obtain ⟨a, b, h⟩ := h
    refine ret ⟨a, fun z => ⟨fun hz => ret ⟨a, b, h, hz⟩, fun hz => ?_⟩⟩
    jobtain ⟨a', b', h', hz'⟩ := hz
    rw [(kpairU_inj o h h').1]
    exact hz'
  · obtain ⟨e, he⟩ := emp_ex o w0
    refine ret ⟨e, fun z => ⟨fun hz => absurd' (he z hz), fun hz => ?_⟩⟩
    jobtain ⟨a, b, h, _⟩ := hz
    exact absurd' (hn ⟨a, b, h⟩)

theorem snd_ex (x : U o) : J (∃ s : U o, ∀ z, U.mem o z s ↔ J (∃ a b, KpU o x a b ∧ U.mem o z b)) := by
  jobtain ⟨w0, _⟩ := in_stage o unb x
  jcases Truth.em (∃ a b, KpU o x a b) with h | hn
  · obtain ⟨a, b, h⟩ := h
    refine ret ⟨b, fun z => ⟨fun hz => ret ⟨a, b, h, hz⟩, fun hz => ?_⟩⟩
    jobtain ⟨a', b', h', hz'⟩ := hz
    rw [(kpairU_inj o h h').2]
    exact hz'
  · obtain ⟨e, he⟩ := emp_ex o w0
    refine ret ⟨e, fun z => ⟨fun hz => absurd' (he z hz), fun hz => ?_⟩⟩
    jobtain ⟨a, b, h, _⟩ := hz
    exact absurd' (hn ⟨a, b, h⟩)

theorem app_ex (f y : U o) : J (∃ s : U o, ∀ w, U.mem o w s ↔ J (∃ z, FunAt o f y z ∧ U.mem o w z)) := by
  jobtain ⟨w0, _⟩ := in_stage o unb f
  jcases Truth.em (∃ z, FunAt o f y z) with h | hn
  · obtain ⟨z, h⟩ := h
    refine ret ⟨z, fun w => ⟨fun hw => ret ⟨z, h, hw⟩, fun hw => ?_⟩⟩
    jobtain ⟨z', h', hw'⟩ := hw
    rw [← h.2 z' h'.1]
    exact hw'
  · obtain ⟨e, he⟩ := emp_ex o w0
    refine ret ⟨e, fun w => ⟨fun hw => absurd' (he w hw), fun hw => ?_⟩⟩
    jobtain ⟨z, h, _⟩ := hw
    exact absurd' (hn ⟨z, h⟩)

omit unb in
/-- **The first component.** -/
def fstU (x : U o) : U o := setU o (fun z => J (∃ a b, KpU o x a b ∧ U.mem o z a)) (fst_ex o unb x)

omit unb in
/-- **The second component.** -/
def sndU (x : U o) : U o := setU o (fun z => J (∃ a b, KpU o x a b ∧ U.mem o z b)) (snd_ex o unb x)

omit unb in
/-- **Application of a set to a set.** -/
def appU (f y : U o) : U o := setU o (fun w => J (∃ z, FunAt o f y z ∧ U.mem o w z)) (app_ex o unb f y)

theorem fstU_iff (x z : U o) : U.mem o z (fstU o unb x) ↔ J (∃ a b, KpU o x a b ∧ U.mem o z a) :=
  setU_iff o (fun z => J (∃ a b, KpU o x a b ∧ U.mem o z a)) (fst_ex o unb x) z

theorem sndU_iff (x z : U o) : U.mem o z (sndU o unb x) ↔ J (∃ a b, KpU o x a b ∧ U.mem o z b) :=
  setU_iff o (fun z => J (∃ a b, KpU o x a b ∧ U.mem o z b)) (snd_ex o unb x) z

theorem appU_iff (f y w : U o) : U.mem o w (appU o unb f y) ↔ J (∃ z, FunAt o f y z ∧ U.mem o w z) :=
  setU_iff o (fun w => J (∃ z, FunAt o f y z ∧ U.mem o w z)) (app_ex o unb f y) w

/-! ## The laws -/

theorem fstU_kp {x a b : U o} (h : KpU o x a b) : fstU o unb x = a :=
  U.ext o _ _ fun z => (fstU_iff o unb x z).trans
    ⟨fun hz => by
      jobtain ⟨a', b', h', hz'⟩ := hz
      rw [(kpairU_inj o h h').1]
      exact hz', fun hz => ret ⟨a, b, h, hz⟩⟩

theorem sndU_kp {x a b : U o} (h : KpU o x a b) : sndU o unb x = b :=
  U.ext o _ _ fun z => (sndU_iff o unb x z).trans
    ⟨fun hz => by
      jobtain ⟨a', b', h', hz'⟩ := hz
      rw [(kpairU_inj o h h').2]
      exact hz', fun hz => ret ⟨a, b, h, hz⟩⟩

/-- **`fst (pr a b) = a`.** -/
theorem fstU_pr (a b : U o) : fstU o unb (prU o unb a b) = a := fstU_kp o unb (prU_spec o unb a b)

/-- **`snd (pr a b) = b`.** -/
theorem sndU_pr (a b : U o) : sndU o unb (prU o unb a b) = b := sndU_kp o unb (prU_spec o unb a b)

/-- **`app f y = z` if `z` is the only value of `f` at `y`.** -/
theorem appU_fun {f y z : U o} (h : FunAt o f y z) : appU o unb f y = z :=
  U.ext o _ _ fun w => (appU_iff o unb f y w).trans
    ⟨fun hw => by
      jobtain ⟨z', h', hw'⟩ := hw
      rw [← h.2 z' h'.1]
      exact hw', fun hw => ret ⟨z, h, hw⟩⟩

theorem fstU_emp (w0 : HasUC.Val W) {x : U o} (hn : (∃ a b, KpU o x a b) → J False) :
    fstU o unb x = empU o w0 :=
  eq_empU o w0 fun z hz => by
    jobtain ⟨a, b, h, _⟩ := (fstU_iff o unb x z).1 hz
    exact hn ⟨a, b, h⟩

theorem sndU_emp (w0 : HasUC.Val W) {x : U o} (hn : (∃ a b, KpU o x a b) → J False) :
    sndU o unb x = empU o w0 :=
  eq_empU o w0 fun z hz => by
    jobtain ⟨a, b, h, _⟩ := (sndU_iff o unb x z).1 hz
    exact hn ⟨a, b, h⟩

theorem appU_emp (w0 : HasUC.Val W) {f y : U o} (hn : (∃ z, FunAt o f y z) → J False) :
    appU o unb f y = empU o w0 :=
  eq_empU o w0 fun w hw => by
    jobtain ⟨z, h, _⟩ := (appU_iff o unb f y w).1 hw
    exact hn ⟨z, h⟩

/-! ## A stage that contains the empty set is closed under the components and under application -/

theorem fstU_st (w0 : HasUC.Val W) {v : HasUC.Val W} {x : U o} (hx : U.stageLt o v x)
    (he : U.stageLt o v (empU o w0)) : U.stageLt o v (fstU o unb x) := by
  jcases Truth.em (∃ a b, KpU o x a b) with h | hn
  · obtain ⟨a, b, h⟩ := h
    rw [fstU_kp o unb h]
    exact (kp_st o h hx).1
  · rw [fstU_emp o unb w0 hn]
    exact he

theorem sndU_st (w0 : HasUC.Val W) {v : HasUC.Val W} {x : U o} (hx : U.stageLt o v x)
    (he : U.stageLt o v (empU o w0)) : U.stageLt o v (sndU o unb x) := by
  jcases Truth.em (∃ a b, KpU o x a b) with h | hn
  · obtain ⟨a, b, h⟩ := h
    rw [sndU_kp o unb h]
    exact (kp_st o h hx).2
  · rw [sndU_emp o unb w0 hn]
    exact he

/-- `appU f y` lies in every stage that contains `f` and the empty set, for an arbitrary argument `y`. -/
theorem appU_st (w0 : HasUC.Val W) {v : HasUC.Val W} {f : U o} (y : U o) (hf : U.stageLt o v f)
    (he : U.stageLt o v (empU o w0)) : U.stageLt o v (appU o unb f y) := by
  jcases Truth.em (∃ z, FunAt o f y z) with h | hn
  · obtain ⟨z, h⟩ := h
    rw [appU_fun o unb h]
    exact (val_st o h.1 hf).2
  · rw [appU_emp o unb w0 hn]
    exact he

end Ops

/-! ## The formulas

The formulas `opFst`, `opSnd`, `opApp`, `opDom` and their statements over a transitive class are in
`Constructive.Majorant.OperationFormulas`. Here they are applied to the structure `groundOf d`, whose membership
is `U.mem o`; `KpU`, `ValU` and `FunAt` unfold to `TKp`, `TVal` and `TFunAt` of that structure. The structure `d`
is only used for this. -/

section Sat

variable {B : Type w} (d : StageData o B) (v0 : HasUC.Val W) {v : List (U o)}
  (unb : ∀ w : HasUC.Val W, J (∃ w', o.val.lt w w'))

include d

/-- **The formula of `fst`**, at every stage. -/
theorem sat_fstU {i j : Nat} {z x : U o} (hi : v[i]? = some z) (hj : v[j]? = some x)
    (ez : U.stageLt o v0 z) (ex : U.stageLt o v0 x) :
    SatR (U.stageLt o v0) (U.mem o) Eq (opFst i j) v ↔ z = fstU o unb x :=
  sat_opFst (groundOf d) (E := U.stageLt o v0) (fun _ _ hx hz => U.trans_stage o hx hz) hi hj ez ex
    (fstU_iff o unb x)

/-- **The formula of `snd`**, at every stage. -/
theorem sat_sndU {i j : Nat} {z x : U o} (hi : v[i]? = some z) (hj : v[j]? = some x)
    (ez : U.stageLt o v0 z) (ex : U.stageLt o v0 x) :
    SatR (U.stageLt o v0) (U.mem o) Eq (opSnd i j) v ↔ z = sndU o unb x :=
  sat_opSnd (groundOf d) (E := U.stageLt o v0) (fun _ _ hx hz => U.trans_stage o hx hz) hi hj ez ex
    (sndU_iff o unb x)

/-- **The formula of `app`**, at every stage. -/
theorem sat_appU {i j l : Nat} {z f y : U o} (hi : v[i]? = some z) (hj : v[j]? = some f)
    (hl : v[l]? = some y) (ez : U.stageLt o v0 z) (ef : U.stageLt o v0 f) (ey : U.stageLt o v0 y) :
    SatR (U.stageLt o v0) (U.mem o) Eq (opApp i j l) v ↔ z = appU o unb f y :=
  sat_opApp (groundOf d) (E := U.stageLt o v0) (fun _ _ hx hz => U.trans_stage o hx hz) hi hj hl ez ef ey
    (appU_iff o unb f y)

/-- **The formula of the domain**, at every stage. -/
theorem sat_domU {i j : Nat} {f y : U o} (hi : v[i]? = some f) (hj : v[j]? = some y)
    (ef : U.stageLt o v0 f) (ey : U.stageLt o v0 y) :
    SatR (U.stageLt o v0) (U.mem o) Eq (opDom i j) v ↔ J (∃ z, U.mem o (prU o unb y z) f) :=
  (sat_opDom (groundOf d) (E := U.stageLt o v0) (fun _ _ hx hz => U.trans_stage o hx hz) hi hj ef ey).trans
    (J_congr ⟨fun ⟨z, hz⟩ => ⟨z, (val_iff o unb f y z).1 hz⟩, fun ⟨z, hz⟩ => ⟨z, (val_iff o unb f y z).2 hz⟩⟩)

/-- **The formula of the pair**, at every stage. -/
theorem sat_prU {i j l : Nat} {x e y : U o} (hi : v[i]? = some x) (hj : v[j]? = some e)
    (hl : v[l]? = some y) (ex : U.stageLt o v0 x) (ee : U.stageLt o v0 e) (ey : U.stageLt o v0 y) :
    SatR (U.stageLt o v0) (U.mem o) Eq (F.kp i j l) v ↔ x = prU o unb e y :=
  (sat_tkp (groundOf d) (E := U.stageLt o v0) (fun _ _ hx hz => U.trans_stage o hx hz) hi hj hl ex ee ey).trans
    ⟨fun h => eq_prU o unb h, fun h => by rw [h]; exact prU_spec o unb e y⟩

end Sat

/-! ## The instances -/

/-- **What is left of `StageData` and `TowerData`**: the stages of the bounds with `pow` and the suprema, the
stages of the tower, and an order without a greatest stage. No operation of `Base` on sets is data. -/
structure TowerCore (B : Type w) where
  /-- The stage of a bound. -/
  pos : B → HasUC.Val W
  /-- A stage that is the union of the stages of the bounds. -/
  top : HasUC.Val W
  top_iff : ∀ x : U o, U.stageLt o top x ↔ J (∃ b, U.stageLt o (pos b) x)
  nxt : B → B
  /-- `pow` for data. -/
  pow : ∀ b (x : U o), (∀ z, U.mem o z x → U.stageLt o (pos b) z) → U.stageLt o (pos (nxt b)) x
  sup2 : B → B → B
  sup2_l : ∀ b c (x : U o), U.stageLt o (pos b) x → U.stageLt o (pos (sup2 b c)) x
  sup2_r : ∀ b c (x : U o), U.stageLt o (pos c) x → U.stageLt o (pos (sup2 b c)) x
  supN : (Nat → B) → B
  supN_le : ∀ (g : Nat → B) k (x : U o), U.stageLt o (pos (g k)) x → U.stageLt o (pos (supN g)) x
  b0 : B
  /-- The stages of the tower. -/
  lev : Nat → HasUC.Val W
  lev_lt : ∀ k, o.val.lt (lev k) (lev (k + 1))
  top_lt : o.val.lt top (lev 0)
  /-- **There is no greatest stage.** -/
  unb : ∀ w : HasUC.Val W, J (∃ w', o.val.lt w w')

variable {o} {B : Type w} (c : TowerCore o B)

/-- **`StageData` with the operations defined.** -/
def TowerCore.data : StageData o B where
  pos := c.pos
  top := c.top
  top_iff := c.top_iff
  nxt := c.nxt
  pow := c.pow
  sup2 := c.sup2
  sup2_l := c.sup2_l
  sup2_r := c.sup2_r
  supN := c.supN
  supN_le := c.supN_le
  b0 := c.b0
  pr := prU o c.unb
  fst := fstU o c.unb
  snd := sndU o c.unb
  app := appU o c.unb
  emp := empU o c.top
  one := oneU o c.top c.unb

theorem TowerCore.emp_pos : U.stageLt o (c.pos (c.nxt c.b0)) (empU o c.top) :=
  c.pow c.b0 _ fun z hz => absurd' (empU_spec o c.top z hz)

theorem TowerCore.one_pos : U.stageLt o (c.pos (c.nxt (c.nxt c.b0))) (oneU o c.top c.unb) :=
  c.pow _ _ fun z hz => by
    rw [(oneU_iff o c.top c.unb z).1 hz]
    exact c.emp_pos

theorem TowerCore.of_pos {b : B} {x : U o} (h : U.stageLt o (c.pos b) x) : U.stageLt o (c.lev 0) x :=
  U.stageLt_mono o (o.val.le_of_lt c.top_lt) ((c.top_iff x).2 (ret ⟨b, h⟩))

/-- **`TowerData` with the formulas and the closure of the stage `lev 0` proved.** -/
def TowerCore.tower : TowerData c.data where
  lev := c.lev
  lev_lt := c.lev_lt
  top_lt := c.top_lt
  dom_St := fun f y hf hd => by
    have hd : J (∃ z, U.mem o (prU o c.unb y z) f) := hd
    jobtain ⟨z, hz⟩ := hd
    exact (kp_st o (prU_spec o c.unb y z) (U.trans_stage o hf hz)).1
  app_St := fun _ y hf => appU_st o c.unb c.top y hf (c.of_pos c.emp_pos)
  fst_St := fun _ hx => fstU_st o c.unb c.top hx (c.of_pos c.emp_pos)
  snd_St := fun _ hx => sndU_st o c.unb c.top hx (c.of_pos c.emp_pos)
  pr_St := fun e y h => (kp_st o (prU_spec o c.unb e y) h).2
  emp_St := c.of_pos c.emp_pos
  one_St := c.of_pos c.one_pos
  domF := opDom
  appF := opApp
  fstF := opFst
  sndF := opSnd
  prF := F.kp
  dom_sat := fun k _ _ _ _ _ hi hj ef ey => sat_domU o c.data (c.lev k) c.unb hi hj ef ey
  app_sat := fun k _ _ _ _ _ _ _ hi hj hl ez ef ey => sat_appU o c.data (c.lev k) c.unb hi hj hl ez ef ey
  fst_sat := fun k _ _ _ _ _ hi hj ez ex => sat_fstU o c.data (c.lev k) c.unb hi hj ez ex
  snd_sat := fun k _ _ _ _ _ hi hj ez ex => sat_sndU o c.data (c.lev k) c.unb hi hj ez ex
  pr_sat := fun k _ _ _ _ _ _ _ hi hj hl ex ee ey => sat_prU o c.data (c.lev k) c.unb hi hj hl ex ee ey

end Constructive
