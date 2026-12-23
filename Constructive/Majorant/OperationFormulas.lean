/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.Separation

/-!
# The formulas of `Dom`, `app`, `fst`, `snd` over a transitive class

Over every `Ground`, and every transitive closed class `E` of it (a stage of a tower):

* `opFst i j` says that `v[i]` is the set of the members of the first component of `v[j]` (empty if `v[j]` is
  not a pair); `opSnd` in the same way;
* `opApp i j l` says that `v[i]` is the set of the members of the only value of `v[j]` at `v[l]` (empty if
  there is no value or more than one);
* `opDom i j` says that `v[i]` has a value at `v[j]`;
* the pair is `F.kp` (`sat_tkp` of `Constructive.Majorant.Separation`).

In `sat_opFst`, `sat_opSnd` and `sat_opApp` the value of the operation is a set `s` that is given by its members
(hypothesis `hs`). They are used over `U o` (`Constructive.Majorant.OperationSets`).
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe v u

variable [Truth] {S : Type v} {B : Type u} (M : Ground S B)

/-- `z` is a value of `f` at `y`. -/
def TVal (f y z : S) : Prop := J (∃ p, TKp M p y z ∧ M.mem p f)

instance (f y z : S) : Closed (TVal M f y z) := inferInstanceAs (Closed (J _))

/-- `z` is the only value of `f` at `y`. -/
def TFunAt (f y z : S) : Prop := TVal M f y z ∧ ∀ z', TVal M f y z' → z' = z

theorem TFunAt.cl (f y z : S) : Closed (TFunAt M f y z) :=
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  inferInstanceAs (Closed (TVal M f y z ∧ ∀ z', TVal M f y z' → z' = z))

attribute [instance] TFunAt.cl

namespace F

/-- `v[w]` is a member of the first component of the pair `v[x]`. -/
def kfst (x w : Nat) : Form := .ex (.ex (.and (F.kp (x + 2) 1 0) (.mem (w + 2) 1)))

/-- `v[w]` is a member of the second component of the pair `v[x]`. -/
def ksnd (x w : Nat) : Form := .ex (.ex (.and (F.kp (x + 2) 1 0) (.mem (w + 2) 0)))

/-- `v[w]` is a member of the only value of `v[f]` at `v[y]`. -/
def kfun (f y w : Nat) : Form :=
  .ex (.and (F.inR (f + 1) (y + 1) 0)
    (.and (.all (.imp (F.inR (f + 2) (y + 2) 0) (.eq 0 1))) (.mem (w + 1) 0)))

end F

/-- `v[i] = fst v[j]`. -/
def opFst (i j : Nat) : Form := .all (.iff (.mem 0 (i + 1)) (F.kfst (j + 1) 0))

/-- `v[i] = snd v[j]`. -/
def opSnd (i j : Nat) : Form := .all (.iff (.mem 0 (i + 1)) (F.ksnd (j + 1) 0))

/-- `v[i] = app v[j] v[l]`. -/
def opApp (i j l : Nat) : Form := .all (.iff (.mem 0 (i + 1)) (F.kfun (j + 1) (l + 1) 0))

/-- `v[j]` is in the domain of `v[i]`. -/
def opDom (i j : Nat) : Form := .ex (F.inR (i + 1) (j + 1) 0)

section Sat

variable {E : S → Prop} [∀ x, Closed (E x)] (hE : ∀ x z, E x → M.mem z x → E z) {v : List S}

include hE

/-- The components of a pair of the class are in the class. -/
theorem tkp_st {p a b : S} (h : TKp M p a b) (hp : E p) : E a ∧ E b := by
  jobtain ⟨u, hu, h⟩ := h
  jobtain ⟨w, hw, hp'⟩ := h
  have eu := hE _ _ hp ((hp' u).2 (ret (Or.inl rfl)))
  have ew := hE _ _ hp ((hp' w).2 (ret (Or.inr rfl)))
  exact ⟨hE _ _ eu ((hu a).2 rfl), hE _ _ ew ((hw b).2 (ret (Or.inr rfl)))⟩

theorem tval_st {f y z : S} (h : TVal M f y z) (hf : E f) : E y ∧ E z := by
  jobtain ⟨p, hk, hm⟩ := h
  exact tkp_st M hE hk (hE _ _ hf hm)

theorem sat_tval {f y z : Nat} {xf xy xz : S} (hf : v[f]? = some xf) (hy : v[y]? = some xy)
    (hz : v[z]? = some xz) (ef : E xf) (ey : E xy) (ez : E xz) :
    SatR E M.mem Eq (F.inR f y z) v ↔ TVal M xf xy xz := by
  show J (∃ p, E p ∧ (SatR E M.mem Eq (F.kp 0 (y + 1) (z + 1)) (p :: v) ∧
    SatR E M.mem Eq (.mem 0 (f + 1)) (p :: v))) ↔ _
  constructor
  · intro h
    jobtain ⟨p, ep, hk, hm⟩ := h
    exact ret ⟨p, (sat_tkp M hE (look_z p v) (look_s p hy) (look_s p hz) ep ey ez).1 hk,
      (SatR_mem_at (look_z p v) (look_s p hf)).1 hm⟩
  · intro h
    jobtain ⟨p, hk, hm⟩ := h
    have ep := hE _ _ ef hm
    exact ret ⟨p, ep, (sat_tkp M hE (look_z p v) (look_s p hy) (look_s p hz) ep ey ez).2 hk,
      (SatR_mem_at (look_z p v) (look_s p hf)).2 hm⟩

theorem sat_kfst {x w : Nat} {xx xw : S} (hx : v[x]? = some xx) (hw : v[w]? = some xw) (ex : E xx) :
    SatR E M.mem Eq (F.kfst x w) v ↔ J (∃ a b, TKp M xx a b ∧ M.mem xw a) := by
  show J (∃ a, E a ∧ J (∃ b, E b ∧ (SatR E M.mem Eq (F.kp (x + 2) 1 0) (b :: a :: v) ∧
    SatR E M.mem Eq (.mem (w + 2) 1) (b :: a :: v)))) ↔ _
  constructor
  · intro h
    jobtain ⟨a, ea, h⟩ := h
    jobtain ⟨b, eb, hk, hm⟩ := h
    exact ret ⟨a, b, (sat_tkp M hE (look_s b (look_s a hx)) (look_s b (look_z a v)) (look_z b _) ex ea eb).1 hk,
      (SatR_mem_at (look_s b (look_s a hw)) (look_s b (look_z a v))).1 hm⟩
  · intro h
    jobtain ⟨a, b, hk, hm⟩ := h
    obtain ⟨ea, eb⟩ := tkp_st M hE hk ex
    exact ret ⟨a, ea, ret ⟨b, eb,
      (sat_tkp M hE (look_s b (look_s a hx)) (look_s b (look_z a v)) (look_z b _) ex ea eb).2 hk,
      (SatR_mem_at (look_s b (look_s a hw)) (look_s b (look_z a v))).2 hm⟩⟩

theorem sat_ksnd {x w : Nat} {xx xw : S} (hx : v[x]? = some xx) (hw : v[w]? = some xw) (ex : E xx) :
    SatR E M.mem Eq (F.ksnd x w) v ↔ J (∃ a b, TKp M xx a b ∧ M.mem xw b) := by
  show J (∃ a, E a ∧ J (∃ b, E b ∧ (SatR E M.mem Eq (F.kp (x + 2) 1 0) (b :: a :: v) ∧
    SatR E M.mem Eq (.mem (w + 2) 0) (b :: a :: v)))) ↔ _
  constructor
  · intro h
    jobtain ⟨a, ea, h⟩ := h
    jobtain ⟨b, eb, hk, hm⟩ := h
    exact ret ⟨a, b, (sat_tkp M hE (look_s b (look_s a hx)) (look_s b (look_z a v)) (look_z b _) ex ea eb).1 hk,
      (SatR_mem_at (look_s b (look_s a hw)) (look_z b _)).1 hm⟩
  · intro h
    jobtain ⟨a, b, hk, hm⟩ := h
    obtain ⟨ea, eb⟩ := tkp_st M hE hk ex
    exact ret ⟨a, ea, ret ⟨b, eb,
      (sat_tkp M hE (look_s b (look_s a hx)) (look_s b (look_z a v)) (look_z b _) ex ea eb).2 hk,
      (SatR_mem_at (look_s b (look_s a hw)) (look_z b _)).2 hm⟩⟩

theorem sat_kfun {f y w : Nat} {xf xy xw : S} (hf : v[f]? = some xf) (hy : v[y]? = some xy)
    (hw : v[w]? = some xw) (ef : E xf) (ey : E xy) :
    SatR E M.mem Eq (F.kfun f y w) v ↔ J (∃ z, TFunAt M xf xy z ∧ M.mem xw z) := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  show J (∃ t, E t ∧ (SatR E M.mem Eq (F.inR (f + 1) (y + 1) 0) (t :: v) ∧
    (SatR E M.mem Eq (.all (.imp (F.inR (f + 2) (y + 2) 0) (.eq 0 1))) (t :: v) ∧
      SatR E M.mem Eq (.mem (w + 1) 0) (t :: v)))) ↔ _
  constructor
  · intro h
    jobtain ⟨t, et, h1, h2, h3⟩ := h
    refine ret ⟨t, ⟨(sat_tval M hE (look_s t hf) (look_s t hy) (look_z t v) ef ey et).1 h1, fun t' ht' => ?_⟩,
      (SatR_mem_at (look_s t hw) (look_z t v)).1 h3⟩
    have et' := (tval_st M hE ht' ef).2
    have h4 := (SatR_imp _ _ _).1 ((SatR_all _ _).1 h2 t' et')
      ((sat_tval M hE (look_s t' (look_s t hf)) (look_s t' (look_s t hy)) (look_z t' _) ef ey et').2 ht')
    exact (SatR_eq_at (look_z t' _) (look_s t' (look_z t v))).1 h4
  · intro h
    jobtain ⟨t, ⟨h1, h2⟩, h3⟩ := h
    have et := (tval_st M hE h1 ef).2
    exact ret ⟨t, et, (sat_tval M hE (look_s t hf) (look_s t hy) (look_z t v) ef ey et).2 h1,
      (SatR_all _ _).2 fun t' et' => (SatR_imp _ _ _).2 fun hv =>
        (SatR_eq_at (look_z t' _) (look_s t' (look_z t v))).2
          (h2 t' ((sat_tval M hE (look_s t' (look_s t hf)) (look_s t' (look_s t hy)) (look_z t' _)
            ef ey et').1 hv)),
      (SatR_mem_at (look_s t hw) (look_z t v)).2 h3⟩

/-- **A set given by its members**: if `φ` says `P` and the `w` with `P w` are in the class, then
`∀ w, w ∈ v[i] ↔ φ` says that `v[i]` is the set of these `w`. -/
theorem sat_setF {i : Nat} {z s : S} {φ : Form} {P : S → Prop} (hi : v[i]? = some z) (ez : E z)
    (hφ : ∀ w, SatR E M.mem Eq φ (w :: v) ↔ P w) (hP : ∀ w, P w → E w) (hs : ∀ w, M.mem w s ↔ P w) :
    SatR E M.mem Eq (.all (.iff (.mem 0 (i + 1)) φ)) v ↔ z = s := by
  have h0 : SatR E M.mem Eq (.all (.iff (.mem 0 (i + 1)) φ)) v ↔ ∀ w, E w → (M.mem w z ↔ P w) := by
    refine (SatR_all _ _).trans (forall_congr' fun w => imp_congr Iff.rfl ?_)
    rw [SatR_iff, SatR_mem_at (look_z w v) (look_s w hi), hφ w]
  refine h0.trans ⟨fun H => M.ext _ _ fun w =>
    ⟨fun hz => (hs w).2 ((H w (hE _ _ ez hz)).1 hz),
      fun hz => (H w (hP w ((hs w).1 hz))).2 ((hs w).1 hz)⟩, fun e w _ => by rw [e]; exact hs w⟩

/-- **The formula of `fst`.** -/
theorem sat_opFst {i j : Nat} {z x s : S} (hi : v[i]? = some z) (hj : v[j]? = some x) (ez : E z) (ex : E x)
    (hs : ∀ w, M.mem w s ↔ J (∃ a b, TKp M x a b ∧ M.mem w a)) :
    SatR E M.mem Eq (opFst i j) v ↔ z = s :=
  sat_setF M hE hi ez (fun w => sat_kfst M hE (look_s w hj) (look_z w v) ex)
    (fun w hw => by
      jobtain ⟨a, b, hk, hm⟩ := hw
      exact hE _ _ (tkp_st M hE hk ex).1 hm) hs

/-- **The formula of `snd`.** -/
theorem sat_opSnd {i j : Nat} {z x s : S} (hi : v[i]? = some z) (hj : v[j]? = some x) (ez : E z) (ex : E x)
    (hs : ∀ w, M.mem w s ↔ J (∃ a b, TKp M x a b ∧ M.mem w b)) :
    SatR E M.mem Eq (opSnd i j) v ↔ z = s :=
  sat_setF M hE hi ez (fun w => sat_ksnd M hE (look_s w hj) (look_z w v) ex)
    (fun w hw => by
      jobtain ⟨a, b, hk, hm⟩ := hw
      exact hE _ _ (tkp_st M hE hk ex).2 hm) hs

/-- **The formula of `app`.** -/
theorem sat_opApp {i j l : Nat} {z f y s : S} (hi : v[i]? = some z) (hj : v[j]? = some f)
    (hl : v[l]? = some y) (ez : E z) (ef : E f) (ey : E y)
    (hs : ∀ w, M.mem w s ↔ J (∃ t, TFunAt M f y t ∧ M.mem w t)) :
    SatR E M.mem Eq (opApp i j l) v ↔ z = s :=
  sat_setF M hE hi ez (fun w => sat_kfun M hE (look_s w hj) (look_s w hl) (look_z w v) ef ey)
    (fun w hw => by
      jobtain ⟨t, ht, hm⟩ := hw
      exact hE _ _ (tval_st M hE ht.1 ef).2 hm) hs

/-- **The formula of the domain.** -/
theorem sat_opDom {i j : Nat} {f y : S} (hi : v[i]? = some f) (hj : v[j]? = some y) (ef : E f) (ey : E y) :
    SatR E M.mem Eq (opDom i j) v ↔ J (∃ z, TVal M f y z) := by
  show J (∃ z, E z ∧ SatR E M.mem Eq (F.inR (i + 1) (j + 1) 0) (z :: v)) ↔ _
  constructor
  · intro h
    jobtain ⟨z, ez, h⟩ := h
    exact ret ⟨z, (sat_tval M hE (look_s z hi) (look_s z hj) (look_z z v) ef ey ez).1 h⟩
  · intro h
    jobtain ⟨z, hv⟩ := h
    have ez := (tval_st M hE hv ef).2
    exact ret ⟨z, ez, (sat_tval M hE (look_s z hi) (look_s z hj) (look_z z v) ef ey ez).2 hv⟩

end Sat

end Constructive
