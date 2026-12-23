/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.BoundedStatement

/-!
# The cut of a set by `P` is a set, at every shape

`Constructive.Majorant.BoundedStatement` gives `P r x ↔ J (∃ n ∈ CODE r.m, J (∃ V ∈ U1, BdI r n V x))`. Here this
statement is turned into **separation**: for a set `a` of `St 0`, the class `{x ∈ a | P r x}` is a set.

The sets in question are not in `U1` (at an arrow they are functions of any stage), so the separation is not
the one of `Ground`. `Tower` is what is used of the stages above `U1`:

* transitive stages `St 0 ⊆ St 1 ⊆ …` with `U1 ⊆ St 0`; the set `u1` of the members of `U1` is in `St 0`;
* `sep`: separation at `St k` for formulas of `Form` with parameters in `St k`; the set is in `St (k + 1)`;
* `Dom`, `app`, `fst`, `snd`, `pr` over `Base` are given by formulas at every `St k`. `St 0` contains the domain
  of each of its members, is closed under `app`, `fst`, `snd`, and contains `y` if it contains `pr e y`.

The construction, by recursion on the shape `r`: **the graph** of `BdI r` on `St 0`,

  `G_r = { (c, x) | c = (n, V) with n, V ∈ U1, x ∈ St 0, BdI r n V x }`,

is a set of the tower (`graph`). At each constructor of the shapes the graph is obtained by one separation,
with a formula whose parameters are the graphs of the components and the tables. The level rises with the
shape, which is finite. No formula by recursion on the shape with a growing list of parameters is needed.

`cut_set`: **`∃ k c, St k c ∧ ∀ x, x ∈ c ↔ x ∈ a ∧ P r x`**, for `a` in `St 0`, at every shape `r`.

Pairs of sets of the tower are Kuratowski pairs without a bound on the members (`TKp`).
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructible.Modal

open Truth

universe v u

/-! ## Formulas: relativisation to a set, bounded quantifiers -/

section Toolkit

variable [Truth] {α : Type u} {m e : α → α → Prop}

/-- The quantifiers of `φ` relativised to the members of `v[u]`. -/
def Form.rel1 : Nat → Form → Form
  | _, .mem i j => .mem i j
  | _, .eq i j => .eq i j
  | u, .neg φ => .neg (Form.rel1 u φ)
  | u, .and φ ψ => .and (Form.rel1 u φ) (Form.rel1 u ψ)
  | u, .ex φ => .ex (.and (.mem 0 (u + 1)) (Form.rel1 (u + 1) φ))

theorem SatR_rel1 [∀ x y, Closed (m x y)] {E D : α → Prop} (hDE : ∀ z, D z → E z) {d : α}
    (hd : ∀ z, m z d ↔ D z) :
    ∀ (φ : Form) (u : Nat) (v : List α), v[u]? = some d → (SatR E m e (φ.rel1 u) v ↔ SatR D m e φ v)
  | .mem _ _, _, _, _ => Iff.rfl
  | .eq _ _, _, _, _ => Iff.rfl
  | .neg φ, u, v, h => imp_congr (SatR_rel1 hDE hd φ u v h) Iff.rfl
  | .and φ ψ, u, v, h => and_congr (SatR_rel1 hDE hd φ u v h) (SatR_rel1 hDE hd ψ u v h)
  | .ex φ, u, v, h => by
    show J (∃ x, E x ∧ (SatR E m e (.mem 0 (u + 1)) (x :: v) ∧ SatR E m e (φ.rel1 (u + 1)) (x :: v))) ↔
      J (∃ x, D x ∧ SatR D m e φ (x :: v))
    exact J_congr ⟨fun ⟨x, _, hx, hs⟩ => ⟨x, (hd x).1 ((SatR_mem_at (look_z x v) (look_s x h)).1 hx),
        (SatR_rel1 hDE hd φ (u + 1) (x :: v) (look_s x h)).1 hs⟩,
      fun ⟨x, hx, hs⟩ => ⟨x, hDE x hx, (SatR_mem_at (look_z x v) (look_s x h)).2 ((hd x).2 hx),
        (SatR_rel1 hDE hd φ (u + 1) (x :: v) (look_s x h)).2 hs⟩⟩

/-- `∃ x ∈ v[u], φ`. -/
def Form.exIn (u : Nat) (φ : Form) : Form := .ex (.and (.mem 0 (u + 1)) φ)

/-- `∀ x ∈ v[u], φ`. -/
def Form.allIn (u : Nat) (φ : Form) : Form := .all (.imp (.mem 0 (u + 1)) φ)

theorem SatR_exIn [∀ x y, Closed (m x y)] {E D : α → Prop} (hDE : ∀ z, D z → E z) {d : α}
    (hd : ∀ z, m z d ↔ D z) {u : Nat} {v : List α} (h : v[u]? = some d) (φ : Form) :
    SatR E m e (.exIn u φ) v ↔ J (∃ x, D x ∧ SatR E m e φ (x :: v)) := by
  show J (∃ x, E x ∧ (SatR E m e (.mem 0 (u + 1)) (x :: v) ∧ SatR E m e φ (x :: v))) ↔ _
  exact J_congr ⟨fun ⟨x, _, hx, hs⟩ => ⟨x, (hd x).1 ((SatR_mem_at (look_z x v) (look_s x h)).1 hx), hs⟩,
    fun ⟨x, hx, hs⟩ => ⟨x, hDE x hx, (SatR_mem_at (look_z x v) (look_s x h)).2 ((hd x).2 hx), hs⟩⟩

theorem SatR_allIn [∀ x y, Closed (m x y)] {E D : α → Prop} (hDE : ∀ z, D z → E z) {d : α}
    (hd : ∀ z, m z d ↔ D z) {u : Nat} {v : List α} (h : v[u]? = some d) (φ : Form) :
    SatR E m e (.allIn u φ) v ↔ ∀ x, D x → SatR E m e φ (x :: v) :=
  (SatR_all _ _).trans
    ⟨fun H x hx => (SatR_imp _ _ _).1 (H x (hDE x hx))
        ((SatR_mem_at (look_z x v) (look_s x h)).2 ((hd x).2 hx)),
      fun H x _ => (SatR_imp _ _ _).2 fun hm =>
        H x ((hd x).1 ((SatR_mem_at (look_z x v) (look_s x h)).1 hm))⟩

end Toolkit

end Constructible.Modal

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe v u

variable [Truth] {S : Type v} {B : Type u}

/-! ## The stages above `U1` -/

/-- **What the cut uses of the stages above `U1`.** -/
structure Tower (M : Ground S B) where
  St : Nat → S → Prop
  st_cl : ∀ k x, Closed (St k x)
  trans : ∀ k x z, St k x → M.mem z x → St k z
  mono : ∀ k x, St k x → St (k + 1) x
  base : ∀ x, U1 M.toBase x → St 0 x
  /-- The set of the members of `U1`. -/
  u1 : S
  u1_iff : ∀ z, M.mem z u1 ↔ U1 M.toBase z
  u1_St : St 0 u1
  /-- **Separation at a stage**; the set is in the next stage. -/
  sep : ∀ k (φ : Form) (ps : List S), (∀ p ∈ ps, St k p) →
    ∃ x, St (k + 1) x ∧ ∀ z, M.mem z x ↔ St k z ∧ SatR (St k) M.mem Eq φ (z :: ps)
  /-- `St 0` contains the members of the domain of each of its members. -/
  dom_St : ∀ f y, St 0 f → Dom M.toBase f y → St 0 y
  app_St : ∀ f y, St 0 f → St 0 (M.app f y)
  fst_St : ∀ x, St 0 x → St 0 (M.fst x)
  snd_St : ∀ x, St 0 x → St 0 (M.snd x)
  pr_St : ∀ e y, St 0 (M.pr e y) → St 0 y
  emp_St : St 0 M.emp
  one_St : St 0 M.one
  /-- `Dom`, `app`, `fst`, `snd` and `pr` are given by formulas, at every stage. -/
  domF : Nat → Nat → Form
  appF : Nat → Nat → Nat → Form
  fstF : Nat → Nat → Form
  sndF : Nat → Nat → Form
  prF : Nat → Nat → Nat → Form
  dom_sat : ∀ k (v : List S) i j f y, v[i]? = some f → v[j]? = some y → St k f → St k y →
    (SatR (St k) M.mem Eq (domF i j) v ↔ Dom M.toBase f y)
  app_sat : ∀ k (v : List S) i j l z f y, v[i]? = some z → v[j]? = some f → v[l]? = some y →
    St k z → St k f → St k y → (SatR (St k) M.mem Eq (appF i j l) v ↔ z = M.app f y)
  fst_sat : ∀ k (v : List S) i j z x, v[i]? = some z → v[j]? = some x → St k z → St k x →
    (SatR (St k) M.mem Eq (fstF i j) v ↔ z = M.fst x)
  snd_sat : ∀ k (v : List S) i j z x, v[i]? = some z → v[j]? = some x → St k z → St k x →
    (SatR (St k) M.mem Eq (sndF i j) v ↔ z = M.snd x)
  pr_sat : ∀ k (v : List S) i j l x e y, v[i]? = some x → v[j]? = some e → v[l]? = some y →
    St k x → St k e → St k y → (SatR (St k) M.mem Eq (prF i j l) v ↔ x = M.pr e y)

attribute [instance] Tower.st_cl

theorem Tower.le {M : Ground S B} (T : Tower M) {k k' : Nat} (h : k ≤ k') {x : S} (hx : T.St k x) :
    T.St k' x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact T.mono _ _ ih

theorem Tower.le0 {M : Ground S B} (T : Tower M) {k : Nat} {x : S} (hx : T.St 0 x) : T.St k x :=
  T.le (Nat.zero_le k) hx

variable (M : Ground S B) (T : Tower M)

theorem Tower.ofU1 (k : Nat) (x : S) (hx : U1 M.toBase x) : T.St k x := T.le0 (T.base x hx)

/-- A stage is a set of the next stage. -/
theorem Tower.stage_set (k : Nat) : ∃ s, T.St (k + 1) s ∧ ∀ z, M.mem z s ↔ T.St k z := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  obtain ⟨s, hs, hs'⟩ := T.sep k (.eq 0 0) [] all_nil
  exact ⟨s, hs, fun z => (hs' z).trans ⟨fun h => h.1, fun h => ⟨h, (SatR_eq_at (a := z) (b := z) rfl rfl).2 rfl⟩⟩⟩

/-! ## Pairs of sets of the tower -/

def TSing (u a : S) : Prop := ∀ z, M.mem z u ↔ z = a

def TUp (u a b : S) : Prop := ∀ z, M.mem z u ↔ J (z = a ∨ z = b)

/-- `p` is the ordered pair of `a` and `b`. -/
def TKp (p a b : S) : Prop := J (∃ u, TSing M u a ∧ J (∃ w, TUp M w a b ∧ TUp M p u w))

instance (p a b : S) : Closed (TKp M p a b) := inferInstanceAs (Closed (J _))

section SatT

variable {E : S → Prop} [∀ x, Closed (E x)] (hE : ∀ x z, E x → M.mem z x → E z) {v : List S}

include hE

theorem sat_tsing {u a : Nat} {xu xa : S} (hu : v[u]? = some xu) (ha : v[a]? = some xa) (eu : E xu)
    (ea : E xa) : SatR E M.mem Eq (F.sing u a) v ↔ TSing M xu xa := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  have h0 : SatR E M.mem Eq (F.sing u a) v ↔ ∀ z, E z → (M.mem z xu ↔ z = xa) := by
    refine (SatR_all _ _).trans (forall_congr' fun z => imp_congr Iff.rfl ?_)
    rw [SatR_iff, SatR_mem_at (look_z z v) (look_s z hu), SatR_eq_at (look_z z v) (look_s z ha)]
  exact h0.trans ⟨fun h z => ⟨fun hz => (h z (hE _ _ eu hz)).1 hz, fun e => (h z (by rw [e]; exact ea)).2 e⟩,
    fun h z _ => h z⟩

theorem sat_tup {u a b : Nat} {xu xa xb : S} (hu : v[u]? = some xu) (ha : v[a]? = some xa)
    (hb : v[b]? = some xb) (eu : E xu) (ea : E xa) (eb : E xb) :
    SatR E M.mem Eq (F.up u a b) v ↔ TUp M xu xa xb := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  have h0 : SatR E M.mem Eq (F.up u a b) v ↔ ∀ z, E z → (M.mem z xu ↔ J (z = xa ∨ z = xb)) := by
    refine (SatR_all _ _).trans (forall_congr' fun z => imp_congr Iff.rfl ?_)
    rw [SatR_iff, SatR_mem_at (look_z z v) (look_s z hu), SatR_or, SatR_eq_at (look_z z v) (look_s z ha),
      SatR_eq_at (look_z z v) (look_s z hb)]
  refine h0.trans ⟨fun h z => ⟨fun hz => (h z (hE _ _ eu hz)).1 hz, fun e => (h z ?_).2 e⟩, fun h z _ => h z⟩
  jcases e with e | e
  · rw [e]; exact ea
  · rw [e]; exact eb

theorem sat_tkp {p a b : Nat} {xp xa xb : S} (hp : v[p]? = some xp) (ha : v[a]? = some xa)
    (hb : v[b]? = some xb) (ep : E xp) (ea : E xa) (eb : E xb) :
    SatR E M.mem Eq (F.kp p a b) v ↔ TKp M xp xa xb := by
  constructor
  · intro h
    have h : J (∃ u, E u ∧ (SatR E M.mem Eq (F.sing 0 (a + 1)) (u :: v) ∧
        J (∃ w, E w ∧ (SatR E M.mem Eq (F.up 0 (a + 2) (b + 2)) (w :: u :: v) ∧
          SatR E M.mem Eq (F.up (p + 2) 1 0) (w :: u :: v))))) := h
    jobtain ⟨u, eu, hs, h⟩ := h
    jobtain ⟨w, ew, hup, hpp⟩ := h
    exact ret ⟨u, (sat_tsing M hE (look_z u v) (look_s u ha) eu ea).1 hs,
      ret ⟨w, (sat_tup M hE (look_z w _) (look_s w (look_s u ha)) (look_s w (look_s u hb)) ew ea eb).1 hup,
        (sat_tup M hE (look_s w (look_s u hp)) (look_s w (look_z u v)) (look_z w _) ep eu ew).1 hpp⟩⟩
  · intro h
    show J (∃ u, E u ∧ (SatR E M.mem Eq (F.sing 0 (a + 1)) (u :: v) ∧
        J (∃ w, E w ∧ (SatR E M.mem Eq (F.up 0 (a + 2) (b + 2)) (w :: u :: v) ∧
          SatR E M.mem Eq (F.up (p + 2) 1 0) (w :: u :: v)))))
    jobtain ⟨u, hs, h⟩ := h
    jobtain ⟨w, hup, hpp⟩ := h
    have eu : E u := hE _ _ ep ((hpp u).2 (ret (Or.inl rfl)))
    have ew : E w := hE _ _ ep ((hpp w).2 (ret (Or.inr rfl)))
    exact ret ⟨u, eu, (sat_tsing M hE (look_z u v) (look_s u ha) eu ea).2 hs,
      ret ⟨w, ew, (sat_tup M hE (look_z w _) (look_s w (look_s u ha)) (look_s w (look_s u hb)) ew ea eb).2 hup,
        (sat_tup M hE (look_s w (look_s u hp)) (look_s w (look_z u v)) (look_z w _) ep eu ew).2 hpp⟩⟩

end SatT

/-- **The ordered pair is injective.** -/
theorem tkp_inj {p a b a' b' : S} (h : TKp M p a b) (h' : TKp M p a' b') : a = a' ∧ b = b' := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  jobtain ⟨u, hs, h⟩ := h
  jobtain ⟨w, hup, hpp⟩ := h
  jobtain ⟨u', hs', h'⟩ := h'
  jobtain ⟨w', hup', hpp'⟩ := h'
  have au : M.mem a u := (hs a).2 rfl
  have aw : M.mem a w := (hup a).2 (ret (Or.inl rfl))
  have bw : M.mem b w := (hup b).2 (ret (Or.inr rfl))
  have au' : M.mem a' u' := (hs' a').2 rfl
  have aw' : M.mem a' w' := (hup' a').2 (ret (Or.inl rfl))
  have bw' : M.mem b' w' := (hup' b').2 (ret (Or.inr rfl))
  have up : M.mem u p := (hpp u).2 (ret (Or.inl rfl))
  have wp : M.mem w p := (hpp w).2 (ret (Or.inr rfl))
  have wp' : M.mem w' p := (hpp' w').2 (ret (Or.inr rfl))
  have e1 : a = a' := by
    jcases (hpp' u).1 up with e | e
    · subst e
      exact ((hs a').1 au').symm
    · subst e
      exact ((hs a').1 aw').symm
  subst e1
  refine ⟨rfl, ?_⟩
  jcases (hpp' w).1 wp with e | e
  · subst e
    have eb : b = a := (hs' b).1 bw
    jcases (hpp w').1 wp' with e | e
    · subst e
      exact eb.trans ((hs b').1 bw').symm
    · subst e
      exact eb.trans ((hs' b').1 bw').symm
  · subst e
    jcases (hup b').1 bw' with e | e
    · jcases (hup' b).1 bw with e2 | e2
      · exact e2.trans e.symm
      · exact e2
    · exact e.symm

/-- Two sets of a stage have a pair, two stages higher. -/
theorem exists_tkp {k : Nat} {a b : S} (ha : T.St k a) (hb : T.St k b) :
    ∃ p, T.St (k + 2) p ∧ TKp M p a b := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  have up : ∀ (j : Nat) (c d : S), T.St j c → T.St j d → ∃ w, T.St (j + 1) w ∧ TUp M w c d := by
    intro j c d hc hd
    obtain ⟨w, hw, hw'⟩ := T.sep j (.or (.eq 0 1) (.eq 0 2)) [c, d] (all_cons hc (all_cons hd all_nil))
    have hw'' : ∀ z, M.mem z w ↔ T.St j z ∧ J (z = c ∨ z = d) := fun z =>
      (hw' z).trans (and_congr Iff.rfl ((SatR_or _ _ _).trans
        (J_congr (or_congr (SatR_eq_at rfl rfl) (SatR_eq_at rfl rfl)))))
    refine ⟨w, hw, fun z => (hw'' z).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
    jcases h with e | e
    · rw [e]; exact hc
    · rw [e]; exact hd
  obtain ⟨u, hu, hu'⟩ := T.sep k (.eq 0 1) [a] (all_cons ha all_nil)
  have h1 : TSing M u a := fun z => (hu' z).trans
    ⟨fun h => (SatR_eq_at rfl rfl).1 h.2, fun e => ⟨by rw [e]; exact ha, (SatR_eq_at rfl rfl).2 e⟩⟩
  obtain ⟨w, hw, h2⟩ := up k a b ha hb
  obtain ⟨p, hp, h3⟩ := up (k + 1) u w hu hw
  exact ⟨p, hp, ret ⟨u, h1, ret ⟨w, h2, h3⟩⟩⟩

/-- A pair of two sets of a stage is two stages higher. -/
theorem tkp_St {k : Nat} {p a b : S} (ha : T.St k a) (hb : T.St k b) (h : TKp M p a b) : T.St (k + 2) p := by
  obtain ⟨p', hp', h'⟩ := exists_tkp M T ha hb
  jobtain ⟨u, hs, h⟩ := h
  jobtain ⟨w, hup, hpp⟩ := h
  jobtain ⟨u', hs', h'⟩ := h'
  jobtain ⟨w', hup', hpp'⟩ := h'
  have e1 : u = u' := M.ext u u' fun z => (hs z).trans (hs' z).symm
  have e2 : w = w' := M.ext w w' fun z => (hup z).trans (hup' z).symm
  subst e1; subst e2
  have e3 : p = p' := M.ext p p' fun z => (hpp z).trans (hpp' z).symm
  rw [e3]
  exact hp'

/-! ## Graphs -/

/-- **The graph of a relation `R n V x`** between two sets of `U1` and a set of `St 0`: the pairs of the pair
of `n` and `V` with `x`. -/
def GSR (R : S → S → S → Prop) (p : S) : Prop :=
  J (∃ c, U1 M.toBase c ∧ J (∃ x, T.St 0 x ∧ (TKp M p c x ∧
    J (∃ n, U1 M.toBase n ∧ J (∃ V, U1 M.toBase V ∧ (IsKp M c n V ∧ R n V x))))))

/-- The triple of `n`, `V` and `x` is in the set `G`. -/
def InG (G n V x : S) : Prop :=
  J (∃ c, U1 M.toBase c ∧ (IsKp M c n V ∧ J (∃ p, M.mem p G ∧ TKp M p c x)))

instance (G n V x : S) : Closed (InG M G n V x) := inferInstanceAs (Closed (J _))

theorem inG_iff {R : S → S → S → Prop} [∀ n V x, Closed (R n V x)] {G : S} (hG : ∀ p, M.mem p G ↔ GSR M T R p)
    {n V x : S} (hn : U1 M.toBase n) (hV : U1 M.toBase V) (hx : T.St 0 x) : InG M G n V x ↔ R n V x := by
  constructor
  · intro h
    jobtain ⟨c, hc, hk, h⟩ := h
    jobtain ⟨p, hp, htk⟩ := h
    have h := (hG p).1 hp
    jobtain ⟨c', hc', h⟩ := h
    jobtain ⟨x', hx', htk', h⟩ := h
    jobtain ⟨n', hn', h⟩ := h
    jobtain ⟨V', hV', hk', hR⟩ := h
    obtain ⟨e1, e2⟩ := tkp_inj M htk htk'
    subst e1; subst e2
    obtain ⟨e3, e4⟩ := kp_inj M hn hV hn' hV' hk hk'
    subst e3; subst e4
    exact hR
  · intro h
    obtain ⟨c, hc, hk⟩ := exists_kp M hn hV
    obtain ⟨p, _, htk⟩ := exists_tkp M T (T.base c hc) hx
    exact ret ⟨c, hc, hk, ret ⟨p, (hG p).2 (ret ⟨c, hc, ret ⟨x, hx, htk, ret ⟨n, hn, ret ⟨V, hV, hk, h⟩⟩⟩⟩), htk⟩⟩

/-- The formula of `InG`, with `u` the variable of the set `u1`. -/
def F.inG (u G n V x : Nat) : Form :=
  .exIn u (.and ((F.kp 0 (n + 1) (V + 1)).rel1 (u + 1)) (.ex (.and (.mem 0 (G + 2)) (F.kp 0 1 (x + 2)))))

theorem sat_inG {k : Nat} {v : List S} {u G n V x : Nat} {xG xn xV xx : S} (hu : v[u]? = some T.u1)
    (hG : v[G]? = some xG) (hn : v[n]? = some xn) (hV : v[V]? = some xV) (hx : v[x]? = some xx)
    (eG : T.St k xG) (ex : T.St k xx) :
    SatR (T.St k) M.mem Eq (F.inG u G n V x) v ↔ InG M xG xn xV xx := by
  refine (SatR_exIn (T.ofU1 M k) T.u1_iff hu _).trans (jex_congr fun c hc => and_congr
    ((SatR_rel1 (T.ofU1 M k) T.u1_iff _ (u + 1) (c :: v) (look_s c hu)).trans
      (sat_kp M (look_z c v) (look_s c hn) (look_s c hV))) ?_)
  show J (∃ p, T.St k p ∧ (SatR (T.St k) M.mem Eq (.mem 0 (G + 2)) (p :: c :: v) ∧
    SatR (T.St k) M.mem Eq (F.kp 0 1 (x + 2)) (p :: c :: v))) ↔ J (∃ p, M.mem p xG ∧ TKp M p c xx)
  exact J_congr
    ⟨fun ⟨p, ep, hm, hk⟩ => ⟨p, (SatR_mem_at (look_z p _) (look_s p (look_s c hG))).1 hm,
      (sat_tkp M (T.trans k) (look_z p _) (look_s p (look_z c v)) (look_s p (look_s c hx)) ep
        (T.ofU1 M k c hc) ex).1 hk⟩,
    fun ⟨p, hm, hk⟩ => ⟨p, T.trans k _ _ eG hm, (SatR_mem_at (look_z p _) (look_s p (look_s c hG))).2 hm,
      (sat_tkp M (T.trans k) (look_z p _) (look_s p (look_z c v)) (look_s p (look_s c hx))
        (T.trans k _ _ eG hm) (T.ofU1 M k c hc) ex).2 hk⟩⟩

/-- The formula of a graph, from the formula `β` of the relation over the variables
`V, n, x, c, p, u1, s0, …`. -/
def F.shell (β : Form) : Form :=
  .exIn 1 (.exIn 3 (.and (F.kp 2 1 0) (.exIn 3 (.exIn 4 (.and ((F.kp 3 1 0).rel1 5) β)))))

/-- **A relation given by a formula has a graph in the tower.** -/
theorem graph_of_body {k : Nat} (hk : 2 ≤ k) {s0 : S} (hs0 : ∀ z, M.mem z s0 ↔ T.St 0 z) (es0 : T.St k s0)
    (ps : List S) (hps : ∀ p ∈ ps, T.St k p) (β : Form) (R : S → S → S → Prop)
    (hβ : ∀ n V x c p, U1 M.toBase n → U1 M.toBase V → T.St 0 x →
      (SatR (T.St k) M.mem Eq β (V :: n :: x :: c :: p :: T.u1 :: s0 :: ps) ↔ R n V x)) :
    ∃ G, T.St (k + 1) G ∧ ∀ p, M.mem p G ↔ GSR M T R p := by
  obtain ⟨G, hG, hG'⟩ := T.sep k (F.shell β) (T.u1 :: s0 :: ps) (all_cons (T.le0 T.u1_St) (all_cons es0 hps))
  refine ⟨G, hG, fun p => (hG' p).trans ?_⟩
  have key : T.St k p → (SatR (T.St k) M.mem Eq (F.shell β) (p :: T.u1 :: s0 :: ps) ↔ GSR M T R p) := fun ep =>
    (SatR_exIn (T.ofU1 M k) T.u1_iff rfl _).trans (jex_congr fun c hc =>
      (SatR_exIn (fun _ hz => T.le0 hz) hs0 rfl _).trans (jex_congr fun x hx =>
        and_congr (sat_tkp M (T.trans k) rfl rfl rfl ep (T.ofU1 M k c hc) (T.le0 hx))
          ((SatR_exIn (T.ofU1 M k) T.u1_iff rfl _).trans (jex_congr fun n hn =>
            (SatR_exIn (T.ofU1 M k) T.u1_iff rfl _).trans (jex_congr fun V hV =>
              and_congr ((SatR_rel1 (T.ofU1 M k) T.u1_iff _ 5 _ rfl).trans (sat_kp M rfl rfl rfl))
                (hβ n V x c p hn hV hx))))))
  refine ⟨fun ⟨ep, h⟩ => (key ep).1 h, fun h => ?_⟩
  have ep : T.St k p := by
    have h' := h
    jobtain ⟨c, hc, h'⟩ := h'
    jobtain ⟨x, hx, htk, _⟩ := h'
    exact T.le hk (tkp_St M T (T.base c hc) hx htk)
  exact ⟨ep, (key ep).2 h⟩

/-! ## The formulas of the constructors of the shapes -/

variable (tb : Tables M Nat) (cn : CNames M tb) (ct : CTables M tb cn)

/-- The formula of `Merge`, over `U1`. -/
def F.mg (n V V' V'' LO SH : Nat) : Form :=
  .and
    (.all (.imp (F.inR (LO + 1) (n + 1) 0) (.all (.iff (F.inR (V'' + 2) 1 0) (F.inR (V + 2) 1 0)))))
    (.all (.all (.imp (F.inR3 (SH + 2) (n + 2) 1 0)
      (.all (.iff (F.inR (V'' + 3) 1 0) (F.inR (V' + 3) 2 0))))))

theorem sat_mg {v : List S} {n V V' V'' LO SH : Nat} {xn xV xV' xV'' : S} (hn : v[n]? = some xn)
    (hV : v[V]? = some xV) (hV' : v[V']? = some xV') (hV'' : v[V'']? = some xV'')
    (hLO : v[LO]? = some cn.LO) (hSH : v[SH]? = some cn.SH) :
    SatR (U1 M.toBase) M.mem Eq (F.mg n V V' V'' LO SH) v ↔ Merge M tb cn xn xV xV' xV'' :=
  and_congr
    ((SatR_all _ _).trans (forall_congr' fun a => imp_congr Iff.rfl ((SatR_imp _ _ _).trans
      (imp_congr (sat_inR M (look_s a hLO) (look_s a hn) (look_z a v))
        ((SatR_all _ _).trans (forall_congr' fun l => imp_congr Iff.rfl ((SatR_iff _ _ _).trans
          (iff_congr (sat_inR M (look_s l (look_s a hV'')) (look_s l (look_z a v)) (look_z l _))
            (sat_inR M (look_s l (look_s a hV)) (look_s l (look_z a v)) (look_z l _))))))))))
    ((SatR_all _ _).trans (forall_congr' fun a => imp_congr Iff.rfl ((SatR_all _ _).trans
      (forall_congr' fun a' => imp_congr Iff.rfl ((SatR_imp _ _ _).trans
        (imp_congr (sat_inR3 M (look_s a' (look_s a hSH)) (look_s a' (look_s a hn)) (look_s a' (look_z a v))
            (look_z a' _))
          ((SatR_all _ _).trans (forall_congr' fun l => imp_congr Iff.rfl ((SatR_iff _ _ _).trans
            (iff_congr
              (sat_inR M (look_s l (look_s a' (look_s a hV''))) (look_s l (look_z a' _)) (look_z l _))
              (sat_inR M (look_s l (look_s a' (look_s a hV'))) (look_s l (look_s a' (look_z a v)))
                (look_z l _))))))))))))

/-- The formula of `BdI` at the shape `ty`, over the variables `V, n, x, c, p, u1, s0, TY, RED, NXT, BASE`. -/
def F.tyB : Form :=
  .and (.mem 2 5)
    (Form.rel1 5 (.ex (.and (F.inR 8 2 0) (.ex (.and (F.kp 0 1 4) (F.ei 0 2 10 11 12))))))

theorem sat_tyB {k : Nat} (s0 n V x c p : S) :
    SatR (T.St k) M.mem Eq F.tyB (V :: n :: x :: c :: p :: T.u1 :: s0 :: [ct.TY, tb.RED, tb.NXT, tb.BASE]) ↔
      BdI M tb cn ct .ty n V x :=
  and_congr ((SatR_mem_at rfl rfl).trans (T.u1_iff x))
    ((SatR_rel1 (T.ofU1 M k) T.u1_iff _ 5 _ rfl).trans (jex_congr fun _ _ =>
      and_congr (sat_inR M rfl rfl rfl) (jex_congr fun _ _ =>
        and_congr (sat_kp M rfl rfl rfl) (sat_ei M tb rfl rfl rfl rfl rfl))))

/-- `BdI` at an arrow, with the graphs `Ga` and `Gb` in place of `BdI` at the components. -/
def ArrR (a b : RSh) (Ga Gb n V f : S) : Prop :=
  ∀ n', U1 M.toBase n' → (M.mem n' (cn.CODE a.m) → ∀ V', U1 M.toBase V' → ∀ y, T.St 0 y →
    (Dom M.toBase f y → (InG M Ga n' V' y → ∀ n'', U1 M.toBase n'' →
      (InR3 M (ct.APP a.m b.m) n n' n'' → ∀ V'', U1 M.toBase V'' →
        (Merge M tb cn n V V' V'' → ∀ z, T.St 0 z → (z = M.app f y → InG M Gb n'' V'' z))))))

/-- The formula of `ArrR`, over the variables `V, n, f, c, p, u1, s0, CODE, APP, LO, SH, Ga, Gb`. -/
def Tower.arrB : Form :=
  .allIn 5 (.imp (.mem 0 8) (.allIn 6 (.allIn 8 (.imp (T.domF 5 0) (.imp (F.inG 8 14 2 1 0)
    (.allIn 8 (.imp (Form.rel1 9 (F.inR3 12 5 3 0)) (.allIn 9 (.imp (Form.rel1 10 (F.mg 6 5 3 0 14 15))
      (.allIn 11 (.imp (T.appF 0 8 3) (F.inG 11 18 2 1 0))))))))))))

theorem sat_arrB {k : Nat} {a b : RSh} {s0 Ga Gb : S} (hs0 : ∀ z, M.mem z s0 ↔ T.St 0 z)
    (eGa : T.St k Ga) (eGb : T.St k Gb) (n V f c p : S) (hf : T.St 0 f) :
    SatR (T.St k) M.mem Eq (Tower.arrB M T)
        (V :: n :: f :: c :: p :: T.u1 :: s0 :: [cn.CODE a.m, ct.APP a.m b.m, cn.LO, cn.SH, Ga, Gb]) ↔
      ArrR M T tb cn ct a b Ga Gb n V f :=
  (SatR_allIn (T.ofU1 M k) T.u1_iff rfl _).trans (forall_congr' fun _ => imp_congr_right fun _ =>
    (SatR_imp _ _ _).trans (imp_congr (SatR_mem_at rfl rfl)
      ((SatR_allIn (T.ofU1 M k) T.u1_iff rfl _).trans (forall_congr' fun _ => imp_congr_right fun _ =>
        (SatR_allIn (fun _ hz => T.le0 hz) hs0 rfl _).trans (forall_congr' fun y => imp_congr_right fun hy =>
          (SatR_imp _ _ _).trans (imp_congr (T.dom_sat k _ 5 0 f y rfl rfl (T.le0 hf) (T.le0 hy))
            ((SatR_imp _ _ _).trans (imp_congr (sat_inG M T rfl rfl rfl rfl rfl eGa (T.le0 hy))
              ((SatR_allIn (T.ofU1 M k) T.u1_iff rfl _).trans (forall_congr' fun _ =>
                imp_congr_right fun _ => (SatR_imp _ _ _).trans (imp_congr
                  ((SatR_rel1 (T.ofU1 M k) T.u1_iff _ 9 _ rfl).trans (sat_inR3 M rfl rfl rfl rfl))
                  ((SatR_allIn (T.ofU1 M k) T.u1_iff rfl _).trans (forall_congr' fun _ =>
                    imp_congr_right fun _ => (SatR_imp _ _ _).trans (imp_congr
                      ((SatR_rel1 (T.ofU1 M k) T.u1_iff _ 10 _ rfl).trans
                        (sat_mg M tb cn rfl rfl rfl rfl rfl rfl))
                      ((SatR_allIn (fun _ hz => T.le0 hz) hs0 rfl _).trans (forall_congr' fun z =>
                        imp_congr_right fun hz => (SatR_imp _ _ _).trans (imp_congr
                          (T.app_sat k _ 0 8 3 z f y rfl rfl rfl (T.le0 hz) (T.le0 hf) (T.le0 hy))
                          (sat_inG M T rfl rfl rfl rfl rfl eGb (T.le0 hz)))))))))))))))))))

/-- `BdI` at a product, with the graphs `Ga` and `Gb` in place of `BdI` at the components. -/
def ProdR (a b : RSh) (Ga Gb n V x : S) : Prop :=
  (∀ n1, U1 M.toBase n1 → (InR M (ct.FST a.m b.m) n n1 → ∀ z, T.St 0 z → (z = M.fst x → InG M Ga n1 V z))) ∧
  (∀ n2, U1 M.toBase n2 → (InR M (ct.SND a.m b.m) n n2 → ∀ z, T.St 0 z → (z = M.snd x → InG M Gb n2 V z)))

/-- The formula of `ProdR`, over the variables `V, n, x, c, p, u1, s0, FST, SND, Ga, Gb`. -/
def Tower.prodB : Form :=
  .and
    (.allIn 5 (.imp (Form.rel1 6 (F.inR 8 2 0)) (.allIn 7 (.imp (T.fstF 0 4) (F.inG 7 11 1 2 0)))))
    (.allIn 5 (.imp (Form.rel1 6 (F.inR 9 2 0)) (.allIn 7 (.imp (T.sndF 0 4) (F.inG 7 12 1 2 0)))))

theorem sat_prodB {k : Nat} {a b : RSh} {s0 Ga Gb : S} (hs0 : ∀ z, M.mem z s0 ↔ T.St 0 z)
    (eGa : T.St k Ga) (eGb : T.St k Gb) (n V x c p : S) (hx : T.St 0 x) :
    SatR (T.St k) M.mem Eq (Tower.prodB M T)
        (V :: n :: x :: c :: p :: T.u1 :: s0 :: [ct.FST a.m b.m, ct.SND a.m b.m, Ga, Gb]) ↔
      ProdR M T tb cn ct a b Ga Gb n V x :=
  and_congr
    ((SatR_allIn (T.ofU1 M k) T.u1_iff rfl _).trans (forall_congr' fun _ => imp_congr_right fun _ =>
      (SatR_imp _ _ _).trans (imp_congr
        ((SatR_rel1 (T.ofU1 M k) T.u1_iff _ 6 _ rfl).trans (sat_inR M rfl rfl rfl))
        ((SatR_allIn (fun _ hz => T.le0 hz) hs0 rfl _).trans (forall_congr' fun z =>
          imp_congr_right fun hz => (SatR_imp _ _ _).trans (imp_congr
            (T.fst_sat k _ 0 4 z x rfl rfl (T.le0 hz) (T.le0 hx))
            (sat_inG M T rfl rfl rfl rfl rfl eGa (T.le0 hz))))))))
    ((SatR_allIn (T.ofU1 M k) T.u1_iff rfl _).trans (forall_congr' fun _ => imp_congr_right fun _ =>
      (SatR_imp _ _ _).trans (imp_congr
        ((SatR_rel1 (T.ofU1 M k) T.u1_iff _ 6 _ rfl).trans (sat_inR M rfl rfl rfl))
        ((SatR_allIn (fun _ hz => T.le0 hz) hs0 rfl _).trans (forall_congr' fun z =>
          imp_congr_right fun hz => (SatR_imp _ _ _).trans (imp_congr
            (T.snd_sat k _ 0 4 z x rfl rfl (T.le0 hz) (T.le0 hx))
            (sat_inG M T rfl rfl rfl rfl rfl eGb (T.le0 hz))))))))

/-- `BdI` at a sum, with the graphs `Ga` and `Gb` in place of `BdI` at the components. -/
def SumR (a b : RSh) (Ga Gb n V x : S) : Prop :=
  (∀ y, T.St 0 y → (x = M.pr M.emp y → ∀ n1, U1 M.toBase n1 →
    (InR M (ct.FST a.m b.m) n n1 → InG M Ga n1 V y))) ∧
  (∀ y, T.St 0 y → (x = M.pr M.one y → ∀ n2, U1 M.toBase n2 →
    (InR M (ct.SND a.m b.m) n n2 → InG M Gb n2 V y)))

/-- The formula of `SumR`, over the variables `V, n, x, c, p, u1, s0, FST, SND, Ga, Gb, emp, one`. -/
def Tower.sumB : Form :=
  .and
    (.allIn 6 (.imp (T.prF 3 12 0) (.allIn 6 (.imp (Form.rel1 7 (F.inR 9 3 0)) (F.inG 7 11 0 2 1)))))
    (.allIn 6 (.imp (T.prF 3 13 0) (.allIn 6 (.imp (Form.rel1 7 (F.inR 10 3 0)) (F.inG 7 12 0 2 1)))))

theorem sat_sumB {k : Nat} {a b : RSh} {s0 Ga Gb : S} (hs0 : ∀ z, M.mem z s0 ↔ T.St 0 z)
    (eGa : T.St k Ga) (eGb : T.St k Gb) (n V x c p : S) (hx : T.St 0 x) :
    SatR (T.St k) M.mem Eq (Tower.sumB M T)
        (V :: n :: x :: c :: p :: T.u1 :: s0 :: [ct.FST a.m b.m, ct.SND a.m b.m, Ga, Gb, M.emp, M.one]) ↔
      SumR M T tb cn ct a b Ga Gb n V x :=
  and_congr
    ((SatR_allIn (fun _ hz => T.le0 hz) hs0 rfl _).trans (forall_congr' fun y => imp_congr_right fun hy =>
      (SatR_imp _ _ _).trans (imp_congr
        (T.pr_sat k _ 3 12 0 x M.emp y rfl rfl rfl (T.le0 hx) (T.le0 T.emp_St) (T.le0 hy))
        ((SatR_allIn (T.ofU1 M k) T.u1_iff rfl _).trans (forall_congr' fun _ => imp_congr_right fun _ =>
          (SatR_imp _ _ _).trans (imp_congr
            ((SatR_rel1 (T.ofU1 M k) T.u1_iff _ 7 _ rfl).trans (sat_inR M rfl rfl rfl))
            (sat_inG M T rfl rfl rfl rfl rfl eGa (T.le0 hy))))))))
    ((SatR_allIn (fun _ hz => T.le0 hz) hs0 rfl _).trans (forall_congr' fun y => imp_congr_right fun hy =>
      (SatR_imp _ _ _).trans (imp_congr
        (T.pr_sat k _ 3 13 0 x M.one y rfl rfl rfl (T.le0 hx) (T.le0 T.one_St) (T.le0 hy))
        ((SatR_allIn (T.ofU1 M k) T.u1_iff rfl _).trans (forall_congr' fun _ => imp_congr_right fun _ =>
          (SatR_imp _ _ _).trans (imp_congr
            ((SatR_rel1 (T.ofU1 M k) T.u1_iff _ 7 _ rfl).trans (sat_inR M rfl rfl rfl))
            (sat_inG M T rfl rfl rfl rfl rfl eGb (T.le0 hy))))))))

/-- The formula of `BdI` at a quotient, over the variables `V, n, x, c, p, u1, s0, Ga`. -/
def F.quotB : Form := .ex (.and (.mem 0 3) (F.inG 6 8 2 1 0))

theorem sat_quotB {k : Nat} {s0 Ga : S} (eGa : T.St k Ga) (n V x c p : S) (hx : T.St 0 x) :
    SatR (T.St k) M.mem Eq F.quotB (V :: n :: x :: c :: p :: T.u1 :: s0 :: [Ga]) ↔
      J (∃ y, M.mem y x ∧ InG M Ga n V y) := by
  show J (∃ y, T.St k y ∧ (SatR (T.St k) M.mem Eq (.mem 0 3) (y :: V :: n :: x :: c :: p :: T.u1 :: s0 :: [Ga]) ∧
    SatR (T.St k) M.mem Eq (F.inG 6 8 2 1 0) (y :: V :: n :: x :: c :: p :: T.u1 :: s0 :: [Ga]))) ↔ _
  exact J_congr
    ⟨fun ⟨y, ey, hm, hg⟩ => ⟨y, (SatR_mem_at rfl rfl).1 hm, (sat_inG M T rfl rfl rfl rfl rfl eGa ey).1 hg⟩,
    fun ⟨y, hm, hg⟩ => ⟨y, T.trans k _ _ (T.le0 hx) hm, (SatR_mem_at rfl rfl).2 hm,
      (sat_inG M T rfl rfl rfl rfl rfl eGa (T.trans k _ _ (T.le0 hx) hm)).2 hg⟩⟩

/-! ## The graph of `BdI`, by recursion on the shape -/

/-- **The graph of `BdI r` on `St 0` is a set of the tower**, at every shape. -/
theorem graph : ∀ r : RSh, ∃ k G, T.St k G ∧
    ∀ p, M.mem p G ↔ GSR M T (fun n V x => BdI M tb cn ct r n V x) p
  | .small => by
    have : ∀ x y : S, Closed (x = y) := M.eqCl
    obtain ⟨s0, es0, hs0⟩ := T.stage_set M 0
    obtain ⟨G, hG, hG'⟩ := graph_of_body M T (k := 2) (Nat.le_refl 2) hs0 (T.le (by decide) es0) [] all_nil
      (.eq 0 0) (fun n V x => BdI M tb cn ct .small n V x)
      (fun n V x c p _ _ _ => ⟨fun _ => trivial, fun _ => (SatR_eq_at (a := V) (b := V) rfl rfl).2 rfl⟩)
    exact ⟨_, G, hG, hG'⟩
  | .ty => by
    obtain ⟨s0, es0, hs0⟩ := T.stage_set M 0
    obtain ⟨G, hG, hG'⟩ := graph_of_body M T (k := 2) (Nat.le_refl 2) hs0 (T.le (by decide) es0)
      [ct.TY, tb.RED, tb.NXT, tb.BASE]
      (all_cons (T.ofU1 M 2 _ ct.TY_U1) (all_cons (T.ofU1 M 2 _ tb.RED_U1) (all_cons (T.ofU1 M 2 _ tb.NXT_U1)
        (all_cons (T.ofU1 M 2 _ tb.BASE_U1) all_nil))))
      F.tyB (fun n V x => BdI M tb cn ct .ty n V x)
      (fun n V x c p _ _ _ => sat_tyB M T tb cn ct s0 n V x c p)
    exact ⟨_, G, hG, hG'⟩
  | .arr a b => by
    have := BdI.cl M tb cn ct a
    have := BdI.cl M tb cn ct b
    obtain ⟨ka, Ga, eGa, hGa⟩ := graph a
    obtain ⟨kb, Gb, eGb, hGb⟩ := graph b
    obtain ⟨s0, es0, hs0⟩ := T.stage_set M 0
    have h2 : 2 ≤ ka + kb + 2 := Nat.le_add_left 2 _
    have eGa' : T.St (ka + kb + 2) Ga := T.le (by omega) eGa
    have eGb' : T.St (ka + kb + 2) Gb := T.le (by omega) eGb
    obtain ⟨G, hG, hG'⟩ := graph_of_body M T h2 hs0 (T.le (by omega) es0)
      [cn.CODE a.m, ct.APP a.m b.m, cn.LO, cn.SH, Ga, Gb]
      (all_cons (T.ofU1 M _ _ (cn.CODE_U1 _)) (all_cons (T.ofU1 M _ _ (ct.APP_U1 _ _))
        (all_cons (T.ofU1 M _ _ cn.LO_U1) (all_cons (T.ofU1 M _ _ cn.SH_U1)
          (all_cons eGa' (all_cons eGb' all_nil))))))
      (Tower.arrB M T) (fun n V x => BdI M tb cn ct (.arr a b) n V x)
      (fun n V f c p hn hV hf => (sat_arrB M T tb cn ct hs0 eGa' eGb' n V f c p hf).trans
        ⟨fun h n' hn' hc V' hV' y hy hb n'' hn'' ha V'' hV'' hm =>
          have hy0 := T.dom_St f y hf hy
          (inG_iff M T hGb hn'' hV'' (T.app_St f y hf)).1
            (h n' hn' hc V' hV' y hy0 hy ((inG_iff M T hGa hn' hV' hy0).2 hb) n'' hn'' ha V'' hV'' hm _
              (T.app_St f y hf) rfl),
        fun h n' hn' hc V' hV' y hy0 hy hg n'' hn'' ha V'' hV'' hm z hz e => by
          subst e
          exact (inG_iff M T hGb hn'' hV'' hz).2
            (h n' hn' hc V' hV' y hy ((inG_iff M T hGa hn' hV' hy0).1 hg) n'' hn'' ha V'' hV'' hm)⟩)
    exact ⟨_, G, hG, hG'⟩
  | .prod a b => by
    have := BdI.cl M tb cn ct a
    have := BdI.cl M tb cn ct b
    obtain ⟨ka, Ga, eGa, hGa⟩ := graph a
    obtain ⟨kb, Gb, eGb, hGb⟩ := graph b
    obtain ⟨s0, es0, hs0⟩ := T.stage_set M 0
    have h2 : 2 ≤ ka + kb + 2 := Nat.le_add_left 2 _
    have eGa' : T.St (ka + kb + 2) Ga := T.le (by omega) eGa
    have eGb' : T.St (ka + kb + 2) Gb := T.le (by omega) eGb
    obtain ⟨G, hG, hG'⟩ := graph_of_body M T h2 hs0 (T.le (by omega) es0)
      [ct.FST a.m b.m, ct.SND a.m b.m, Ga, Gb]
      (all_cons (T.ofU1 M _ _ (ct.FST_U1 _ _)) (all_cons (T.ofU1 M _ _ (ct.SND_U1 _ _))
        (all_cons eGa' (all_cons eGb' all_nil))))
      (Tower.prodB M T) (fun n V x => BdI M tb cn ct (.prod a b) n V x)
      (fun n V x c p hn hV hx => (sat_prodB M T tb cn ct hs0 eGa' eGb' n V x c p hx).trans
        ⟨fun h => ⟨fun n1 hn1 hf => (inG_iff M T hGa hn1 hV (T.fst_St x hx)).1
              (h.1 n1 hn1 hf _ (T.fst_St x hx) rfl),
            fun n2 hn2 hf => (inG_iff M T hGb hn2 hV (T.snd_St x hx)).1
              (h.2 n2 hn2 hf _ (T.snd_St x hx) rfl)⟩,
          fun h => ⟨fun n1 hn1 hf z hz e => by
              subst e
              exact (inG_iff M T hGa hn1 hV hz).2 (h.1 n1 hn1 hf),
            fun n2 hn2 hf z hz e => by
              subst e
              exact (inG_iff M T hGb hn2 hV hz).2 (h.2 n2 hn2 hf)⟩⟩)
    exact ⟨_, G, hG, hG'⟩
  | .sum a b => by
    have := BdI.cl M tb cn ct a
    have := BdI.cl M tb cn ct b
    obtain ⟨ka, Ga, eGa, hGa⟩ := graph a
    obtain ⟨kb, Gb, eGb, hGb⟩ := graph b
    obtain ⟨s0, es0, hs0⟩ := T.stage_set M 0
    have h2 : 2 ≤ ka + kb + 2 := Nat.le_add_left 2 _
    have eGa' : T.St (ka + kb + 2) Ga := T.le (by omega) eGa
    have eGb' : T.St (ka + kb + 2) Gb := T.le (by omega) eGb
    obtain ⟨G, hG, hG'⟩ := graph_of_body M T h2 hs0 (T.le (by omega) es0)
      [ct.FST a.m b.m, ct.SND a.m b.m, Ga, Gb, M.emp, M.one]
      (all_cons (T.ofU1 M _ _ (ct.FST_U1 _ _)) (all_cons (T.ofU1 M _ _ (ct.SND_U1 _ _))
        (all_cons eGa' (all_cons eGb' (all_cons (T.le0 T.emp_St) (all_cons (T.le0 T.one_St) all_nil))))))
      (Tower.sumB M T) (fun n V x => BdI M tb cn ct (.sum a b) n V x)
      (fun n V x c p hn hV hx => (sat_sumB M T tb cn ct hs0 eGa' eGb' n V x c p hx).trans
        ⟨fun h => ⟨fun y e n1 hn1 hf =>
              have hy : T.St 0 y := T.pr_St M.emp y (e ▸ hx)
              (inG_iff M T hGa hn1 hV hy).1 (h.1 y hy e n1 hn1 hf),
            fun y e n2 hn2 hf =>
              have hy : T.St 0 y := T.pr_St M.one y (e ▸ hx)
              (inG_iff M T hGb hn2 hV hy).1 (h.2 y hy e n2 hn2 hf)⟩,
          fun h => ⟨fun y hy e n1 hn1 hf => (inG_iff M T hGa hn1 hV hy).2 (h.1 y e n1 hn1 hf),
            fun y hy e n2 hn2 hf => (inG_iff M T hGb hn2 hV hy).2 (h.2 y e n2 hn2 hf)⟩⟩)
    exact ⟨_, G, hG, hG'⟩
  | .quot a => by
    have := BdI.cl M tb cn ct a
    obtain ⟨ka, Ga, eGa, hGa⟩ := graph a
    obtain ⟨s0, es0, hs0⟩ := T.stage_set M 0
    have h2 : 2 ≤ ka + 2 := Nat.le_add_left 2 _
    have eGa' : T.St (ka + 2) Ga := T.le (by omega) eGa
    obtain ⟨G, hG, hG'⟩ := graph_of_body M T h2 hs0 (T.le (by omega) es0) [Ga] (all_cons eGa' all_nil)
      F.quotB (fun n V x => BdI M tb cn ct (.quot a) n V x)
      (fun n V x c p hn hV hx => (sat_quotB M T eGa' n V x c p hx).trans
        (J_congr ⟨fun ⟨y, hm, hg⟩ => ⟨y, hm, (inG_iff M T hGa hn hV (T.trans 0 _ _ hx hm)).1 hg⟩,
          fun ⟨y, hm, hb⟩ => ⟨y, hm, (inG_iff M T hGa hn hV (T.trans 0 _ _ hx hm)).2 hb⟩⟩))
    exact ⟨_, G, hG, hG'⟩

/-! ## The cut -/

include tb cn ct in
/-- **The cut of a set of `St 0` by `P r` is a set of the tower, at every shape `r`**, under `Leaves`. -/
theorem cut_set (lv : Leaves M) (r : RSh) {a : S} (ha : T.St 0 a) :
    ∃ k c, T.St k c ∧ ∀ x, M.mem x c ↔ M.mem x a ∧ P M.toBase r x := by
  have := BdI.cl M tb cn ct r
  obtain ⟨k, G, eG, hG⟩ := graph M T tb cn ct r
  obtain ⟨c, hc, hc'⟩ := T.sep k
    (.and (.mem 0 1) (.exIn 2 (.and (.mem 0 4) (.exIn 3 (F.inG 4 6 1 0 2)))))
    [a, T.u1, cn.CODE r.m, G]
    (all_cons (T.le0 ha) (all_cons (T.le0 T.u1_St) (all_cons (T.ofU1 M k _ (cn.CODE_U1 _))
      (all_cons eG all_nil))))
  have key : ∀ x, T.St k x → (SatR (T.St k) M.mem Eq
      (.and (.mem 0 1) (.exIn 2 (.and (.mem 0 4) (.exIn 3 (F.inG 4 6 1 0 2)))))
      (x :: [a, T.u1, cn.CODE r.m, G]) ↔
      M.mem x a ∧ J (∃ n, U1 M.toBase n ∧ (M.mem n (cn.CODE r.m) ∧
        J (∃ V, U1 M.toBase V ∧ InG M G n V x)))) := fun x ex =>
    and_congr (SatR_mem_at rfl rfl) ((SatR_exIn (T.ofU1 M k) T.u1_iff rfl _).trans (jex_congr fun n _ =>
      and_congr (SatR_mem_at rfl rfl) ((SatR_exIn (T.ofU1 M k) T.u1_iff rfl _).trans (jex_congr fun V _ =>
        sat_inG M T rfl rfl rfl rfl rfl eG ex))))
  refine ⟨k + 1, c, hc, fun x => (hc' x).trans ⟨fun ⟨ex, h⟩ => ?_, fun ⟨hxa, hP⟩ => ?_⟩⟩
  · obtain ⟨hxa, h⟩ := (key x ex).1 h
    refine ⟨hxa, (P_iff_internal M tb cn ct lv r x).2 ?_⟩
    jobtain ⟨n, hn, hcode, h⟩ := h
    jobtain ⟨V, hV, hg⟩ := h
    exact ret ⟨n, hcode, ret ⟨V, hV, (inG_iff M T hG hn hV (T.trans 0 _ _ ha hxa)).1 hg⟩⟩
  · have hx0 : T.St 0 x := T.trans 0 _ _ ha hxa
    refine ⟨T.le0 hx0, (key x (T.le0 hx0)).2 ⟨hxa, ?_⟩⟩
    jobtain ⟨n, hcode, h⟩ := (P_iff_internal M tb cn ct lv r x).1 hP
    jobtain ⟨V, hV, hb⟩ := h
    have hn : U1 M.toBase n := (cn.CODE_U1 r.m).trans hcode
    exact ret ⟨n, hn, hcode, ret ⟨V, hV, (inG_iff M T hG hn hV hx0).2 hb⟩⟩

end Constructive
