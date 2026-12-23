/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.HeadReduction
import Constructible.Modal.Order

/-!
# The ground operations

`Ground S B` is `Base S B` (`Constructive.Majorant.Bounds`) with what the separation by majorants uses of `L Θ`:

* `ext`, `wf`: extensionality and well-foundedness of `∈`;
* `sep`: **separation over `U1` for formulas**: for a formula `φ` of `Form` and parameters in `U1`, the set
  `{z ∈ U1 | U1 ⊨ φ(z, ps)}`. `U1` is the union of the stages of the bounds. Over `U o` this is `U.sep` at the
  stage of `U1` (`Constructive.Majorant.UniverseOperations`);
* `stS`: the stage of a bound is a set.

With `pow` for data from `Base` these give, in this file:

* singletons, unordered pairs and ordered pairs of sets of `U1`, as relations (`IsSing`, `IsUp`, `IsKp`) with
  existence in `U1` and injectivity (`exists_kp`, `kp_inj`). They are relations and not operations, because a
  formula has to say them; no choice of a set is made;
* `InR R a b`: the pair of `a` and `b` is a member of `R`; `Tr l`: the set `l` is transitive;
* for each of these the formula of `Form` that says it (`F.sing`, `F.up`, `F.kp`, `F.inR`, `F.tr`), with the
  lemma that satisfaction over `U1` is the relation (`sat_sing`, …).

A small toolkit for formulas with de Bruijn variables is at the beginning: the derived connectives `Form.imp`,
`Form.all`, `Form.iff`, `Form.or` with their satisfaction (`SatR_imp`, `SatR_all`, `SatR_iff`, `SatR_or`), the atoms
at given variables (`SatR_mem_at`, `SatR_eq_at`), and `look_z`, `look_s`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructible.Modal

open Truth

universe v u

/-! ## Formulas: derived connectives, atoms at given variables -/

section Toolkit

namespace Form

/-- Implication. -/
def imp (φ ψ : Form) : Form := .neg (.and φ (.neg ψ))
/-- Universal quantification. -/
def all (φ : Form) : Form := .neg (.ex (.neg φ))
/-- Biconditional. -/
def iff (φ ψ : Form) : Form := .and (imp φ ψ) (imp ψ φ)

end Form

variable [Truth] {α : Type u} {D : α → Prop} {m e : α → α → Prop}

theorem SatR_imp (φ ψ : Form) (v : List α) :
    SatR D m e (.imp φ ψ) v ↔ (SatR D m e φ v → SatR D m e ψ v) := by
  simp only [Form.imp, SatR]
  constructor
  · intro h h1
    jcases Truth.em (SatR D m e ψ v) with h2 | h2
    · exact h2
    · exact absurd' (h ⟨h1, h2⟩)
  · rintro h ⟨h1, h2⟩
    exact h2 (h h1)

theorem SatR_all (φ : Form) (v : List α) :
    SatR D m e (.all φ) v ↔ ∀ x, D x → SatR D m e φ (x :: v) := by
  simp only [Form.all, SatR]
  constructor
  · intro h x hx
    jcases Truth.em (SatR D m e φ (x :: v)) with h1 | h1
    · exact h1
    · exact absurd' (h (ret ⟨x, hx, h1⟩))
  · intro h k
    jobtain ⟨x, hx, h1⟩ := k
    exact h1 (h x hx)

theorem SatR_iff (φ ψ : Form) (v : List α) :
    SatR D m e (.iff φ ψ) v ↔ (SatR D m e φ v ↔ SatR D m e ψ v) := by
  show SatR D m e (.imp φ ψ) v ∧ SatR D m e (.imp ψ φ) v ↔ _
  rw [SatR_imp, SatR_imp]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem SatR_mem_at [∀ x y, Closed (m x y)] {i j : Nat} {v : List α} {a b : α} (h1 : v[i]? = some a)
    (h2 : v[j]? = some b) : SatR D m e (.mem i j) v ↔ m a b := by
  simp only [SatR]
  constructor
  · intro h
    jobtain ⟨x, y, hx, hy, h⟩ := h
    rw [h1] at hx; rw [h2] at hy
    cases hx; cases hy
    exact h
  · intro h
    exact ret ⟨a, b, h1, h2, h⟩

/-- Disjunction. -/
def Form.or (φ ψ : Form) : Form := .neg (.and (.neg φ) (.neg ψ))

theorem SatR_or (φ ψ : Form) (v : List α) :
    SatR D m e (.or φ ψ) v ↔ J (SatR D m e φ v ∨ SatR D m e ψ v) := by
  simp only [Form.or, SatR]
  constructor
  · intro h
    jcases Truth.em (SatR D m e φ v) with h1 | h1
    · exact ret (Or.inl h1)
    · jcases Truth.em (SatR D m e ψ v) with h2 | h2
      · exact ret (Or.inr h2)
      · exact absurd' (h ⟨h1, h2⟩)
  · rintro h ⟨h1, h2⟩
    jcases h with h | h
    · exact h1 h
    · exact h2 h

theorem SatR_eq_at [∀ x y, Closed (e x y)] {i j : Nat} {v : List α} {a b : α} (h1 : v[i]? = some a)
    (h2 : v[j]? = some b) : SatR D m e (.eq i j) v ↔ e a b := by
  simp only [SatR]
  constructor
  · intro h
    jobtain ⟨x, y, hx, hy, h⟩ := h
    rw [h1] at hx; rw [h2] at hy
    cases hx; cases hy
    exact h
  · intro h
    exact ret ⟨a, b, h1, h2, h⟩

theorem look_z (a : α) (v : List α) : (a :: v)[0]? = some a := rfl

theorem look_s {v : List α} {i : Nat} {x : α} (a : α) (h : v[i]? = some x) : (a :: v)[i + 1]? = some x := by
  rw [List.getElem?_cons_succ]
  exact h

theorem jex_congr {P Q : α → Prop} (h : ∀ x, D x → (P x ↔ Q x)) :
    J (∃ x, D x ∧ P x) ↔ J (∃ x, D x ∧ Q x) :=
  J_congr ⟨fun ⟨x, hx, hp⟩ => ⟨x, hx, (h x hx).1 hp⟩, fun ⟨x, hx, hq⟩ => ⟨x, hx, (h x hx).2 hq⟩⟩

theorem all_cons {Q : α → Prop} {a : α} {l : List α} (ha : Q a) (h : ∀ p ∈ l, Q p) : ∀ p ∈ a :: l, Q p :=
  fun p hp => by
    cases hp with
    | head => exact ha
    | tail _ h' => exact h p h'

theorem all_nil {Q : α → Prop} : ∀ p ∈ ([] : List α), Q p := fun _ h => nomatch h

end Toolkit

end Constructible.Modal

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe v u

variable [Truth] {S : Type v} {B : Type u}

/-- **The union of the stages of the bounds.** -/
def U1 (M : Base S B) (x : S) : Prop := J (∃ b, M.inSt b x)

instance (M : Base S B) (x : S) : Closed (U1 M x) := inferInstanceAs (Closed (J _))

theorem U1.trans {M : Base S B} {x z : S} (hx : U1 M x) (hz : M.mem z x) : U1 M z := by
  jobtain ⟨b, hb⟩ := hx
  exact ret ⟨b, M.st_trans b x z hb hz⟩

/-- **`pow` for data**: a set whose members lie in one stage is in `U1`. -/
theorem U1.of_sub {M : Base S B} {b : B} {x : S} (h : ∀ z, M.mem z x → M.inSt b z) : U1 M x :=
  ret ⟨M.nxt b, M.pow b x h⟩

/-- **The ground operations.** -/
structure Ground (S : Type v) (B : Type u) extends Base S B where
  /-- Extensionality. -/
  ext : ∀ x y, (∀ z, mem z x ↔ mem z y) → x = y
  /-- Membership is well founded. -/
  wf : Truth.WF mem
  /-- **Separation over the union of the stages**, for formulas with parameters there. -/
  sep : ∀ (φ : Form) (ps : List S), (∀ p ∈ ps, J (∃ b, inSt b p)) →
    ∃ x : S, ∀ z, mem z x ↔ J (∃ b, inSt b z) ∧ SatR (fun y => J (∃ b, inSt b y)) mem Eq φ (z :: ps)
  /-- The stage of a bound is a set. -/
  stS : B → S
  stS_iff : ∀ b z, mem z (stS b) ↔ inSt b z

variable (M : Ground S B)

theorem Ground.eqCl (M : Ground S B) (x y : S) : Closed (x = y) :=
  have : Closed (∀ z, M.mem z x ↔ M.mem z y) := inferInstance
  Closed.of_iff (Q := ∀ z, M.mem z x ↔ M.mem z y) ⟨fun h z => by rw [h], M.ext x y⟩

/-- Separation, with `U1`. -/
theorem Ground.sep' (φ : Form) (ps : List S) (hps : ∀ p ∈ ps, U1 M.toBase p) :
    ∃ x : S, ∀ z, M.mem z x ↔ U1 M.toBase z ∧ SatR (U1 M.toBase) M.mem Eq φ (z :: ps) := M.sep φ ps hps

theorem Ground.stS_U1 (b : B) : U1 M.toBase (M.stS b) := U1.of_sub fun z hz => (M.stS_iff b z).1 hz

/-! ## Singletons, pairs, ordered pairs: the relations -/

/-- `u` is the singleton of `a`. -/
def IsSing (u a : S) : Prop := ∀ z, U1 M.toBase z → (M.mem z u ↔ z = a)

/-- `u` is the unordered pair of `a` and `b`. -/
def IsUp (u a b : S) : Prop := ∀ z, U1 M.toBase z → (M.mem z u ↔ J (z = a ∨ z = b))

/-- `p` is the ordered pair of `a` and `b` (Kuratowski). -/
def IsKp (p a b : S) : Prop :=
  J (∃ u, U1 M.toBase u ∧ (IsSing M u a ∧ J (∃ w, U1 M.toBase w ∧ (IsUp M w a b ∧ IsUp M p u w))))

/-- The pair of `a` and `b` is a member of `R`. -/
def InR (R a b : S) : Prop := J (∃ p, U1 M.toBase p ∧ (IsKp M p a b ∧ M.mem p R))

/-- `l` is transitive. -/
def Tr (l : S) : Prop := ∀ u, U1 M.toBase u → (M.mem u l → ∀ w, U1 M.toBase w → (M.mem w u → M.mem w l))

instance (p a b : S) : Closed (IsKp M p a b) := inferInstanceAs (Closed (J _))
instance (R a b : S) : Closed (InR M R a b) := inferInstanceAs (Closed (J _))
instance (l : S) : Closed (Tr M l) :=
  inferInstanceAs (Closed (∀ u, U1 M.toBase u → (M.mem u l → ∀ w, U1 M.toBase w → (M.mem w u → M.mem w l))))

/-! ## Their formulas -/

namespace F

/-- `v[u]` is the singleton of `v[a]`. -/
def sing (u a : Nat) : Form := .all (.iff (.mem 0 (u + 1)) (.eq 0 (a + 1)))

/-- `v[u]` is the unordered pair of `v[a]` and `v[b]`. -/
def up (u a b : Nat) : Form := .all (.iff (.mem 0 (u + 1)) (.or (.eq 0 (a + 1)) (.eq 0 (b + 1))))

/-- `v[p]` is the ordered pair of `v[a]` and `v[b]`. -/
def kp (p a b : Nat) : Form :=
  .ex (.and (sing 0 (a + 1)) (.ex (.and (up 0 (a + 2) (b + 2)) (up (p + 2) 1 0))))

/-- The pair of `v[a]` and `v[b]` is a member of `v[R]`. -/
def inR (R a b : Nat) : Form := .ex (.and (kp 0 (a + 1) (b + 1)) (.mem 0 (R + 1)))

/-- `v[l]` is transitive. -/
def tr (l : Nat) : Form := .all (.imp (.mem 0 (l + 1)) (.all (.imp (.mem 0 1) (.mem 0 (l + 2)))))

end F

section Sat

variable {v : List S}

theorem sat_sing {u a : Nat} {xu xa : S} (hu : v[u]? = some xu) (ha : v[a]? = some xa) :
    SatR (U1 M.toBase) M.mem Eq (F.sing u a) v ↔ IsSing M xu xa := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  refine (SatR_all _ _).trans (forall_congr' fun z => imp_congr Iff.rfl ?_)
  rw [SatR_iff, SatR_mem_at (look_z z v) (look_s z hu), SatR_eq_at (look_z z v) (look_s z ha)]

theorem sat_up {u a b : Nat} {xu xa xb : S} (hu : v[u]? = some xu) (ha : v[a]? = some xa)
    (hb : v[b]? = some xb) : SatR (U1 M.toBase) M.mem Eq (F.up u a b) v ↔ IsUp M xu xa xb := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  refine (SatR_all _ _).trans (forall_congr' fun z => imp_congr Iff.rfl ?_)
  rw [SatR_iff, SatR_mem_at (look_z z v) (look_s z hu), SatR_or, SatR_eq_at (look_z z v) (look_s z ha),
    SatR_eq_at (look_z z v) (look_s z hb)]

theorem sat_kp {p a b : Nat} {xp xa xb : S} (hp : v[p]? = some xp) (ha : v[a]? = some xa)
    (hb : v[b]? = some xb) : SatR (U1 M.toBase) M.mem Eq (F.kp p a b) v ↔ IsKp M xp xa xb :=
  jex_congr fun u _ => and_congr (sat_sing M (look_z u v) (look_s u ha))
    (jex_congr fun w _ => and_congr (sat_up M (look_z w _) (look_s w (look_s u ha)) (look_s w (look_s u hb)))
      (sat_up M (look_s w (look_s u hp)) (look_s w (look_z u v)) (look_z w _)))

theorem sat_inR {R a b : Nat} {xR xa xb : S} (hR : v[R]? = some xR) (ha : v[a]? = some xa)
    (hb : v[b]? = some xb) : SatR (U1 M.toBase) M.mem Eq (F.inR R a b) v ↔ InR M xR xa xb :=
  jex_congr fun p _ => and_congr (sat_kp M (look_z p v) (look_s p ha) (look_s p hb))
    (SatR_mem_at (look_z p v) (look_s p hR))

theorem sat_tr {l : Nat} {xl : S} (hl : v[l]? = some xl) :
    SatR (U1 M.toBase) M.mem Eq (F.tr l) v ↔ Tr M xl :=
  (SatR_all _ _).trans (forall_congr' fun u => imp_congr Iff.rfl
    ((SatR_imp _ _ _).trans (imp_congr (SatR_mem_at (look_z u v) (look_s u hl))
      ((SatR_all _ _).trans (forall_congr' fun w => imp_congr Iff.rfl
        ((SatR_imp _ _ _).trans (imp_congr (SatR_mem_at (look_z w _) (look_s w (look_z u v)))
          (SatR_mem_at (look_z w _) (look_s w (look_s u hl))))))))))

end Sat

/-! ## Existence and injectivity -/

theorem IsSing.iff {u a : S} (h : IsSing M u a) (hu : U1 M.toBase u) (z : S) : M.mem z u ↔ z = a ∧ U1 M.toBase z :=
  ⟨fun hz => ⟨(h z (hu.trans hz)).1 hz, hu.trans hz⟩, fun ⟨e, hz⟩ => (h z hz).2 e⟩

theorem IsUp.iff {u a b : S} (h : IsUp M u a b) (hu : U1 M.toBase u) (z : S) :
    M.mem z u ↔ J (z = a ∨ z = b) ∧ U1 M.toBase z :=
  ⟨fun hz => ⟨(h z (hu.trans hz)).1 hz, hu.trans hz⟩, fun ⟨e, hz⟩ => (h z hz).2 e⟩

theorem exists_sing {a : S} (ha : U1 M.toBase a) : ∃ u, U1 M.toBase u ∧ IsSing M u a := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  obtain ⟨u, hu⟩ := M.sep' (.eq 0 1) [a] (all_cons ha all_nil)
  have h1 : ∀ z, M.mem z u ↔ U1 M.toBase z ∧ z = a := fun z =>
    (hu z).trans (and_congr Iff.rfl (SatR_eq_at rfl rfl))
  refine ⟨u, ?_, fun z hz => ⟨fun h => ((h1 z).1 h).2, fun e => (h1 z).2 ⟨hz, e⟩⟩⟩
  jobtain ⟨b, hb⟩ := ha
  exact U1.of_sub fun z hz => ((h1 z).1 hz).2 ▸ hb

theorem exists_up {a b : S} (ha : U1 M.toBase a) (hb : U1 M.toBase b) :
    ∃ u, U1 M.toBase u ∧ IsUp M u a b := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  obtain ⟨u, hu⟩ := M.sep' (.or (.eq 0 1) (.eq 0 2)) [a, b] (all_cons ha (all_cons hb all_nil))
  have h1 : ∀ z, M.mem z u ↔ U1 M.toBase z ∧ J (z = a ∨ z = b) := fun z =>
    (hu z).trans (and_congr Iff.rfl ((SatR_or _ _ _).trans
      (J_congr (or_congr (SatR_eq_at rfl rfl) (SatR_eq_at rfl rfl)))))
  refine ⟨u, ?_, fun z hz => ⟨fun h => ((h1 z).1 h).2, fun e => (h1 z).2 ⟨hz, e⟩⟩⟩
  jobtain ⟨b1, hb1⟩ := ha
  jobtain ⟨b2, hb2⟩ := hb
  refine U1.of_sub (b := M.sup2 b1 b2) fun z hz => ?_
  jcases ((h1 z).1 hz).2 with e | e
  · exact e ▸ M.sup2_l _ _ _ hb1
  · exact e ▸ M.sup2_r _ _ _ hb2

theorem exists_kp {a b : S} (ha : U1 M.toBase a) (hb : U1 M.toBase b) :
    ∃ p, U1 M.toBase p ∧ IsKp M p a b := by
  obtain ⟨u, hu, hs⟩ := exists_sing M ha
  obtain ⟨w, hw, hp⟩ := exists_up M ha hb
  obtain ⟨p, hp', hpp⟩ := exists_up M hu hw
  exact ⟨p, hp', ret ⟨u, hu, hs, ret ⟨w, hw, hp, hpp⟩⟩⟩

/-- **The ordered pair is injective.** -/
theorem kp_inj {p a b a' b' : S} (ha : U1 M.toBase a) (hb : U1 M.toBase b)
    (ha' : U1 M.toBase a') (hb' : U1 M.toBase b') (h : IsKp M p a b) (h' : IsKp M p a' b') :
    a = a' ∧ b = b' := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  jobtain ⟨u, hu, hs, h⟩ := h
  jobtain ⟨w, hw, hup, hpp⟩ := h
  jobtain ⟨u', hu', hs', h'⟩ := h'
  jobtain ⟨w', hw', hup', hpp'⟩ := h'
  -- the members
  have au : M.mem a u := (hs a ha).2 rfl
  have aw : M.mem a w := (hup a ha).2 (ret (Or.inl rfl))
  have bw : M.mem b w := (hup b hb).2 (ret (Or.inr rfl))
  have au' : M.mem a' u' := (hs' a' ha').2 rfl
  have aw' : M.mem a' w' := (hup' a' ha').2 (ret (Or.inl rfl))
  have bw' : M.mem b' w' := (hup' b' hb').2 (ret (Or.inr rfl))
  have up : M.mem u p := (hpp u hu).2 (ret (Or.inl rfl))
  have wp : M.mem w p := (hpp w hw).2 (ret (Or.inr rfl))
  have wp' : M.mem w' p := (hpp' w' hw').2 (ret (Or.inr rfl))
  have e1 : a = a' := by
    jcases (hpp' u hu).1 up with e | e
    · subst e
      exact ((hs a' ha').1 au').symm
    · subst e
      exact ((hs a' ha').1 aw').symm
  subst e1
  refine ⟨rfl, ?_⟩
  jcases (hpp' w hw).1 wp with e | e
  · -- `w` is the singleton of `a`
    subst e
    have eb : b = a := (hs' b hb).1 bw
    jcases (hpp w' hw').1 wp' with e | e
    · subst e
      exact eb.trans ((hs b' hb').1 bw').symm
    · subst e
      exact eb.trans ((hs' b' hb').1 bw').symm
  · subst e
    jcases (hup b' hb').1 bw' with e | e
    · -- `b' = a`
      jcases (hup' b hb).1 bw with e2 | e2
      · exact e2.trans e.symm
      · exact e2
    · exact e.symm

/-- The ordered pair of two sets of a stage lies two stages higher. -/
theorem kp_inSt {p a b : S} {b0 : B} (hp : U1 M.toBase p) (h : IsKp M p a b) (ha : M.inSt b0 a)
    (hb : M.inSt b0 b) : M.inSt (M.nxt (M.nxt b0)) p := by
  jobtain ⟨u, hu, hs, h⟩ := h
  jobtain ⟨w, hw, hup, hpp⟩ := h
  refine M.pow _ p fun z hz => ?_
  jcases ((hpp.iff M hp z).1 hz).1 with e | e
  · subst e
    exact M.pow _ z fun y hy => ((hs.iff M hu y).1 hy).1 ▸ ha
  · subst e
    refine M.pow _ z fun y hy => ?_
    jcases ((hup.iff M hw y).1 hy).1 with e | e
    · exact e ▸ ha
    · exact e ▸ hb

end Constructive
