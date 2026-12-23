/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Order
import Constructible.Modal.Order
import Constructible.Modal.Instances

/-!
# A universe of constructible sets relative to a modality

`Univ V S` is the structure over which the general statements are made: sets `S` with membership, stages `V`, and
names with their order. All statements are relative to `[Truth]`. `UnivC` adds unique choice for `S` and `V` and
the choice operator `eps`.

* `Univ.classic em o : Univ W (L o)`, `UnivC.classic em uc o`: **the classical universe**
  `Constructible.Hierarchy.L o`, over `J P := P`. The classical definitions are the general ones at this model, by
  unfolding; the tactic `recover` states a general theorem at the model in the classical form.
* `Univ.values o : Univ (Val W) (U o)`, `UnivC.values o`: the universe of values `Constructible.Modal.U o`, over any `Truth`
  with `HasUC`; so also over `J P := (P → A) → A`, without a hypothesis.

A theorem over `Constructible.Modal.U o` alone does not give the classical one by instantiation: at `J P := P` the type
`Constructible.Modal.L o` is a quotient by a relation defined with `Truth.fix`, and `Constructible.Hierarchy.L o` is
a quotient by a relation defined with `WellFounded.fix`. This is the reason for the structure.

* `Rel.SatR`: satisfaction relative to the modality, for the formulas `Constructible.Hierarchy.Form`; `Rel.satR_classic`,
  `Rel.satR_toModal`: it is the classical one at `J P := P`, and the one of `Constructible.Modal.Formula` along the
  bijection `Rel.toModal` of the two types of formulas.
-/

set_option linter.concreteInstances false

universe u v

open Truth

namespace Constructible

/-- `recover e` closes the goal by `e`, whose type agrees with the goal by unfolding; the check is left to the
kernel, since the unifier does not unfold recursive definitions at variables. -/
elab "recover " t:term : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let e ← Lean.instantiateMVars (← Lean.Elab.Term.elabTermAndSynthesize t none)
    if e.hasExprMVar then throwError "recover: unresolved arguments in {e}"
    g.assign (← Lean.Meta.mkExpectedTypeHint e (← g.getType))
  Lean.Elab.Tactic.replaceMainGoal []

/-- `recover em => e`: the same, with the instance `J P := P` from `em`, for which every proposition is closed. -/
macro "recover " em:ident " => " t:term : tactic => `(tactic| recover
  (letI := Truth.classical $em; haveI : ∀ P : Prop, Truth.Closed P := fun _ => ⟨fun h => h⟩; $t))

namespace Rel

open Hierarchy (Form)

/-! ## Satisfaction -/

section Sat

variable [Truth]

/-- Satisfaction relative to the modality. -/
def SatR {α : Type u} (D : α → Prop) (m e : α → α → Prop) : Form → List α → Prop
  | .mem i j, v => J (∃ x y, v[i]? = some x ∧ v[j]? = some y ∧ m x y)
  | .eq i j, v => J (∃ x y, v[i]? = some x ∧ v[j]? = some y ∧ e x y)
  | .neg φ, v => SatR D m e φ v → J False
  | .and φ ψ, v => SatR D m e φ v ∧ SatR D m e ψ v
  | .ex φ, v => J (∃ x, D x ∧ SatR D m e φ (x :: v))

instance SatR.closed {α : Type u} (D : α → Prop) (m e : α → α → Prop) (φ : Form) (v : List α) :
    Closed (SatR D m e φ v) := by
  induction φ generalizing v with
  | mem i j => exact inferInstanceAs (Closed (J _))
  | eq i j => exact inferInstanceAs (Closed (J _))
  | neg φ ih => exact inferInstanceAs (Closed (SatR D m e φ v → J False))
  | and φ ψ ih1 ih2 => exact inferInstanceAs (Closed (SatR D m e φ v ∧ SatR D m e ψ v))
  | ex φ ih => exact inferInstanceAs (Closed (J _))

end Sat

/-- At `J P := P`, satisfaction is the classical one. -/
theorem satR_classic (em : ∀ p : Prop, p ∨ ¬ p) {α : Type u} (D : α → Prop) (m e : α → α → Prop) (φ : Form)
    (v : List α) : @SatR (Truth.classical em) α D m e φ v ↔ Hierarchy.SatR D m e φ v := by
  recover Iff.refl (Hierarchy.SatR D m e φ v)

/-- The formula as a formula of `Constructible.Modal.Formula`. -/
def toModal : Form → Modal.Form
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .neg φ => .neg (toModal φ)
  | .and φ ψ => .and (toModal φ) (toModal ψ)
  | .ex φ => .ex (toModal φ)

/-- The inverse of `toModal`. -/
def ofModal : Modal.Form → Form
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .neg φ => .neg (ofModal φ)
  | .and φ ψ => .and (ofModal φ) (ofModal ψ)
  | .ex φ => .ex (ofModal φ)

theorem toModal_ofModal (φ : Modal.Form) : toModal (ofModal φ) = φ := by
  induction φ with
  | mem i j => rfl
  | eq i j => rfl
  | neg φ ih => simp only [ofModal, toModal, ih]
  | and φ ψ ih₁ ih₂ => simp only [ofModal, toModal, ih₁, ih₂]
  | ex φ ih => simp only [ofModal, toModal, ih]

theorem toModal_enc (φ : Form) : (toModal φ).enc = φ.enc := by
  induction φ with
  | mem i j => rfl
  | eq i j => rfl
  | neg φ ih => simp only [toModal, Modal.Form.enc, Form.enc, ih]
  | and φ ψ ih₁ ih₂ => simp only [toModal, Modal.Form.enc, Form.enc, ih₁, ih₂]
  | ex φ ih => simp only [toModal, Modal.Form.enc, Form.enc, ih]

theorem toModal_inj {φ ψ : Form} (h : toModal φ = toModal ψ) : φ = ψ :=
  Form.enc_inj (by rw [← toModal_enc, ← toModal_enc, h])

section Sat

variable [Truth]

theorem satR_toModal {α : Type u} {D : α → Prop} {m e : α → α → Prop} (φ : Form) :
    ∀ v : List α, Modal.SatR D m e (toModal φ) v ↔ SatR D m e φ v := by
  induction φ with
  | mem i j => exact fun v => Iff.rfl
  | eq i j => exact fun v => Iff.rfl
  | neg φ ih => exact fun v => imp_congr (ih v) Iff.rfl
  | and φ ψ ih₁ ih₂ => exact fun v => and_congr (ih₁ v) (ih₂ v)
  | ex φ ih => exact fun v => J_congr (exists_congr fun x => and_congr Iff.rfl (ih (x :: v)))

/-- **Transfer of satisfaction along a map** (`Modal.SatR_map`). -/
theorem SatR_map {α : Type u} {β : Type v} {D Q : α → Prop} {m e : α → α → Prop}
    {D' : β → Prop} {m' e' : β → β → Prop} (f : α → β)
    (hDQ : ∀ x, D x → Q x)
    (hD : ∀ x, D x → D' (f x)) (hD' : ∀ y, D' y → J (∃ x, D x ∧ f x = y))
    (hm : ∀ x y, Q x → Q y → (m x y ↔ m' (f x) (f y)))
    (he : ∀ x y, Q x → Q y → (e x y ↔ e' (f x) (f y))) (φ : Form) (v : List α) (hv : ∀ x ∈ v, Q x) :
    SatR D m e φ v ↔ SatR D' m' e' φ (v.map f) :=
  (satR_toModal φ v).symm.trans ((Modal.SatR_map f hDQ hD hD' hm he (toModal φ) v hv).trans (satR_toModal φ _))

/-- **Congruence of satisfaction** in the relations (`Modal.SatR_congr`). -/
theorem SatR_congr {α : Type u} {D Q : α → Prop} {m e m' e' : α → α → Prop}
    (hDQ : ∀ x, D x → Q x)
    (hm : ∀ x y, Q x → Q y → (m x y ↔ m' x y))
    (he : ∀ x y, Q x → Q y → (e x y ↔ e' x y)) (φ : Form) (v : List α) (hv : ∀ x ∈ v, Q x) :
    SatR D m e φ v ↔ SatR D m' e' φ v :=
  (satR_toModal φ v).symm.trans ((Modal.SatR_congr hDQ hm he (toModal φ) v hv).trans (satR_toModal φ _))

/-- A list of elements that are in `X` under the modality is, under the modality, a list of elements of `X`. -/
theorem list_J {α : Type u} {X : α → Prop} : ∀ v : List α, (∀ y ∈ v, J (X y)) → J (∀ y ∈ v, X y)
  | [], _ => ret fun _ hy => nomatch hy
  | a :: v, h =>
    bind (h a List.mem_cons_self) fun ha =>
      map (fun hv y hy => by
        cases hy with
        | head => exact ha
        | tail _ hy => exact hv y hy) (list_J v fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The order of formulas: shortlex on the codes. -/
def formLt (φ ψ : Form) : Prop := Modal.SLex (· < ·) φ.enc ψ.enc

instance (φ ψ : Form) : Closed (formLt φ ψ) := inferInstanceAs (Closed (Modal.SLex _ _ _))

theorem formLt_toModal (φ ψ : Form) : Modal.Form.lt (toModal φ) (toModal ψ) ↔ formLt φ ψ := by
  unfold Modal.Form.lt formLt
  rw [toModal_enc, toModal_enc]

theorem formLt_tri (φ ψ : Form) : J (formLt φ ψ ∨ φ = ψ ∨ formLt ψ φ) := by
  have h := Modal.Form.lt_tri (toModal φ) (toModal ψ)
  rw [formLt_toModal, formLt_toModal] at h
  exact map (Or.imp_right (Or.imp_left toModal_inj)) h

/-! ## Lexicographic orders under maps and replacement -/

theorem lex_map_iff {α : Type u} {β : Type v} (r : α → α → Prop) (r' : β → β → Prop) (f : β → α) :
    ∀ (l l' : List β), (∀ a ∈ l, ∀ b ∈ l', (r (f a) (f b) ↔ r' a b) ∧ (J (f a = f b) ↔ J (a = b))) →
      (Modal.Lex r (l.map f) (l'.map f) ↔ Modal.Lex r' l l') := by
  intro l
  induction l with
  | nil => intro l' _; cases l' <;> exact Iff.rfl
  | cons a as ih =>
    intro l' h
    cases l' with
    | nil => exact Iff.rfl
    | cons b bs =>
      simp only [List.map_cons, Modal.lex_cons_cons]
      have hab := h a List.mem_cons_self b List.mem_cons_self
      have ih' := ih bs (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      constructor
      · intro k
        jcases k with k | ⟨k, k'⟩
        · exact ret (Or.inl (hab.1.1 k))
        · jobtain e := hab.2.1 (ret k)
          exact ret (Or.inr ⟨e, ih'.1 k'⟩)
      · intro k
        jcases k with k | ⟨k, k'⟩
        · exact ret (Or.inl (hab.1.2 k))
        · jobtain e := hab.2.2 (ret k)
          exact ret (Or.inr ⟨e, ih'.2 k'⟩)

theorem slex_map_iff {α : Type u} {β : Type v} (r : α → α → Prop) (r' : β → β → Prop) (f : β → α)
    (l l' : List β) (h : ∀ a ∈ l, ∀ b ∈ l', (r (f a) (f b) ↔ r' a b) ∧ (J (f a = f b) ↔ J (a = b))) :
    Modal.SLex r (l.map f) (l'.map f) ↔ Modal.SLex r' l l' := by
  unfold Modal.SLex
  rw [List.length_map, List.length_map, lex_map_iff r r' f l l' h]

end Sat

end Rel

/-! ## The structure -/

open Hierarchy (Form)

/-- **A universe of constructible sets relative to the modality**: sets `S`, stages `V`, and names of sets. The name
`n` with `IsNode n φ qs` is the name `{z ∈ L_w | L_w ⊨ φ[z, qs]}` at the stage `w = stage n`. -/
structure Univ [Truth] (V S : Type u) where
  /-- The well-order of the stages. -/
  o : Modal.WO V
  /-- Equality of stages is closed. -/
  eqV_closed : ∀ v w : V, Closed (v = w)
  /-- Equality of sets is closed. -/
  eqS_closed : ∀ x y : S, Closed (x = y)
  /-- Membership. -/
  mem : S → S → Prop
  /-- Membership is closed. -/
  mem_closed : ∀ x y, Closed (mem x y)
  /-- Extensionality. -/
  ext : ∀ x y, (∀ z, mem z x ↔ mem z y) → x = y
  /-- Membership is well founded. -/
  mem_wf : Truth.WF mem
  /-- The names. -/
  Name : Type u
  /-- The set of a name. -/
  denote : Name → S
  /-- Every set has a name. -/
  denote_surj : ∀ x, J (∃ n, denote n = x)
  /-- The stage of a name. -/
  stage : Name → V
  /-- `IsNode n φ qs`: the formula of the name `n` is `φ` and its parameters are `qs`. -/
  IsNode : Name → Form → List Name → Prop
  /-- Every name has a formula and parameters. -/
  isNode_exists : ∀ n, ∃ φ qs, IsNode n φ qs
  /-- The parameters of a name have earlier stages. -/
  isNode_lt : ∀ {n φ qs}, IsNode n φ qs → ∀ q ∈ qs, o.lt (stage q) (stage n)
  /-- A formula and parameters of stages below `w` give a name of stage `w`. -/
  isNode_mk : ∀ (w : V) (φ : Form) (qs : List Name), (∀ q ∈ qs, o.lt (stage q) w) →
    J (∃ n, stage n = w ∧ IsNode n φ qs)
  /-- The set of a name is the set defined over its stage. -/
  isNode_mem : ∀ {n φ qs}, IsNode n φ qs → ∀ z, mem z (denote n) ↔ J (∃ m, denote m = z ∧ o.lt (stage m) (stage n)) ∧
    Rel.SatR (fun y => J (∃ m, denote m = y ∧ o.lt (stage m) (stage n))) mem Eq φ (z :: qs.map denote)
  /-- The set defined over a stage by a formula without parameters, as a function. -/
  defineAt : V → Form → S
  /-- `defineAt w φ` has a name of stage `w`. -/
  defineAt_isNode : ∀ w φ, J (∃ n, denote n = defineAt w φ∧ stage n = w ∧ IsNode n φ [])
  /-- The order of names. -/
  nameLt : Name → Name → Prop
  /-- It is closed. -/
  nameLt_closed : ∀ n m, Closed (nameLt n m)
  /-- It is well founded. -/
  nameLt_wf : Truth.WF nameLt
  /-- It is transitive. -/
  nameLt_trans : ∀ {n m k}, nameLt n m → nameLt m k → nameLt n k
  /-- It is trichotomous. -/
  nameLt_tri : ∀ n m, J (nameLt n m ∨ n = m ∨ nameLt m n)
  /-- It compares the stages, then the formulas, then the parameters in the shortlex order. -/
  nameLt_iff : ∀ {n φ qs m ψ rs}, IsNode n φ qs → IsNode m ψ rs → (nameLt n m ↔ J (o.lt (stage n) (stage m) ∨
    (stage n = stage m ∧ J (Rel.formLt φ ψ ∨ (φ = ψ ∧ Modal.SLex nameLt qs rs)))))

namespace Univ

section

variable [Truth] {V S : Type u} (M : Univ V S)

instance (v w : V) : Closed (M.o.lt v w) := M.o.lt_closed v w
instance (x y : S) : Closed (M.mem x y) := M.mem_closed x y
instance (n m : M.Name) : Closed (M.nameLt n m) := M.nameLt_closed n m

/-- `L_w`: the sets with a name of stage below `w`. -/
def stageLt (w : V) (x : S) : Prop := J (∃ n, M.denote n = x ∧ M.o.lt (M.stage n) w)

instance (w : V) (x : S) : Closed (M.stageLt w x) := inferInstanceAs (Closed (J _))

/-- Satisfaction in `L_w`. -/
abbrev Sat (w : V) (φ : Form) (a : List S) : Prop := Rel.SatR (M.stageLt w) M.mem Eq φ a

/-- `n` is the least name of the set `x`. -/
def IsLeastName (x : S) (n : M.Name) : Prop := M.denote n = x ∧ ∀ m, M.denote m = x → M.nameLt m n → J False

/-- The order of the sets: by least names. -/
def lt (x y : S) : Prop := J (∃ n m, M.IsLeastName x n ∧ M.IsLeastName y m ∧ M.nameLt n m)

instance (x y : S) : Closed (M.lt x y) := inferInstanceAs (Closed (J _))

theorem exists_leastName (x : S) : J (∃ n, M.IsLeastName x n) :=
  have := M.eqS_closed
  Modal.exists_min _ M.nameLt_wf (fun n => M.denote n = x) (M.denote_surj x)

theorem leastName_unique {x : S} {n n' : M.Name} (h : M.IsLeastName x n) (h' : M.IsLeastName x n') :
    J (n = n') := by
  jcases M.nameLt_tri n n' with hl | he | hl
  · exact absurd' (h'.2 n h.1 hl)
  · exact ret he
  · exact absurd' (h.2 n' h'.1 hl)

/-- A member of the set of a name has a name of an earlier stage. -/
theorem mem_stage {x : S} {n : M.Name} (h : M.mem x (M.denote n)) : M.stageLt (M.stage n) x := by
  obtain ⟨φ, qs, hn⟩ := M.isNode_exists n
  exact ((M.isNode_mem hn x).1 h).1

/-- **The stages are transitive.** -/
theorem trans_stage {w : V} {x y : S} (hy : M.stageLt w y) (h : M.mem x y) : M.stageLt w x := by
  jobtain ⟨n, rfl, hn⟩ := hy
  jobtain ⟨m, rfl, hm⟩ := M.mem_stage h
  exact ret ⟨m, rfl, M.o.trans hm hn⟩

/-- The stages are increasing. -/
theorem stageLt_mono {v w : V} (hvw : M.o.le v w) {x : S} (h : M.stageLt v x) : M.stageLt w x := by
  jobtain ⟨n, rfl, hn⟩ := h
  exact ret ⟨n, rfl, M.o.lt_of_lt_of_le hn hvw⟩

/-- The members of a set defined over a stage by a formula without parameters. -/
theorem mem_defineAt (w : V) (φ : Form) (z : S) : M.mem z (M.defineAt w φ) ↔ M.stageLt w z ∧ M.Sat w φ [z] := by
  jobtain ⟨n, hn, rfl, h⟩ := M.defineAt_isNode w φ
  rw [← hn]
  exact M.isNode_mem h z

theorem defineAt_stage {v w : V} (h : M.o.lt v w) (φ : Form) : M.stageLt w (M.defineAt v φ) := by
  jobtain ⟨n, hn, rfl, _⟩ := M.defineAt_isNode v φ
  exact ret ⟨n, hn, h⟩

theorem mem_irrefl (x : S) : M.mem x x → J False :=
  M.mem_wf.induction (C := fun x => M.mem x x → J False) x fun x ih h => ih x h h

end

/-! ### The classical universe -/

section Classic

variable (em : ∀ p : Prop, p ∨ ¬ p) {W : Type u} (o : Hierarchy.WO W)

/-- The well-order of the stages over `J P := P`. -/
abbrev woClassic : @Modal.WO (classical em) W :=
  letI := classical em
  { lt := o.lt
    lt_closed := fun _ _ => ⟨id⟩
    wf := ⟨fun x => Truth.Acc.of_acc (o.wf.apply x)⟩
    trans := o.trans
    tri := o.tri }

/-- Satisfaction of names is satisfaction of their sets. -/
theorem satR_names (w : W) (φ : Form) (env : List (Hierarchy.WName o)) :
    Hierarchy.SatR (Hierarchy.Name.D o w) (Hierarchy.Name.mem o) (Hierarchy.Name.eqv o) φ (env.map Subtype.val) ↔
      Hierarchy.SatR (Hierarchy.L.stageLt o w) (Hierarchy.L.mem o) Eq φ (env.map (Hierarchy.L.mk o)) := by
  have s1 := Hierarchy.SatR_map (α := Hierarchy.WName o) (D := fun n => o.lt n.1.stage w) (Q := fun _ => True)
    (m := fun a b => Hierarchy.Name.mem o a.1 b.1) (e := fun a b => Hierarchy.Name.eqv o a.1 b.1)
    (D' := Hierarchy.Name.D o w) (m' := Hierarchy.Name.mem o) (e' := Hierarchy.Name.eqv o) Subtype.val
    (fun _ _ => trivial) (fun x hx => ⟨x.2, hx⟩) (fun y hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) φ env (fun _ _ => trivial)
  have s2 := Hierarchy.SatR_map (α := Hierarchy.WName o) (D := fun n => o.lt n.1.stage w) (Q := fun _ => True)
    (m := fun a b => Hierarchy.Name.mem o a.1 b.1) (e := fun a b => Hierarchy.Name.eqv o a.1 b.1)
    (D' := Hierarchy.L.stageLt o w) (m' := Hierarchy.L.mem o) (e' := Eq) (Hierarchy.L.mk o)
    (fun _ _ => trivial) (fun x hx => ⟨x, rfl, hx⟩) (fun _ ⟨n, hn, hs⟩ => ⟨n, hs, hn⟩)
    (fun _ _ _ _ => Iff.rfl) (fun a b _ _ => (Hierarchy.L.mk_eq_mk o a b).symm) φ env (fun _ _ => trivial)
  exact s1.symm.trans s2

/-- **The members of the set of a name.** -/
theorem mem_name (w : W) (φ : Form) (qs : List (Hierarchy.WName o))
    (hwf : Hierarchy.Name.WF o (Hierarchy.Name.node w φ (qs.map Subtype.val))) (z : Hierarchy.L o) :
    Hierarchy.L.mem o z (Hierarchy.L.mk o ⟨_, hwf⟩) ↔ Hierarchy.L.stageLt o w z ∧
      Hierarchy.SatR (Hierarchy.L.stageLt o w) (Hierarchy.L.mem o) Eq φ (z :: qs.map (Hierarchy.L.mk o)) := by
  obtain ⟨k, rfl⟩ := Hierarchy.L.mk_surj o z
  rw [Hierarchy.L.mem_mk, Hierarchy.Name.mem_node o hwf]
  constructor
  · rintro ⟨y, hy, hky, hs⟩
    have e : Hierarchy.L.mk o k = Hierarchy.L.mk o ⟨y, hy.1⟩ := (Hierarchy.L.mk_eq_mk o k ⟨y, hy.1⟩).2 hky
    rw [e]
    exact ⟨⟨⟨y, hy.1⟩, rfl, hy.2⟩, (satR_names o w φ (⟨y, hy.1⟩ :: qs)).1 hs⟩
  · rintro ⟨⟨y, hy, hlt⟩, h2⟩
    rw [← hy] at h2
    exact ⟨y.1, ⟨y.2, hlt⟩, (Hierarchy.L.mk_eq_mk o k y).1 hy.symm, (satR_names o w φ (y :: qs)).2 h2⟩

/-- A list of well-formed names, from the names. -/
theorem exists_wnames (ps : List (Hierarchy.Name W)) (h : ∀ p ∈ ps, Hierarchy.Name.WF o p) :
    ∃ qs : List (Hierarchy.WName o), qs.map Subtype.val = ps := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    obtain ⟨qs, hq⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨⟨p, h p List.mem_cons_self⟩ :: qs, by simp [hq]⟩

/-- The name with stage `w`, a given formula and well-formed parameters of stages below `w` is well formed. -/
theorem node_wf (w : W) (φ : Form) (qs : List (Hierarchy.WName o)) (h : ∀ q ∈ qs, o.lt q.1.stage w) :
    Hierarchy.Name.WF o (Hierarchy.Name.node w φ (qs.map Subtype.val)) := by
  rw [Hierarchy.Name.WF_node]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ⟨h q hq, q.2⟩

/-- **The classical universe `Constructible.Hierarchy.L o`**, over `J P := P`. -/
def classic : @Univ (classical em) W (Hierarchy.L o) :=
  letI := classical em
  { o := woClassic em o
    eqV_closed := fun _ _ => ⟨id⟩
    eqS_closed := fun _ _ => ⟨id⟩
    mem := Hierarchy.L.mem o
    mem_closed := fun _ _ => ⟨id⟩
    ext := Hierarchy.L.ext o
    mem_wf := ⟨fun x => Truth.Acc.of_acc ((Hierarchy.L.mem_wf o).apply x)⟩
    Name := Hierarchy.WName o
    denote := Hierarchy.L.mk o
    denote_surj :=Hierarchy.L.mk_surj o
    stage := fun n => n.1.stage
    IsNode := fun n φ qs => n.1 = Hierarchy.Name.node n.1.stage φ (qs.map Subtype.val)
    isNode_exists := by
      rintro ⟨⟨w, φ, ps⟩, hwf⟩
      obtain ⟨qs, rfl⟩ := exists_wnames o ps fun p hp => ((Hierarchy.Name.WF_node o).1 hwf p hp).2
      exact ⟨φ, qs, rfl⟩
    isNode_lt := by
      intro n φ qs h q hq
      have hwf := n.2
      rw [h] at hwf
      exact ((Hierarchy.Name.WF_node o).1 hwf q.1 (List.mem_map_of_mem hq)).1
    isNode_mk := fun w φ qs h => ⟨⟨_, node_wf o w φ qs h⟩, rfl, rfl⟩
    isNode_mem := by
      intro n φ qs h z
      have hwf := n.2
      rw [h] at hwf
      have e : Hierarchy.L.mk o n = Hierarchy.L.mk o ⟨_, hwf⟩ := congrArg (Hierarchy.L.mk o) (Subtype.ext h)
      rw [e]
      exact (mem_name o n.1.stage φ qs hwf z).trans
        (and_congr Iff.rfl (Rel.satR_classic em (Hierarchy.L.stageLt o n.1.stage) (Hierarchy.L.mem o) Eq φ _).symm)
    defineAt := fun w φ => Hierarchy.L.mk o ⟨Hierarchy.Name.node w φ (([] : List (Hierarchy.WName o)).map Subtype.val),
      node_wf o w φ [] fun _ h => nomatch h⟩
    defineAt_isNode := fun w φ => ⟨⟨_, node_wf o w φ [] fun _ h => nomatch h⟩, rfl, rfl, rfl⟩
    nameLt := fun n m => Hierarchy.Name.NLt o n.1 m.1
    nameLt_closed := fun _ _ => ⟨id⟩
    nameLt_wf := ⟨fun x => Truth.Acc.of_acc ((Hierarchy.Name.nlt_wf o).apply x)⟩
    nameLt_trans := fun {n m k} => Hierarchy.Name.nlt_trans o n.1 m.1 k.1 n.2 m.2 k.2
    nameLt_tri := fun n m => (Hierarchy.Name.nlt_tri o n.1 m.1 n.2 m.2).imp_right (Or.imp_left Subtype.ext)
    nameLt_iff := by
      intro n φ qs m ψ rs hn hm
      have e : Modal.SLex (Hierarchy.Name.NLt o) (qs.map Subtype.val) (rs.map Subtype.val) ↔
          Modal.SLex (fun a b : Hierarchy.WName o => Hierarchy.Name.NLt o a.1 b.1) qs rs :=
        Rel.slex_map_iff _ _ Subtype.val qs rs fun _ _ _ _ => ⟨Iff.rfl, Subtype.ext_iff.symm⟩
      have k : Hierarchy.Name.NLt o n.1 m.1 ↔ o.lt n.1.stage m.1.stage ∨ (n.1.stage = m.1.stage ∧
          (Hierarchy.Form.lt φ ψ ∨ (φ = ψ ∧ Hierarchy.SLex (Hierarchy.Name.NLt o) (qs.map Subtype.val)
            (rs.map Subtype.val)))) :=
        (Iff.of_eq (congr (congrArg (Hierarchy.Name.NLt o) hn) hm)).trans (Hierarchy.Name.nlt_node o)
      refine k.trans (or_congr Iff.rfl (and_congr Iff.rfl (or_congr ?_ (and_congr Iff.rfl (Iff.trans ?_ e)))))
      · recover Iff.refl (Hierarchy.Form.lt φ ψ)
      · recover Iff.refl (Hierarchy.SLex (Hierarchy.Name.NLt o) (qs.map Subtype.val) (rs.map Subtype.val)) }

end Classic

/-! ### The universe of values -/

section Values

variable [Truth] {W : Type u} (o : Modal.WO W)

/-- A list of well-formed names, from the names. -/
theorem exists_wnames_modal (ps : List (Modal.Name W)) (h : ∀ p ∈ ps, Modal.Name.WF o p) :
    ∃ qs : List (Modal.WName o), qs.map Subtype.val = ps := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    obtain ⟨qs, hq⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨⟨p, h p List.mem_cons_self⟩ :: qs, by simp [hq]⟩

/-- The name with stage `w`, a given formula and well-formed parameters of stages below `w` is well formed. -/
theorem node_wf_modal (w : W) (φ : Modal.Form) (qs : List (Modal.WName o)) (h : ∀ q ∈ qs, o.lt q.1.stage w) :
    Modal.Name.WF o (Modal.Name.node w φ (qs.map Subtype.val)) := by
  rw [Modal.Name.WF_node]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ⟨h q hq, q.2⟩

variable [HasUC.{u}]

/-- **The members of the set of a name**, in the universe of values. -/
theorem mem_name_modal (w : W) (φ : Modal.Form) (qs : List (Modal.WName o))
    (hwf : Modal.Name.WF o (Modal.Name.node w φ (qs.map Subtype.val))) (z : Modal.U o) :
    Modal.U.mem o z (Modal.U.mk o ⟨_, hwf⟩) ↔ Modal.U.stageLt o (Val.of w) z ∧
      Modal.SatR (Modal.U.stageLt o (Val.of w)) (Modal.U.mem o) Eq φ (z :: qs.map (Modal.U.mk o)) := by
  jobtain ⟨k, rfl⟩ := Modal.U.mk_surj o z
  rw [Modal.U.mem_mk, Modal.Name.mem_node o hwf]
  constructor
  · intro h
    jobtain ⟨y, hy, hky, hs⟩ := h
    have e : Modal.U.mk o k = Modal.U.mk o ⟨y, hy.1⟩ := (Modal.U.mk_eq_mk o k ⟨y, hy.1⟩).2 hky
    rw [e]
    exact ⟨ret ⟨⟨y, hy.1⟩, rfl, (o.val_lt _ _).2 hy.2⟩, (Modal.U.satR_transfer o w φ (⟨y, hy.1⟩ :: qs)).1 hs⟩
  · rintro ⟨h1, h2⟩
    jobtain ⟨y, hy, hlt⟩ := h1
    rw [← hy] at h2
    exact ret ⟨y.1, ⟨y.2, (o.val_lt _ _).1 hlt⟩, (Modal.U.mk_eq_mk o k y).1 hy.symm,
      (Modal.U.satR_transfer o w φ (y :: qs)).2 h2⟩

/-- **The universe of values `Constructible.Modal.U o`**, over any `Truth` with unique choice for the values. -/
def values : Univ (HasUC.Val W) (Modal.U o) where
  o := o.val
  eqV_closed _ _ := inferInstance
  eqS_closed _ _ := inferInstance
  mem := Modal.U.mem o
  mem_closed _ _ := inferInstance
  ext := Modal.U.ext o
  mem_wf := Modal.U.mem_wf o
  Name := Modal.WName o
  denote := Modal.U.mk o
  denote_surj :=Modal.U.mk_surj o
  stage n := Val.of n.1.stage
  IsNode n φ qs := n.1 = Modal.Name.node n.1.stage (Rel.toModal φ) (qs.map Subtype.val)
  isNode_exists := by
    rintro ⟨⟨w, φ, ps⟩, hwf⟩
    obtain ⟨qs, rfl⟩ := exists_wnames_modal o ps fun p hp => ((Modal.Name.WF_node o).1 hwf p hp).2
    exact ⟨Rel.ofModal φ, qs, by rw [Rel.toModal_ofModal]; rfl⟩
  isNode_lt := by
    intro n φ qs h q hq
    have hwf := n.2
    rw [h] at hwf
    exact (o.val_lt _ _).2 ((Modal.Name.WF_node o).1 hwf q.1 (List.mem_map_of_mem hq)).1
  isNode_mk := by
    intro w φ qs h
    jobtain ⟨w, rfl⟩ := Val.exists_of w
    exact ret ⟨⟨_, node_wf_modal o w (Rel.toModal φ) qs fun q hq => (o.val_lt _ _).1 (h q hq)⟩, rfl, rfl⟩
  isNode_mem := by
    intro n φ qs h z
    have hwf := n.2
    rw [h] at hwf
    have e : Modal.U.mk o n = Modal.U.mk o ⟨_, hwf⟩ := congrArg (Modal.U.mk o) (Subtype.ext h)
    rw [e]
    exact (mem_name_modal o n.1.stage (Rel.toModal φ) qs hwf z).trans (and_congr Iff.rfl (Rel.satR_toModal φ _))
  defineAt w φ := Modal.U.the o (fun x => ∀ z, Modal.U.mem o z x ↔ Modal.U.stageLt o w z ∧
      Modal.SatR (Modal.U.stageLt o w) (Modal.U.mem o) Eq (Rel.toModal φ) [z])
    (ret (Modal.U.sep o w (Rel.toModal φ) [] fun _ h => nomatch h))
    fun x y hx hy => Modal.U.ext o x y fun z => (hx z).trans (hy z).symm
  defineAt_isNode := by
    intro w φ
    have hs := Modal.U.the_spec o (fun x => ∀ z, Modal.U.mem o z x ↔ Modal.U.stageLt o w z ∧
        Modal.SatR (Modal.U.stageLt o w) (Modal.U.mem o) Eq (Rel.toModal φ) [z])
      (ret (Modal.U.sep o w (Rel.toModal φ) [] fun _ h => nomatch h))
      fun x y hx hy => Modal.U.ext o x y fun z => (hx z).trans (hy z).symm
    jobtain ⟨w, rfl⟩ := Val.exists_of w
    have hwf := node_wf_modal o w (Rel.toModal φ) [] fun _ h => nomatch h
    exact ret ⟨⟨_, hwf⟩, Modal.U.ext o _ _ fun z => (mem_name_modal o w (Rel.toModal φ) [] hwf z).trans (hs z).symm,
      rfl, rfl⟩
  nameLt n m := Modal.Name.NLt o n.1 m.1
  nameLt_closed _ _ := inferInstance
  nameLt_wf := Modal.Name.nlt_wf o
  nameLt_trans {n m k} := Modal.Name.nlt_trans o n.1 m.1 k.1 n.2 m.2 k.2
  nameLt_tri n m := map (Or.imp_right (Or.imp_left Subtype.ext)) (Modal.Name.nlt_tri o n.1 m.1 n.2 m.2)
  nameLt_iff := by
    intro n φ qs m ψ rs hn hm
    have e : Modal.SLex (Modal.Name.NLt o) (qs.map Subtype.val) (rs.map Subtype.val) ↔
        Modal.SLex (fun a b : Modal.WName o => Modal.Name.NLt o a.1 b.1) qs rs :=
      Rel.slex_map_iff _ _ Subtype.val qs rs fun _ _ _ _ => ⟨Iff.rfl, J_congr Subtype.ext_iff.symm⟩
    refine ((Iff.of_eq (congr (congrArg (Modal.Name.NLt o) hn) hm)).trans (Modal.Name.nlt_node o)).trans ?_
    rw [e, Rel.formLt_toModal]
    constructor
    · intro h
      jcases h with h | ⟨h, h'⟩
      · exact ret (Or.inl ((o.val_lt _ _).2 h))
      · exact ret (Or.inr ⟨congrArg Val.of h, map (Or.imp_right (And.imp_left Rel.toModal_inj)) h'⟩)
    · intro h
      jcases h with h | ⟨h, h'⟩
      · exact ret (Or.inl ((o.val_lt _ _).1 h))
      · jobtain h := Val.of_eq.1 h
        exact ret (Or.inr ⟨h, map (Or.imp_right (And.imp_left (congrArg Rel.toModal))) h'⟩)

end Values

end Univ

/-! ## Unique choice and the choice operator -/

/-- **A universe with unique choice** for sets and stages, and with the choice operator. -/
structure UnivC [Truth] (V S : Type u) extends Univ V S where
  /-- Unique choice for the stages. -/
  completeV : Complete V
  /-- Unique choice for the sets. -/
  completeS : Complete S
  /-- The least element of a nonempty closed predicate. -/
  eps : ∀ (P : S → Prop) [∀ x, Closed (P x)], J (∃ x, P x) → S
  /-- It satisfies the predicate. -/
  eps_mem : ∀ (P : S → Prop) [∀ x, Closed (P x)] (h : J (∃ x, P x)), P (eps P h)
  /-- It is the least one. -/
  eps_least : ∀ (P : S → Prop) [∀ x, Closed (P x)] (h : J (∃ x, P x)) (y : S), P y →
    toUniv.lt y (eps P h) → J False

namespace UnivC

/-- **The classical universe with `eps`**, from `em` and `uc`. -/
def classic (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α) {W : Type u}
    (o : Hierarchy.WO W) : @UnivC (classical em) W (Hierarchy.L o) :=
  letI := classical em
  letI := classicalUC em uc
  { Univ.classic em o with
    completeV := inferInstanceAs (Complete (HasUC.Val W))
    completeS := inferInstanceAs (Complete (HasUC.Val (Hierarchy.L o)))
    eps := fun P _ h => Hierarchy.L.eps o em uc P h
    eps_mem := fun P _ h => Hierarchy.L.eps_mem o em uc P h
    eps_least := fun P _ h => Hierarchy.L.eps_least o em uc P h }

/-- **The universe of values with `eps`**, over any `Truth` with unique choice for the values. -/
def values [Truth] [HasUC.{u}] {W : Type u} (o : Modal.WO W) : UnivC (HasUC.Val W) (Modal.U o) :=
  { Univ.values o with
    completeV := inferInstance
    completeS := inferInstance
    eps := fun P _ h => Modal.U.eps o P h
    eps_mem := fun P _ h => Modal.U.eps_mem o P h
    eps_least := fun P _ h => Modal.U.eps_least o P h }

end UnivC

end Constructible
