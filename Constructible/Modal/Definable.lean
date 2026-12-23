/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Modal.Names

/-!
# The definable power set and the stages, relative to a modality

The statements of `Constructible.Definable`, with satisfaction and equality relative to `[Truth]`.

`Def X mem` consists of the closed predicates on `X` that are, in the sense of the modality, in the image of
`(φ, a) ↦ {x | Sat X mem φ (x :: a)}` (Gödel's `Def`). `L.Stage o w` is `L_w`, the sets with a name of stage below `w`, as an
`∈`-structure. The satisfaction relation of names at stage `w` corresponds to satisfaction in
`L_w` (`L.satR_transfer`); hence:

* `L.completionEquivDef`: when `w'` is the successor of `w`, the completion of `L_{w'}` is equivalent to
  `Def L_w`, by the map sending a set to its members in `L_w`; no unique choice is used;
* `L.succEquivDef`: the same for the values of `L_{w'}`, by unique choice relative to the modality (`HasUC`);
* `L.limit_eq_union`: at a limit `w`, `L_w` is the union of the earlier stages.

The least stage satisfies `WO.IsLimit`; `L_w` is empty there, in the sense of the modality.

Counterpart: Gödel, `L_{α+1} = Def(L_α)` and `L_λ = ⋃_{α<λ} L_α` (Devlin, *Constructibility*,
II.1); in Isabelle/ZF (Paulson) `Lset` is defined by the recursion `Lset(i) = ⋃_{j<i} DPow(Lset(j))`.
-/

set_option linter.concreteInstances false

namespace Constructible.Modal

open Truth

variable [Truth]

universe u

/-- **The definable subsets** of an `∈`-structure: the closed predicates that are, in the sense of the
modality, in the image of `(φ, a) ↦ {x | Sat X mem φ (x :: a)}`. -/
def Def (X : Type u) (mem : X → X → Prop) : Type u :=
  {P : X → Prop // (∀ x, Closed (P x)) ∧ J (∃ (φ : Form) (a : List X), P = fun x => Sat X mem φ (x :: a))}

instance {X : Type u} {mem : X → X → Prop} (P Q : Def X mem) : Closed (P = Q) :=
  ⟨fun h => Subtype.ext (funext fun y => propext (
    have := P.2.1 y
    have := Q.2.1 y
    Closed.out (map (fun e => by rw [e]) h)))⟩

variable {W : Type u} (o : WO W)

/-- `w'` is the successor of `w`. -/
def WO.IsSucc (w w' : W) : Prop := o.lt w w' ∧ ∀ v, o.lt v w' → o.le v w

/-- `w` is a limit or the least stage: for every `v < w` there is a stage strictly between `v` and `w`. -/
def WO.IsLimit (w : W) : Prop := ∀ v, o.lt v w → J (∃ v', o.lt v v' ∧ o.lt v' w)

namespace L

/-- `L_w` as an `∈`-structure. -/
abbrev Stage (w : W) : Type u := {x : L o // stageLt o w x}

/-- Membership of `L_w`. -/
def Stage.mem (w : W) (x y : Stage o w) : Prop := L.mem o x.1 y.1

/-- **Transfer of satisfaction**: satisfaction of names at stage `w` is satisfaction in `L_w`. -/
theorem satR_transfer (w : W) (φ : Form) (env : List (WName o))
    (_henv : ∀ n ∈ env, o.lt n.1.stage w) (env' : List (Stage o w))
    (h : env'.map Subtype.val = env.map (mk o)) :
    SatR (Name.D o w) (Name.mem o) (Name.eqv o) φ (env.map Subtype.val) ↔
      Sat (Stage o w) (Stage.mem o w) φ env' := by
  have s1 := SatR_map (α := WName o) (D := fun n => o.lt n.1.stage w) (Q := fun _ => True)
    (m := fun a b => Name.mem o a.1 b.1) (e := fun a b => Name.eqv o a.1 b.1)
    (D' := Name.D o w) (m' := Name.mem o) (e' := Name.eqv o) Subtype.val
    (fun _ _ => trivial) (fun x hx => ⟨x.2, hx⟩) (fun y hy => ret ⟨⟨y, hy.1⟩, hy.2, rfl⟩)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) φ env (fun _ _ => trivial)
  have s2 := SatR_map (α := WName o) (D := fun n => o.lt n.1.stage w) (Q := fun _ => True)
    (m := fun a b => Name.mem o a.1 b.1) (e := fun a b => Name.eqv o a.1 b.1)
    (D' := stageLt o w) (m' := L.mem o) (e' := Eq) (mk o)
    (fun _ _ => trivial) (fun x hx => ret ⟨x, rfl, hx⟩) (fun _ => map fun ⟨n, hn, hs⟩ => ⟨n, hs, hn⟩)
    (fun _ _ _ _ => Iff.rfl) (fun a b _ _ => (mk_eq_mk o a b).symm) φ env (fun _ _ => trivial)
  have s3 := SatR_map (α := Stage o w) (D := fun _ => True) (Q := fun _ => True)
    (m := Stage.mem o w) (e := Eq)
    (D' := stageLt o w) (m' := L.mem o) (e' := Eq) Subtype.val
    (fun _ _ => trivial) (fun x _ => x.2) (fun y hy => ret ⟨⟨y, hy⟩, trivial, rfl⟩)
    (fun _ _ _ _ => Iff.rfl) (fun a b _ _ => Subtype.ext_iff) φ env' (fun _ _ => trivial)
  rw [← s1, s2, Sat, s3, h]

/-- Lifting a list of names of the domain of stage `w` to well-formed names and to `L_w`. -/
theorem lift_list (w : W) (ps : List (Name W)) (hps : ∀ p ∈ ps, Name.D o w p) :
    ∃ (qs : List (WName o)) (a : List (Stage o w)), qs.map Subtype.val = ps ∧
      (∀ q ∈ qs, o.lt q.1.stage w) ∧ a.map Subtype.val = qs.map (mk o) := by
  induction ps with
  | nil => exact ⟨[], [], rfl, fun _ h => (by cases h), rfl⟩
  | cons p ps ih =>
    obtain ⟨qs, a, h1, h2, h3⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    have hp := hps p List.mem_cons_self
    refine ⟨⟨p, hp.1⟩ :: qs, ⟨mk o ⟨p, hp.1⟩, ret ⟨⟨p, hp.1⟩, rfl, hp.2⟩⟩ :: a, ?_, ?_, ?_⟩
    · simp [h1]
    · intro q hq
      cases hq with
      | head => exact hp.2
      | tail _ hq => exact h2 q hq
    · simp [h3]

/-- **Invariance of name satisfaction under equivalence** of the first variable. -/
theorem satR_congr_head (w : W) (φ : Form) (y z : WName o) (hy : o.lt y.1.stage w)
    (hz : o.lt z.1.stage w) (hyz : Name.eqv o y.1 z.1) (qs : List (WName o))
    (hqs : ∀ q ∈ qs, o.lt q.1.stage w) :
    SatR (Name.D o w) (Name.mem o) (Name.eqv o) φ (y.1 :: qs.map Subtype.val) ↔
      SatR (Name.D o w) (Name.mem o) (Name.eqv o) φ (z.1 :: qs.map Subtype.val) := by
  obtain ⟨a, ha⟩ : ∃ a : List (Stage o w), a.map Subtype.val = qs.map (mk o) := by
    clear hy hz hyz
    induction qs with
    | nil => exact ⟨[], rfl⟩
    | cons q qs ih =>
      obtain ⟨a, ha⟩ := ih (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq'))
      exact ⟨⟨mk o q, ret ⟨q, rfl, hqs q List.mem_cons_self⟩⟩ :: a, by simp [ha]⟩
  have hyz' : mk o y = mk o z := (mk_eq_mk o y z).2 hyz
  have e1 := satR_transfer o w φ (y :: qs) (by
      intro n hn
      cases hn with
      | head => exact hy
      | tail _ hn => exact hqs n hn) (⟨mk o y, ret ⟨y, rfl, hy⟩⟩ :: a) (by simp [ha])
  have e2 := satR_transfer o w φ (z :: qs) (by
      intro n hn
      cases hn with
      | head => exact hz
      | tail _ hn => exact hqs n hn) (⟨mk o y, ret ⟨z, hyz'.symm, hz⟩⟩ :: a) (by simp [ha, hyz'])
  simp only [List.map_cons] at e1 e2
  rw [e1, e2]

/-- The members in `L_w` of a set of `L_{w'}`, for `w'` the successor of `w`, form a definable
subset of `L_w`. -/
theorem members_def {w w' : W} (hs : o.IsSucc w w') (x : Stage o w') :
    J (∃ (φ : Form) (a : List (Stage o w)),
      (fun y : Stage o w => L.mem o y.1 x.1) = fun y => Sat (Stage o w) (Stage.mem o w) φ (y :: a)) := by
  jobtain ⟨n, hn, hlt⟩ := x.2
  jcases hs.2 _ hlt with hlt' | heq
  · -- `x` lies in `L_w`: the formula `v₀ ∈ v₁` with parameter `x`.
    refine ret ⟨.mem 0 1, [⟨x.1, ret ⟨n, hn, hlt'⟩⟩], ?_⟩
    funext y
    apply propext
    simp only [Sat, SatR]
    constructor
    · intro h; exact ret ⟨y, ⟨x.1, ret ⟨n, hn, hlt'⟩⟩, rfl, rfl, h⟩
    · intro h; jobtain ⟨a, b, ha, hb, h⟩ := h
      simp at ha hb
      subst ha hb
      exact h
  · -- `x` has a name `node w φ ps`.
    obtain ⟨m, hm⟩ := n
    cases m with
    | node v φ ps =>
      simp only [Name.stage] at heq
      subst heq
      have hps : ∀ p ∈ ps, Name.D o v p := fun p hp =>
        ⟨((Name.WF_node o).1 hm p hp).2, ((Name.WF_node o).1 hm p hp).1⟩
      obtain ⟨qs, a, h1, h2, h3⟩ := lift_list o v ps hps
      refine ret ⟨φ, a, ?_⟩
      funext y
      apply propext
      jobtain ⟨k, hk, hklt⟩ := y.2
      rw [← hn]
      have ey : y = ⟨mk o k, ret ⟨k, rfl, hklt⟩⟩ := Subtype.ext hk.symm
      subst ey
      have tr := satR_transfer o v φ (k :: qs) (by
        intro q hq
        cases hq with
        | head => exact hklt
        | tail _ hq => exact h2 q hq) (⟨mk o k, ret ⟨k, rfl, hklt⟩⟩ :: a) (by simp [h3])
      simp only [List.map_cons, h1] at tr
      rw [← tr]
      change Name.mem o k.1 (Name.node v φ ps) ↔ _
      rw [Name.mem_node o hm]
      constructor
      · intro h; jobtain ⟨z, hz, hkz, hsz⟩ := h
        have := satR_congr_head o v φ k ⟨z, hz.1⟩ hklt hz.2 hkz qs h2
        rw [h1] at this
        exact this.2 hsz
      · intro hsk
        exact ret ⟨k.1, ⟨k.2, hklt⟩, Name.eqv_refl o k.1 k.2, hsk⟩

/-- The map `L_{w'} → Def L_w`, `x ↦ {y ∈ L_w | y ∈ x}`. -/
def toDef {w w' : W} (hs : o.IsSucc w w') (x : Stage o w') : Def (Stage o w) (Stage.mem o w) :=
  ⟨fun y => L.mem o y.1 x.1, fun _ => inferInstance, members_def o hs x⟩

theorem toDef_injective {w w' : W} (hs : o.IsSucc w w') (x x' : Stage o w')
    (h : toDef o hs x = toDef o hs x') : x = x' := by
  apply Subtype.ext
  apply ext
  intro z
  have hP := congrArg Subtype.val h
  simp only [toDef] at hP
  constructor
  · intro hz
    jobtain ⟨n, hn, _⟩ := x.2
    have zw : stageLt o w z := by
      jobtain ⟨m, hm, hlt⟩ := x.2
      rw [← hm] at hz
      jobtain ⟨k, hk, hklt⟩ := mem_stage o z m hz
      exact ret ⟨k, hk, o.lt_of_lt_of_le hklt (hs.2 _ hlt)⟩
    have := congrFun hP ⟨z, zw⟩
    exact this ▸ hz
  · intro hz
    have zw : stageLt o w z := by
      jobtain ⟨m, hm, hlt⟩ := x'.2
      rw [← hm] at hz
      jobtain ⟨k, hk, hklt⟩ := mem_stage o z m hz
      exact ret ⟨k, hk, o.lt_of_lt_of_le hklt (hs.2 _ hlt)⟩
    have := congrFun hP ⟨z, zw⟩
    exact this ▸ hz

/-- Every definable subset of `L_w` is the set of members of a set of `L_{w'}`. -/
theorem toDef_surj {w w' : W} (hs : o.IsSucc w w') (P : Def (Stage o w) (Stage.mem o w)) :
    J (∃ x, toDef o hs x = P) := by
  obtain ⟨P, hP, h⟩ := P
  jobtain ⟨φ, a, rfl⟩ := h
  -- names of the parameters
  have : J (∃ qs : List (WName o), (∀ q ∈ qs, o.lt q.1.stage w) ∧
      a.map Subtype.val = qs.map (mk o)) := by
    clear h hP
    induction a with
    | nil => exact ret ⟨[], fun _ h => (by cases h), rfl⟩
    | cons b a ih =>
      jobtain ⟨qs, h1, h2⟩ := ih
      jobtain ⟨n, hn, hlt⟩ := b.2
      refine ret ⟨n :: qs, ?_, by simp [h2, hn]⟩
      intro q hq
      cases hq with
      | head => exact hlt
      | tail _ hq => exact h1 q hq
  jobtain ⟨qs, h1, h2⟩ := this
  have hwf : Name.WF o (Name.node w φ (qs.map Subtype.val)) := by
    rw [Name.WF_node]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨h1 q hq, q.2⟩
  let n : WName o := ⟨_, hwf⟩
  refine ret ⟨⟨mk o n, ret ⟨n, rfl, hs.1⟩⟩, ?_⟩
  apply Subtype.ext
  funext y
  apply propext
  change L.mem o y.1 (mk o n) ↔ Sat (Stage o w) (Stage.mem o w) φ (y :: a)
  jobtain ⟨k, hk, hklt⟩ := y.2
  have ey : y = ⟨mk o k, ret ⟨k, rfl, hklt⟩⟩ := Subtype.ext hk.symm
  subst ey
  have tr := satR_transfer o w φ (k :: qs) (by
    intro q hq
    cases hq with
    | head => exact hklt
    | tail _ hq => exact h1 q hq) (⟨mk o k, ret ⟨k, rfl, hklt⟩⟩ :: a) (by simp [h2])
  simp only [List.map_cons] at tr
  change Name.mem o k.1 (Name.node w φ (qs.map Subtype.val)) ↔
    Sat (Stage o w) (Stage.mem o w) φ (⟨mk o k, ret ⟨k, rfl, hklt⟩⟩ :: a)
  rw [← tr, Name.mem_node o hwf]
  constructor
  · intro h; jobtain ⟨z, hz, hkz, hsz⟩ := h
    exact (satR_congr_head o w φ k ⟨z, hz.1⟩ hklt hz.2 hkz qs h1).2 hsz
  · intro hsk
    exact ret ⟨k.1, ⟨k.2, hklt⟩, Name.eqv_refl o k.1 k.2, hsk⟩

/-- The definable subset given by an element of the completion of `L_{w'}`. -/
def toDefC {w w' : W} (hs : o.IsSucc w w') (S : Completion (Stage o w')) : Def (Stage o w) (Stage.mem o w) :=
  ⟨fun y => ∀ x, S.1 x → L.mem o y.1 x.1, fun _ => inferInstance, by
    jobtain ⟨x, hx⟩ := S.2.2.1
    have e : (fun y : Stage o w => ∀ x, S.1 x → L.mem o y.1 x.1) = fun y => L.mem o y.1 x.1 := by
      funext y
      apply propext
      constructor
      · exact fun h => h x hx
      · intro h x' hx'
        jobtain rfl := S.2.2.2 x x' hx hx'
        exact h
    rw [e]
    exact members_def o hs x⟩

theorem toDefC_eq {w w' : W} (hs : o.IsSucc w w') (S : Completion (Stage o w')) {x : Stage o w'} (hx : S.1 x) :
    toDefC o hs S = toDef o hs x := by
  apply Subtype.ext
  funext y
  apply propext
  constructor
  · exact fun h => h x hx
  · intro h x' hx'
    jobtain rfl := S.2.2.2 x x' hx hx'
    exact h

/-- **`L_{w+1} ≃ Def L_w`**, for the completion of `L_{w+1}`. No unique choice is used. -/
def completionEquivDef {w w' : W} (hs : o.IsSucc w w') :
    Completion (Stage o w') ≃ Def (Stage o w) (Stage.mem o w) where
  toFun := toDefC o hs
  invFun P := ⟨fun x => toDef o hs x = P, fun _ => inferInstance, toDef_surj o hs P,
    fun x y hx hy => ret (toDef_injective o hs x y (hx.trans hy.symm))⟩
  left_inv S := by
    apply Subtype.ext
    funext x
    apply propext
    constructor
    · intro h
      have := S.2.1 x
      jobtain ⟨x', hx'⟩ := S.2.2.1
      exact toDef_injective o hs x x' (h.trans (toDefC_eq o hs S hx')) ▸ hx'
    · exact fun h => (toDefC_eq o hs S h).symm
  right_inv P := by
    jobtain ⟨x, hx⟩ := toDef_surj o hs P
    exact (toDefC_eq o hs _ hx).trans hx

/-- **`L_{w+1} ≃ Def L_w`** for the values of `L_{w+1}`, by unique choice relative to the modality.
Counterpart: Gödel's `L_{α+1} = Def(L_α)`. -/
def succEquivDef [HasUC.{u}] {w w' : W} (hs : o.IsSucc w w') :
    HasUC.Val (Stage o w') ≃ Def (Stage o w) (Stage.mem o w) :=
  (HasUC.cut _).trans (completionEquivDef o hs)

/-- **At a limit, `L_w` is the union of the earlier stages.** -/
theorem limit_eq_union {w : W} (hl : o.IsLimit w) (x : L o) :
    stageLt o w x ↔ J (∃ v, o.lt v w ∧ stageLt o v x) := by
  constructor
  · intro h; jobtain ⟨n, hn, hlt⟩ := h
    jobtain ⟨v, h1, h2⟩ := hl _ hlt
    exact ret ⟨v, h2, ret ⟨n, hn, h1⟩⟩
  · intro h; jobtain ⟨v, hv, h⟩ := h
    exact stageLt_mono o (o.le_of_lt hv) h

end L

end Constructible.Modal
