/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.HullSize

/-!
# Skolem terms for the stage-closed hull

The statements are relative to `[Truth]` and over a universe with unique choice `M : UnivC V S`; the
classical forms are `L.Val`, `L.val_func` and `L.exists_term_of_lt`.

`L.SkolemTerm B` is a finitary inductive type in the universe of `B`: the terms over base indices `B` and
one parameter, with a constructor for the least witness of a formula and one for the stage of the
least name. Lists of arguments are terms too (`nil`, `cons`), so the type is not nested. The value
`M.Val` of a term is a list of sets; a term for a set `x` has the value `[x]`.

* `val_func`: a term has at most one value;
* `exists_val_of_hull`: **every element of the hull `M.StageHull` is the value of a term**;
* `exists_term_of_lt`: **every ordinal below `ρ` is the collapse of the value of a term over
  `L_α ∪ {s}`**, when `s ⊆ L_α` is not in `L_ρ`, by `condensation_good`.

No enumeration of the hull inside the universe is used, hence no collection.

Counterpart: Skolem terms (Jech, *Set Theory*, 12.7; Devlin, *Constructibility*, II.5).
-/

set_option linter.concreteInstances false

universe u i

namespace Constructible.Hierarchy.L

/-- **Skolem terms** over the base indices `B` and one parameter. -/
inductive SkolemTerm (B : Type i) : Type i where
  | base (b : B)
  | param
  | nil
  | cons (t ts : SkolemTerm B)
  | wit (φ : Form) (ts : SkolemTerm B)
  | stage (t : SkolemTerm B)

end Constructible.Hierarchy.L

namespace Constructible.UnivC

open Hierarchy.L (SkolemTerm)
open Truth Constructible.Univ

variable [Truth] {V S : Type u} (M : UnivC V S) {B : Type i}

/-- **The value of a term**: a list of sets. `c` gives the values of the base indices and `s` the
value of the parameter. -/
def Val (δ : V) (c : B → S → Prop) (s : S) : SkolemTerm B → List S → Prop
  | .base b, l => ∃ x, c b x ∧ l = [x]
  | .param, l => l = [s]
  | .nil, l => l = []
  | .cons t ts, l => ∃ x v, Val δ c s t [x] ∧ Val δ c s ts v ∧ l = x :: v
  | .wit φ ts, l => ∃ v, ∃ h : J (∃ x, M.WitP δ φ v x), Val δ c s ts v ∧ l = [M.eps (M.WitP δ φ v) h]
  | .stage t, l => ∃ x n, Val δ c s t [x] ∧ M.IsLeastName x n ∧ l = [M.stageSet (M.stage n)]

variable {M}

/-- **A term has at most one value.** -/
theorem val_func {δ : V} {c : B → S → Prop} {s : S}
    (hc : ∀ b x x', c b x → c b x' → x = x') (t : SkolemTerm B) :
    ∀ l l', M.Val δ c s t l → M.Val δ c s t l' → l = l' := by
  have := M.eqS_closed
  induction t with
  | base b =>
    rintro _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
    rw [hc b x x' hx hx']
  | param => exact fun _ _ h h' => Eq.trans h (Eq.symm h')
  | nil => exact fun _ _ h h' => Eq.trans h (Eq.symm h')
  | cons t ts ih₁ ih₂ =>
    rintro _ _ ⟨x, v, hx, hv, rfl⟩ ⟨x', v', hx', hv', rfl⟩
    rw [ih₂ v v' hv hv', (List.cons.inj (ih₁ _ _ hx hx')).1]
  | wit φ ts ih =>
    rintro _ _ ⟨v, h, hv, rfl⟩ ⟨v', h', hv', rfl⟩
    cases ih v v' hv hv'
    rfl
  | stage t ih =>
    rintro _ _ ⟨x, n, hx, hn, rfl⟩ ⟨x', n', hx', hn', rfl⟩
    cases (List.cons.inj (ih _ _ hx hx')).1
    have e : M.stageSet (M.stage n) = M.stageSet (M.stage n') := by
      jobtain rfl := M.leastName_unique hn hn'
      rfl
    rw [e]

/-- **Every element of the hull is the value of a term**, when the base indices cover `L_α`. -/
theorem exists_val_of_hull {α δ : V} {c : B → S → Prop} {s : S}
    (hc : ∀ x, M.stageLt α x → J (∃ b, c b x)) {x : S}
    (h : M.StageHull δ (M.hullBase α s) x) : J (∃ t : SkolemTerm B, M.Val δ c s t [x]) := by
  induction h with
  | base hB _ =>
    jcases hB with hB | rfl
    · exact map (fun ⟨b, hb⟩ => ⟨.base b, _, hb, rfl⟩) (hc _ hB)
    · exact ret ⟨.param, rfl⟩
  | wit φ v _ hex ih =>
    have hl : ∀ v : List S, (∀ y ∈ v, J (∃ t : SkolemTerm B, M.Val δ c s t [y])) →
        J (∃ ts : SkolemTerm B, M.Val δ c s ts v) := by
      intro v
      induction v with
      | nil => exact fun _ => ret ⟨.nil, rfl⟩
      | cons y v ihv =>
        intro hv
        jobtain ⟨t, ht⟩ := hv y List.mem_cons_self
        jobtain ⟨ts, hts⟩ := ihv fun z hz => hv z (List.mem_cons_of_mem _ hz)
        exact ret ⟨.cons t ts, y, v, ht, hts, rfl⟩
    exact map (fun ⟨ts, hts⟩ => ⟨.wit φ ts, v, hex, hts, rfl⟩) (hl v ih)
  | stg _ n hn ih => exact map (fun ⟨t, ht⟩ => ⟨.stage t, _, n, ht, hn, rfl⟩) ih

variable (M)

/-- **Every ordinal below `ρ` is the collapse of the value of a Skolem term over `L_α ∪ {s}`**, when
`s ⊆ L_α` is in `L_δ` and not in `L_ρ`, and `α ≤ δ`. -/
theorem exists_term_of_lt {α δ ρ : V} (hαδ : M.o.le α δ) {s : S} (hs : ∀ t, M.mem t s → M.stageLt α t)
    (hsδ : M.stageLt δ s) (hsρ : M.stageLt ρ s → J False) {c : B → S → Prop}
    (hc : ∀ x, M.stageLt α x → J (∃ b, c b x)) {z : V} (hz : M.o.lt z ρ) :
    J (∃ (t : SkolemTerm B) (y : S), M.Val δ c s t [y] ∧ M.coll (M.StageHull δ (M.hullBase α s)) y = M.ordL z) := by
  jobtain ⟨γ, _, hg, _, hsγ⟩ := M.condensation_good hαδ hs hsδ
  have hργ : M.o.le ρ γ := le_of_not_lt fun h => hsρ (M.stageLt_mono (M.o.le_of_lt h) hsγ)
  jobtain ⟨y, hy, _, hcy⟩ := hg.onto _ (M.ordL_stage (M.o.lt_of_lt_of_le hz hργ))
  exact map (fun ⟨t, ht⟩ => ⟨t, y, ht, hcy⟩) (exists_val_of_hull hc hy)

end Constructible.UnivC

/-! ## The classical universe -/

namespace Constructible.Hierarchy.L

variable {W : Type u} (o : WO W) (em : ∀ p : Prop, p ∨ ¬ p)
  (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α) {B : Type i}

/-- **The value of a term**: a list of sets. `c` gives the values of the base indices and `s` the
value of the parameter. -/
def Val (δ : W) (c : B → L o → Prop) (s : L o) : SkolemTerm B → List (L o) → Prop
  | .base b, l => ∃ x, c b x ∧ l = [x]
  | .param, l => l = [s]
  | .nil, l => l = []
  | .cons t ts, l => ∃ x v, Val δ c s t [x] ∧ Val δ c s ts v ∧ l = x :: v
  | .wit φ ts, l => ∃ v, ∃ h : ∃ x, WitP o δ φ v x, Val δ c s ts v ∧
      l = [eps o em uc (WitP o δ φ v) h]
  | .stage t, l => ∃ x n, Val δ c s t [x] ∧ IsLeastName o x n ∧ l = [stageSet o n.1.stage]

variable {o em uc}

/-- **A term has at most one value.** -/
theorem val_func {δ : W} {c : B → L o → Prop} {s : L o}
    (hc : ∀ b x x', c b x → c b x' → x = x') (t : SkolemTerm B) :
    ∀ l l', Val o em uc δ c s t l → Val o em uc δ c s t l' → l = l' := by
  recover em => UnivC.val_func (M := UnivC.classic em uc o) (δ := δ) (c := c) (s := s) hc t

variable (o em uc)

/-- **Every ordinal below `ρ` is the collapse of the value of a Skolem term over `L_α ∪ {s}`**, when
`s ⊆ x ∈ L_α`, `s` is in `L_δ` and not in `L_ρ`, and `α ≤ δ`. -/
theorem exists_term_of_lt {α δ ρ : W} (hαδ : o.le α δ) {x s : L o} (hx : stageLt o α x)
    (hs : Subset o s x) (hsδ : stageLt o δ s) (hsρ : ¬ stageLt o ρ s) {c : B → L o → Prop}
    (hc : ∀ x, stageLt o α x → ∃ b, c b x) {z : W} (hz : o.lt z ρ) :
    ∃ (t : SkolemTerm B) (y : L o), Val o em uc δ c s t [y] ∧
      coll o em uc (StageHull o em uc δ (hullBase o α s)) y = ordL o z := by
  rw [stageHull_eq]
  recover em => (UnivC.classic em uc o).exists_term_of_lt (α := α) (δ := δ) (ρ := ρ) hαδ (s := s)
    (fun t ht => trans_stage o hx (hs t ht)) hsδ hsρ (c := c) hc (z := z) hz

end Constructible.Hierarchy.L
