/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Collection.Regular
import Constructive.Bound.PowerSet

/-!
# A regular position of an order gives a closed stage, under the modality

`Θ` is a well-order of `Type v` without a last element; the sets are `U Θ.wo`, the values of the constructible
hierarchy along `Θ`.

* `Name.mapW`, `Name.mapW_surj`: the names over a stage come from the names over a type that covers the stages that
  occur, under the modality.
* `ClosedStage o r`: the stage of `r` is closed: `r` is a limit of limits; Collection holds below `r` for every
  relation between sets, not only for those that are sets of the hierarchy (`rep`); all subsets of a smaller stage
  lie in one smaller stage (`pow`).
* `RegularPosition.{i, v} Θ t`: **`t` is a regular position of `Θ` for the universe `i`**: a limit of limits; every
  segment below `t` is covered by a type of `Type i` (`small`); every map from a type of `Type i` into the segment
  below `t` is bounded below `t` (`reg`). Positions for several universes live in one order.
* `RegularPosition.closedStage`: **a regular position gives a closed stage**, for every modality.

Proof of `rep`: the least stage of a value is a map from the names over a type of `Type i` into the segment below
`t`, and it is bounded. Proof of `pow`: the subsets of the stage of `α < t` lie in the stage of `t`
(`powAt_top`), since otherwise, by condensation, the segment below `t` is an image of the Skolem terms over
the stage of `α`, which are covered by a type of `Type i`, and a map from such a type onto that segment is not bounded.
Then the least stage of a subset is a map from the predicates on the names into the segment, and it is bounded.

Counterpart: Kunen, *Set Theory*, I.13 (`V_κ` for `κ` inaccessible).
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructible.Modal

open Truth

universe i u v

/-! ## Names over another type of stages -/

namespace Name

variable [Truth] {W : Type u} {W' : Type v}

mutual
/-- The action of a map of stages on names. -/
def mapW (f : W → W') : Name W → Name W'
  | node w φ ps => node (f w) φ (mapWL f ps)
/-- The action on parameter lists. -/
def mapWL (f : W → W') : List (Name W) → List (Name W')
  | [] => []
  | p :: ps => mapW f p :: mapWL f ps
end

mutual
/-- Every stage that occurs in the name has the property `P`. -/
def AllS (P : W' → Prop) : Name W' → Prop
  | node w _ ps => P w ∧ AllSL P ps
/-- The same for parameter lists. -/
def AllSL (P : W' → Prop) : List (Name W') → Prop
  | [] => True
  | p :: ps => AllS P p ∧ AllSL P ps
end

mutual
/-- **A name whose stages are values of `f`, under the modality, comes from a name over the domain of `f`.** -/
theorem mapW_surj (f : W → W') (P : W' → Prop) (hf : ∀ w, P w → J (∃ x, f x = w)) :
    ∀ n : Name W', AllS P n → J (∃ m, mapW f m = n)
  | node w φ ps, hn => by
    simp only [AllS] at hn
    jobtain ⟨x, hx⟩ := hf w hn.1
    jobtain ⟨qs, hqs⟩ := mapWL_surj f P hf ps hn.2
    exact ret ⟨node x φ qs, by simp only [mapW, hx, hqs]⟩
/-- The same for parameter lists. -/
theorem mapWL_surj (f : W → W') (P : W' → Prop) (hf : ∀ w, P w → J (∃ x, f x = w)) :
    ∀ ps : List (Name W'), AllSL P ps → J (∃ qs, mapWL f qs = ps)
  | [], _ => ret ⟨[], by simp only [mapWL]⟩
  | p :: ps, h => by
    simp only [AllSL] at h
    jobtain ⟨q, hq⟩ := mapW_surj f P hf p h.1
    jobtain ⟨qs, hqs⟩ := mapWL_surj f P hf ps h.2
    exact ret ⟨q :: qs, by simp only [mapWL, hq, hqs]⟩
end

mutual
/-- The stages of a well-formed name lie below every bound of its stage. -/
theorem allS_of_wf (o : WO W') (u : W') : ∀ n : Name W', WF o n → o.lt n.stage u → AllS (fun w => o.lt w u) n
  | node w φ ps, hn, hw => by
    simp only [AllS]
    exact ⟨hw, allSL_of_wf o u ps fun p hp =>
      ⟨((WF_node o).1 hn p hp).2, o.trans ((WF_node o).1 hn p hp).1 hw⟩⟩
/-- The same for parameter lists. -/
theorem allSL_of_wf (o : WO W') (u : W') :
    ∀ ps : List (Name W'), (∀ p ∈ ps, WF o p ∧ o.lt p.stage u) → AllSL (fun w => o.lt w u) ps
  | [], _ => by simp only [AllSL]
  | p :: ps, h => by
    simp only [AllSL]
    exact ⟨allS_of_wf o u p (h p List.mem_cons_self).1 (h p List.mem_cons_self).2,
      allSL_of_wf o u ps fun p' hp' => h p' (List.mem_cons_of_mem _ hp')⟩
end

mutual
theorem allS_true : ∀ n : Name W', AllS (fun _ => True) n
  | node w φ ps => by
    simp only [AllS]
    exact ⟨trivial, allSL_true ps⟩
theorem allSL_true : ∀ ps : List (Name W'), AllSL (fun _ => True) ps
  | [] => by simp only [AllSL]
  | p :: ps => by
    simp only [AllSL]
    exact ⟨allS_true p, allSL_true ps⟩
end

end Name

/-- Two lists are related member by member. -/
inductive ListR {α : Type u} {β : Type v} (r : α → β → Prop) : List α → List β → Prop
  | nil : ListR r [] []
  | cons {a : α} {b : β} {l : List α} {m : List β} : r a b → ListR r l m → ListR r (a :: l) (b :: m)

theorem forall₂_func {α : Type u} {β : Type v} {r : α → β → Prop} (hr : ∀ a b b', r a b → r a b' → b = b') :
    ∀ {l : List α} {m m' : List β}, ListR r l m → ListR r l m' → m = m'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h t, .cons h' t' => by rw [hr _ _ _ h h', forall₂_func hr t t']

theorem forall₂_cover [Truth] {α : Type u} {β : Type v} {r : α → β → Prop} (hr : ∀ b, J (∃ a, r a b)) :
    ∀ m : List β, J (∃ l, ListR r l m)
  | [] => ret ⟨[], .nil⟩
  | b :: m => by
    jobtain ⟨a, ha⟩ := hr b
    jobtain ⟨l, hl⟩ := forall₂_cover hr m
    exact ret ⟨a :: l, .cons ha hl⟩

/-! ## The closed stage -/

section Closed

variable [Truth] [HasUC.{u}] {W : Type u}

/-- **The stage of `r` is closed**: `r` is a nonzero limit of limits; a relation between sets, on a smaller stage
and with values in the stage of `r`, has values in one smaller stage; all subsets of a smaller stage lie in one
smaller stage. -/
structure ClosedStage (o : WO W) (r : W) : Prop where
  /-- `r` is not the least stage. -/
  pos : J (∃ v, o.lt v r)
  /-- `r` is a limit. -/
  lim : o.IsLimit r
  /-- `r` is a limit of limits. -/
  lims : ∀ α, o.lt α r → J (∃ l, o.lt α l ∧ o.lt l r ∧ o.IsLimit l)
  /-- Collection below `r`, for every relation between sets. -/
  rep : ∀ α, o.lt α r → ∀ Q : U o → U o → Prop, J (∃ δ, o.lt δ r ∧ ∀ a, U.stageLt o (Val.of α) a →
    J (∃ y, U.stageLt o (Val.of r) y ∧ Q a y) → J (∃ y, U.stageLt o (Val.of δ) y ∧ Q a y))
  /-- Power sets below `r`. -/
  pow : ∀ α, o.lt α r → J (∃ δ, o.lt δ r ∧ PowAt o α δ)

end Closed

/-! ## Regular positions -/

/-- **`t` is a regular position of `Θ` for the universe `i`.** -/
structure RegularPosition [Truth] (Θ : WellOrderType.{v}) (t : Θ.carrier) : Prop where
  /-- `t` is not the least element. -/
  pos : J (∃ v, Θ.wo.lt v t)
  /-- `t` is a limit. -/
  lim : Θ.wo.IsLimit t
  /-- `t` is a limit of limits. -/
  lims : ∀ α, Θ.wo.lt α t → J (∃ l, Θ.wo.lt α l ∧ Θ.wo.lt l t ∧ Θ.wo.IsLimit l)
  /-- A segment below `t` is covered by a type of `Type i`. -/
  small : ∀ α, Θ.wo.lt α t → J (∃ (X : Type i) (g : X → Θ.carrier), ∀ w, Θ.wo.lt w α ↔ J (∃ x, g x = w))
  /-- A map from a type of `Type i` into the segment below `t` is bounded below `t`. -/
  reg : ∀ (X : Type i) (f : X → Θ.carrier), (∀ x, Θ.wo.lt (f x) t) → J (∃ δ, Θ.wo.lt δ t ∧ ∀ x, Θ.wo.lt (f x) δ)

section Val

variable [Truth] [HasUC.{v}] {Θ : WellOrderType.{v}} {X : Type i}

theorem stageLt_of_lt {x y : Θ.carrier} (h : Θ.wo.lt x y) {z : U Θ.wo} (hz : U.stageLt Θ.wo (Val.of x) z) :
    U.stageLt Θ.wo (Val.of y) z :=
  U.stageLt_mono Θ.wo (Θ.wo.val.le_of_lt ((Θ.wo.val_lt _ _).2 h)) hz

/-- The set named by a name over `X`, along a map `g` from `X` to the stages. -/
def NVal (g : X → Θ.carrier) (n : Name X) (x : U Θ.wo) : Prop :=
  ∃ h : Name.WF Θ.wo (Name.mapW g n), U.mk Θ.wo ⟨_, h⟩ = x

theorem nval_func {g : X → Θ.carrier} {n : Name X} {x x' : U Θ.wo} (h : NVal g n x) (h' : NVal g n x') :
    x = x' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

/-- **Locality**: if `g` covers the stages below `α`, the names over `X` cover the stage of `α`. -/
theorem exists_nval {g : X → Θ.carrier} {α : Θ.carrier} (hg : ∀ w, Θ.wo.lt w α → J (∃ x, g x = w))
    {x : U Θ.wo} (h : U.stageLt Θ.wo (Val.of α) x) : J (∃ n, NVal g n x) := by
  jobtain ⟨⟨n, hn⟩, rfl, hlt⟩ := h
  jobtain ⟨m, hm⟩ := Name.mapW_surj g (fun w => Θ.wo.lt w α) hg n
    (Name.allS_of_wf Θ.wo _ n hn ((Θ.wo.val_lt _ _).1 hlt))
  subst hm
  exact ret ⟨m, hn, rfl⟩

/-- If `g` covers all stages, the names over `X` cover all sets. -/
theorem exists_nval_all {g : X → Θ.carrier} (hg : ∀ w, J (∃ x, g x = w)) (x : U Θ.wo) : J (∃ n, NVal g n x) := by
  jobtain ⟨⟨n, hn⟩, rfl⟩ := U.mk_surj _ x
  jobtain ⟨m, hm⟩ := Name.mapW_surj g (fun _ => True) (fun w _ => hg w) n (Name.allS_true n)
  subst hm
  exact ret ⟨m, hn, rfl⟩

/-- The parameters of a Skolem term: a name over `X`, or the constant. -/
def OptR (g : X → Θ.carrier) : Option (Name X) → Option (U Θ.wo) → Prop
  | none, none => True
  | some n, some x => NVal g n x
  | none, some _ => False
  | some _, none => False

theorem optR_func (g : X → Θ.carrier) : ∀ (p : Option (Name X)) (q q' : Option (U Θ.wo)),
    OptR g p q → OptR g p q' → q = q'
  | none, none, none, _, _ => rfl
  | some _, some _, some _, h, h' => by
    obtain ⟨_, rfl⟩ := h
    obtain ⟨_, rfl⟩ := h'
    rfl
  | none, some _, _, h, _ => h.elim
  | none, none, some _, _, h => h.elim
  | some _, none, _, h, _ => h.elim
  | some _, some _, none, _, h => h.elim

theorem optR_cover {g : X → Θ.carrier} (hg : ∀ w, J (∃ x, g x = w)) : ∀ q : Option (U Θ.wo), J (∃ p, OptR g p q)
  | none => ret ⟨none, trivial⟩
  | some x => map (fun ⟨n, hn⟩ => ⟨some n, hn⟩) (exists_nval_all hg x)

end Val

namespace RegularPosition

variable [Truth] [HasUC.{v}] {Θ : WellOrderType.{v}} {t : Θ.carrier} (H : RegularPosition.{i, v} Θ t)

include H in
/-- A set of the stage `t` lies in a smaller stage. -/
theorem stage_t {y : U Θ.wo} (hy : U.stageLt Θ.wo (Val.of t) y) :
    J (∃ γ, Θ.wo.lt γ t ∧ U.stageLt Θ.wo (Val.of γ) y) := by
  jobtain ⟨n, rfl, hn⟩ := hy
  jobtain ⟨γ, h1, h2⟩ := H.lim _ ((Θ.wo.val_lt _ _).1 hn)
  exact ret ⟨γ, h2, ret ⟨n, rfl, (Θ.wo.val_lt _ _).2 h1⟩⟩

/-! ### Collection -/

include H in
/-- **Collection below a regular position**: for every relation between sets. -/
theorem rep_t {α : Θ.carrier} (hα : Θ.wo.lt α t) (Q : U Θ.wo → U Θ.wo → Prop) :
    J (∃ δ, Θ.wo.lt δ t ∧ ∀ a, U.stageLt Θ.wo (Val.of α) a →
      J (∃ y, U.stageLt Θ.wo (Val.of t) y ∧ Q a y) → J (∃ y, U.stageLt Θ.wo (Val.of δ) y ∧ Q a y)) := by
  jobtain ⟨X, g, hg⟩ := H.small α hα
  -- the least stage below `t` in which the set named by `n` has a value
  have hf : ∀ n : {n : Name X // J (∃ γ, J (Θ.wo.lt γ t ∧ ∃ a, NVal g n a ∧
      ∃ y, U.stageLt Θ.wo (Val.of γ) y ∧ Q a y))},
      Θ.wo.lt (Θ.wo.pick (fun γ => J (Θ.wo.lt γ t ∧ ∃ a, NVal g n.1 a ∧
        ∃ y, U.stageLt Θ.wo (Val.of γ) y ∧ Q a y)) n.2).1 t := by
    intro n
    jobtain ⟨h, _⟩ := (Θ.wo.pick (fun γ => J (Θ.wo.lt γ t ∧ ∃ a, NVal g n.1 a ∧
      ∃ y, U.stageLt Θ.wo (Val.of γ) y ∧ Q a y)) n.2).2.1
    exact h
  jobtain ⟨δ, hδ, hb⟩ := H.reg _ _ hf
  refine ret ⟨δ, hδ, fun a ha hy => ?_⟩
  jobtain ⟨y, hy, hq⟩ := hy
  jobtain ⟨γ, hγt, hγ⟩ := H.stage_t hy
  jobtain ⟨n, hn⟩ := exists_nval (fun w hw => (hg w).1 hw) ha
  have hI : J (∃ γ, J (Θ.wo.lt γ t ∧ ∃ a, NVal g n a ∧ ∃ y, U.stageLt Θ.wo (Val.of γ) y ∧ Q a y)) :=
    ret ⟨γ, ret ⟨hγt, a, hn, y, hγ, hq⟩⟩
  jobtain ⟨_, a', hn', y', hy', hq'⟩ := (Θ.wo.pick
    (fun γ => J (Θ.wo.lt γ t ∧ ∃ a, NVal g n a ∧ ∃ y, U.stageLt Θ.wo (Val.of γ) y ∧ Q a y)) hI).2.1
  obtain rfl := nval_func hn hn'
  exact ret ⟨y', stageLt_of_lt (hb ⟨n, hI⟩) hy', hq'⟩

/-! ### Power sets -/

variable (hub : ∀ c, J (∃ d, Θ.wo.lt c d))

include H hub in
/-- **The subsets of a stage below `t` lie in the stage `t`**: otherwise the segment below `t` is an image of the
Skolem terms over that stage, and these are covered by a type of `Type i`. -/
theorem powAt_top {α : Θ.carrier} (hα : Θ.wo.lt α t) : PowAt Θ.wo α t := by
  refine powAt_of_no_surj.{v} (Θ.seg α) Θ _ _ (WellOrderType.Iso.refl _) hub fun R hRc hfun hsur => ?_
  jobtain ⟨X, g, hg⟩ := H.small α hα
  -- the cover of the segment below `α`
  let s : X → (Θ.seg α).carrier := fun x => ⟨g x, (hg (g x)).2 (ret ⟨x, rfl⟩)⟩
  have hs : ∀ c : (Θ.seg α).carrier, J (∃ x, s x = c) := by
    intro c
    jobtain ⟨x, hx⟩ := (hg c.1).1 c.2
    exact ret ⟨x, Subtype.ext hx⟩
  have hG : ∀ (p : Form × List (Option (Name X))) (c c' : (Θ.seg t).carrier),
      J (∃ l, ListR (OptR s) p.2 l ∧ R (p.1, l) c) → J (∃ l, ListR (OptR s) p.2 l ∧ R (p.1, l) c') → c = c' := by
    intro p c c' h h'
    jobtain ⟨l, hl, hr⟩ := h
    jobtain ⟨l', hl', hr'⟩ := h'
    obtain rfl := forall₂_func (optR_func s) hl hl'
    exact hfun _ _ _ hr hr'
  jobtain ⟨δ, hδ, hb⟩ := H.reg {p : Form × List (Option (Name X)) //
      J (∃ c : (Θ.seg t).carrier, J (∃ l, ListR (OptR s) p.2 l ∧ R (p.1, l) c))}
    (fun p => (Complete.the (fun c : (Θ.seg t).carrier => J (∃ l, ListR (OptR s) p.1.2 l ∧ R (p.1.1, l) c))
      (fun _ => inferInstance) p.2 (hG p.1)).1)
    (fun p => (Complete.the (fun c : (Θ.seg t).carrier => J (∃ l, ListR (OptR s) p.1.2 l ∧ R (p.1.1, l) c))
      (fun _ => inferInstance) p.2 (hG p.1)).2)
  jobtain ⟨⟨φ, l⟩, hr⟩ := hsur ⟨δ, hδ⟩
  jobtain ⟨l₀, hl₀⟩ := forall₂_cover (optR_cover hs) l
  have hx : J (∃ l', ListR (OptR s) l₀ l' ∧ R (φ, l') ⟨δ, hδ⟩) := ret ⟨l, hl₀, hr⟩
  have hI : J (∃ c : (Θ.seg t).carrier, J (∃ l', ListR (OptR s) l₀ l' ∧ R (φ, l') c)) := ret ⟨_, hx⟩
  have h1 := hb ⟨(φ, l₀), hI⟩
  have e := hG (φ, l₀) _ _ (Complete.the_spec (fun c : (Θ.seg t).carrier =>
    J (∃ l', ListR (OptR s) l₀ l' ∧ R (φ, l') c)) (fun _ => inferInstance) hI (hG (φ, l₀))) hx
  exact Θ.wo.irrefl δ (by simpa only [e] using h1)

include H hub in
/-- **All subsets of a stage below `t` lie in one stage below `t`**: the least stage of a subset is a map from the
predicates on the names into the segment below `t`. -/
theorem pow_t {α : Θ.carrier} (hα : Θ.wo.lt α t) : J (∃ δ, Θ.wo.lt δ t ∧ PowAt Θ.wo α δ) := by
  jobtain ⟨X, g, hg⟩ := H.small α hα
  have hf : ∀ S : {S : Name X → Prop // J (∃ γ, J (Θ.wo.lt γ t ∧ ∃ s,
      (∀ z, U.mem Θ.wo z s ↔ J (∃ n, S n ∧ NVal g n z)) ∧ U.stageLt Θ.wo (Val.of γ) s))},
      Θ.wo.lt (Θ.wo.pick (fun γ => J (Θ.wo.lt γ t ∧ ∃ s,
        (∀ z, U.mem Θ.wo z s ↔ J (∃ n, S.1 n ∧ NVal g n z)) ∧ U.stageLt Θ.wo (Val.of γ) s)) S.2).1 t := by
    intro S
    jobtain ⟨h, _⟩ := (Θ.wo.pick (fun γ => J (Θ.wo.lt γ t ∧ ∃ s,
      (∀ z, U.mem Θ.wo z s ↔ J (∃ n, S.1 n ∧ NVal g n z)) ∧ U.stageLt Θ.wo (Val.of γ) s)) S.2).2.1
    exact h
  jobtain ⟨δ, hδ, hb⟩ := H.reg _ _ hf
  refine ret ⟨δ, hδ, fun s hs => ?_⟩
  show U.stageLt Θ.wo (Val.of δ) s
  jobtain ⟨γ, hγt, hγ⟩ := H.stage_t (H.powAt_top hub hα s hs)
  have himg : ∀ z, U.mem Θ.wo z s ↔
      J (∃ n, J (∃ z', NVal g n z' ∧ U.mem Θ.wo z' s) ∧ NVal g n z) := by
    intro z
    constructor
    · intro hz
      jobtain ⟨n, hn⟩ := exists_nval (fun w hw => (hg w).1 hw) (hs z hz)
      exact ret ⟨n, ret ⟨z, hn, hz⟩, hn⟩
    · intro h
      jobtain ⟨n, h1, hn⟩ := h
      jobtain ⟨z', hn', hz'⟩ := h1
      obtain rfl := nval_func hn hn'
      exact hz'
  have hI : J (∃ γ, J (Θ.wo.lt γ t ∧ ∃ s', (∀ z, U.mem Θ.wo z s' ↔
      J (∃ n, J (∃ z', NVal g n z' ∧ U.mem Θ.wo z' s) ∧ NVal g n z)) ∧
        U.stageLt Θ.wo (Val.of γ) s')) := ret ⟨γ, ret ⟨hγt, s, himg, hγ⟩⟩
  jobtain ⟨_, s', himg', hst⟩ := (Θ.wo.pick (fun γ => J (Θ.wo.lt γ t ∧ ∃ s', (∀ z, U.mem Θ.wo z s' ↔
      J (∃ n, J (∃ z', NVal g n z' ∧ U.mem Θ.wo z' s) ∧ NVal g n z)) ∧
        U.stageLt Θ.wo (Val.of γ) s')) hI).2.1
  obtain rfl : s' = s := U.ext _ _ _ fun z => (himg' z).trans (himg z).symm
  exact stageLt_of_lt (hb ⟨fun n => J (∃ z', NVal g n z' ∧ U.mem Θ.wo z' s'), hI⟩) hst

include H hub in
/-- **The stage of a regular position is closed**, for every modality. -/
theorem closedStage : ClosedStage Θ.wo t where
  pos := H.pos
  lim := H.lim
  lims := H.lims
  rep _ hα Q := H.rep_t hα Q
  pow _ hα := H.pow_t hub hα

end RegularPosition

end Constructible.Modal
