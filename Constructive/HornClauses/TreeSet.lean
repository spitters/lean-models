/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.Leaves
import Constructive.HornClauses.Rules

/-!
# Binary trees as sets of `U1`

Over the ground operations (`Ground`) with a description operator (`Descr`, unique choice over `U o`).

* `pick`: the set with given members, when it exists in `U1`. All sets of the tables are chosen by it; no other
  choice is made.
* `SU`: the sets of `U1`. `upU`, `emU`, `kpU`, `adjU`: the unordered pair, the empty set, the ordered pair and
  the adjunction of a member, as operations on `SU`.
* `cd t`: **the set that codes the tree `t`**: the empty set for the leaf, the ordered pair for a node.
  `cd_inj`: the coding is injective under the modality.
* `Hk k`: the stage of the `k`-th iterate of `nxt` at `b0`; `bw`: their supremum (`supN`). Every code and every
  clock lies in the stage of `bw` (`cd_w`, `clk_w`).
* `clk k`: the clocks, `clk k' ∈ clk k` for `k' < k`.
* `TREE`: **the set of the codes of the trees**, `z ∈ TREE ↔ J (∃ t, z = cd t)` (`mem_TREE`). It is cut out of
  `U1` by the formula "`z` is a member of a set `g` of `U1` whose members are empty or pairs of members of
  `g`"; the formula is correct by induction on `∈` (`goodT_sound`).
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe v u

variable [Truth] {S : Type v} {B : Type u} (M : Ground S B) (dc : Descr M)

/-! ## The set with given members -/

/-- **The set of `U1` with the members `P`.** -/
def pick (P : S → Prop) (h : ∃ x, U1 M.toBase x ∧ ∀ z, M.mem z x ↔ P z) : S :=
  dc.setOf P (h.elim fun x hx => ⟨x, hx.2⟩)

theorem pick_iff (P : S → Prop) (h : ∃ x, U1 M.toBase x ∧ ∀ z, M.mem z x ↔ P z) (z : S) :
    M.mem z (pick M dc P h) ↔ P z := dc.setOf_iff _ _ z

theorem pick_U1 (P : S → Prop) (h : ∃ x, U1 M.toBase x ∧ ∀ z, M.mem z x ↔ P z) :
    U1 M.toBase (pick M dc P h) := by
  have ⟨x, hU, hx⟩ := h
  have e : pick M dc P h = x := M.ext _ _ fun z => (pick_iff M dc P h z).trans (hx z).symm
  rw [e]
  exact hU

/-- The sets of `U1`. -/
abbrev SU : Type v := {x : S // U1 M.toBase x}

/-! ## Pairs, the empty set, adjunction -/

theorem exists_up' (a b : SU M) : ∃ x, U1 M.toBase x ∧ ∀ z, M.mem z x ↔ J (z = a.1 ∨ z = b.1) := by
  obtain ⟨u, hu, h⟩ := exists_up M a.2 b.2
  refine ⟨u, hu, fun z => ⟨fun hz => ((h.iff M hu z).1 hz).1, fun hz => (h z ?_).2 hz⟩⟩
  jcases hz with e | e
  · rw [e]; exact a.2
  · rw [e]; exact b.2

/-- The unordered pair. -/
def upU (a b : SU M) : SU M :=
  ⟨pick M dc (fun z => J (z = a.1 ∨ z = b.1)) (exists_up' M a b), pick_U1 M dc _ (exists_up' M a b)⟩

theorem mem_upU (a b : SU M) (z : S) : M.mem z (upU M dc a b).1 ↔ J (z = a.1 ∨ z = b.1) :=
  pick_iff M dc _ (exists_up' M a b) z

theorem exists_empty' : ∃ x, U1 M.toBase x ∧ ∀ z, M.mem z x ↔ J False := by
  obtain ⟨e, he, h⟩ := exists_empty M
  exact ⟨e, he, fun z => ⟨h z, fun k => absurd' k⟩⟩

/-- The empty set. -/
def emU : SU M := ⟨pick M dc (fun _ => J False) (exists_empty' M), pick_U1 M dc _ (exists_empty' M)⟩

theorem mem_emU (z : S) : M.mem z (emU M dc).1 → J False :=
  (pick_iff M dc _ (exists_empty' M) z).1

/-- The ordered pair. -/
def kpU (a b : SU M) : SU M := upU M dc (upU M dc a a) (upU M dc a b)

theorem isKp_kpU (a b : SU M) : IsKp M (kpU M dc a b).1 a.1 b.1 := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  refine ret ⟨(upU M dc a a).1, (upU M dc a a).2, fun z _ => ?_, ret ⟨(upU M dc a b).1, (upU M dc a b).2,
    fun z _ => mem_upU M dc a b z, fun z _ => mem_upU M dc _ _ z⟩⟩
  refine (mem_upU M dc a a z).trans ⟨fun h => ?_, fun e => ret (Or.inl e)⟩
  jcases h with e | e
  · exact e
  · exact e

/-- The ordered pair is unique in `U1`. -/
theorem IsKp.uniq {p p' a b : S} (hp : U1 M.toBase p) (hp' : U1 M.toBase p') (h : IsKp M p a b)
    (h' : IsKp M p' a b) : p = p' := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  jobtain ⟨u, hu, hs, h⟩ := h
  jobtain ⟨w, hw, hup, hpp⟩ := h
  jobtain ⟨u', hu', hs', h'⟩ := h'
  jobtain ⟨w', hw', hup', hpp'⟩ := h'
  have e1 : u = u' := M.ext _ _ fun z => (hs.iff M hu z).trans (hs'.iff M hu' z).symm
  have e2 : w = w' := M.ext _ _ fun z => (hup.iff M hw z).trans (hup'.iff M hw' z).symm
  subst e1
  subst e2
  exact M.ext _ _ fun z => (hpp.iff M hp z).trans (hpp'.iff M hp' z).symm

theorem eq_kpU {p : S} (hp : U1 M.toBase p) (a b : SU M) (h : IsKp M p a.1 b.1) : p = (kpU M dc a b).1 :=
  IsKp.uniq M hp (kpU M dc a b).2 h (isKp_kpU M dc a b)

theorem kpU_inj {a b a' b' : SU M} (e : (kpU M dc a b).1 = (kpU M dc a' b').1) : a.1 = a'.1 ∧ b.1 = b'.1 := by
  have h := isKp_kpU M dc a' b'
  rw [← e] at h
  exact kp_inj M a.2 b.2 a'.2 b'.2 (isKp_kpU M dc a b) h

theorem emU_ne_kpU (a b : SU M) (e : (emU M dc).1 = (kpU M dc a b).1) : J False := by
  have h : M.mem (upU M dc a a).1 (kpU M dc a b).1 := (mem_upU M dc _ _ _).2 (ret (Or.inl rfl))
  rw [← e] at h
  exact mem_emU M dc _ h

/-- The adjunction of a member. -/
def adjU (V p : SU M) : SU M :=
  ⟨pick M dc (fun z => J (M.mem z V.1 ∨ z = p.1)) (exists_adj M V.2 p.2), pick_U1 M dc _ (exists_adj M V.2 p.2)⟩

theorem mem_adjU (V p : SU M) (z : S) : M.mem z (adjU M dc V p).1 ↔ J (M.mem z V.1 ∨ z = p.1) :=
  pick_iff M dc _ (exists_adj M V.2 p.2) z

/-! ## The code of a tree -/

/-- **The set that codes a tree.** -/
def cd : T → SU M
  | .leaf => emU M dc
  | .node a b => kpU M dc (cd a) (cd b)

/-- **The coding is injective**, under the modality. -/
theorem cd_inj : ∀ t t' : T, (cd M dc t).1 = (cd M dc t').1 → J (t = t')
  | .leaf, .leaf, _ => ret rfl
  | .leaf, .node a b, e => absurd' (emU_ne_kpU M dc _ _ e)
  | .node a b, .leaf, e => absurd' (emU_ne_kpU M dc _ _ e.symm)
  | .node a b, .node a' b', e => by
    obtain ⟨e1, e2⟩ := kpU_inj M dc e
    jobtain rfl := cd_inj a a' e1
    jobtain rfl := cd_inj b b' e2
    exact ret rfl

theorem cd_node_inv (t : T) (a b : SU M) (e : (cd M dc t).1 = (kpU M dc a b).1) :
    J (∃ t1 t2, t = .node t1 t2 ∧ (cd M dc t1).1 = a.1 ∧ (cd M dc t2).1 = b.1) := by
  cases t with
  | leaf => exact absurd' (emU_ne_kpU M dc _ _ e)
  | node t1 t2 =>
    obtain ⟨e1, e2⟩ := kpU_inj M dc e
    exact ret ⟨t1, t2, rfl, e1, e2⟩

/-- `z` has no member in `U1`. A set of `U1` with this property is the code of the leaf (`IsEmp.eq`). -/
def IsEmp (z : S) : Prop := ∀ w, U1 M.toBase w → (M.mem w z → J False)

theorem IsEmp.eq {z : S} (h : IsEmp M z) (hz : U1 M.toBase z) : z = (emU M dc).1 :=
  M.ext _ _ fun w => ⟨fun hw => absurd' (h w (hz.trans hw) hw), fun hw => absurd' (mem_emU M dc w hw)⟩

theorem isEmp_emU : IsEmp M (emU M dc).1 := fun w _ hw => mem_emU M dc w hw

/-! ## Stages -/

/-- The stage of the `k`-th iterate of `nxt` at `b0`. -/
def Hk (k : Nat) (x : S) : Prop := M.inSt (itr M.nxt M.b0 k) x

theorem Hk.succ {k : Nat} {x : S} (h : Hk M k x) : Hk M (k + 1) x :=
  M.pow _ x fun _ hz => M.st_trans _ _ _ h hz

theorem Hk.add {k : Nat} {x : S} (h : Hk M k x) : ∀ d, Hk M (k + d) x
  | 0 => h
  | d + 1 => (Hk.add h d).succ M

theorem Hk.mono {k k' : Nat} {x : S} (hx : Hk M k x) (h : k ≤ k') : Hk M k' x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact hx.add M d

/-- The supremum of the iterates of `nxt` at `b0`. -/
def bw : B := M.supN (itr M.nxt M.b0)

theorem Hk.w {k : Nat} {x : S} (h : Hk M k x) : M.inSt (bw M) x := M.supN_le _ k x h

theorem emU_Hk : Hk M 1 (emU M dc).1 := M.pow _ _ fun z hz => absurd' (mem_emU M dc z hz)

theorem upU_Hk {k : Nat} {a b : SU M} (ha : Hk M k a.1) (hb : Hk M k b.1) : Hk M (k + 1) (upU M dc a b).1 :=
  M.pow _ _ fun z hz => by
    jcases (mem_upU M dc a b z).1 hz with e | e
    · rw [e]; exact ha
    · rw [e]; exact hb

theorem kpU_Hk {k : Nat} {a b : SU M} (ha : Hk M k a.1) (hb : Hk M k b.1) : Hk M (k + 2) (kpU M dc a b).1 :=
  upU_Hk M dc (upU_Hk M dc ha ha) (upU_Hk M dc ha hb)

theorem cd_Hk : ∀ t : T, ∃ k, Hk M k (cd M dc t).1
  | .leaf => ⟨1, emU_Hk M dc⟩
  | .node a b => by
    obtain ⟨k1, h1⟩ := cd_Hk a
    obtain ⟨k2, h2⟩ := cd_Hk b
    exact ⟨max k1 k2 + 2, kpU_Hk M dc (h1.mono M (Nat.le_max_left _ _)) (h2.mono M (Nat.le_max_right _ _))⟩

theorem cd_w (t : T) : M.inSt (bw M) (cd M dc t).1 := by
  obtain ⟨k, h⟩ := cd_Hk M dc t
  exact h.w M

/-! ## Clocks -/

/-- The clocks: `clk k' ∈ clk k` for `k' < k`. -/
def clk : Nat → SU M
  | 0 => emU M dc
  | k + 1 => adjU M dc (clk k) (clk k)

theorem clk_lt : ∀ {k k' : Nat}, k' < k → M.mem (clk M dc k').1 (clk M dc k).1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, k', h => by
    refine (mem_adjU M dc _ _ _).2 (ret ?_)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
    · exact Or.inl (clk_lt h)
    · exact Or.inr (by rw [h])

theorem clk_Hk : ∀ k : Nat, Hk M (k + 1) (clk M dc k).1
  | 0 => emU_Hk M dc
  | k + 1 => M.pow _ _ fun z hz => by
    jcases (mem_adjU M dc _ _ z).1 hz with h | e
    · exact M.st_trans _ _ _ (clk_Hk k) h
    · rw [e]; exact clk_Hk k

theorem clk_w (k : Nat) : M.inSt (bw M) (clk M dc k).1 := (clk_Hk M dc k).w M

/-! ## The set of the codes -/

/-- `z` is empty, or the pair of two members of `g`. -/
def ClT (g z : S) : Prop :=
  J (IsEmp M z ∨ J (∃ a, U1 M.toBase a ∧ J (∃ b, U1 M.toBase b ∧ (IsKp M z a b ∧ (M.mem a g ∧ M.mem b g)))))

/-- The members of `g` are empty or pairs of members of `g`. -/
def GoodT (g : S) : Prop := ∀ z, U1 M.toBase z → (M.mem z g → ClT M g z)

/-- `z` is a member of such a set of `U1`. -/
def TreeI (z : S) : Prop := J (∃ g, U1 M.toBase g ∧ (GoodT M g ∧ M.mem z g))

instance (g z : S) : Closed (ClT M g z) := inferInstanceAs (Closed (J _))
instance (z : S) : Closed (TreeI M z) := inferInstanceAs (Closed (J _))

namespace F

def emp (i : Nat) : Form := .all (.neg (.mem 0 (i + 1)))

def goodT (g : Nat) : Form :=
  .all (.imp (.mem 0 (g + 1))
    (.or (emp 0) (.ex (.ex (.and (kp 2 1 0) (.and (.mem 1 (g + 3)) (.mem 0 (g + 3))))))))

end F

theorem sat_emp {v : List S} {i : Nat} {x : S} (h : v[i]? = some x) :
    SatR (U1 M.toBase) M.mem Eq (F.emp i) v ↔ IsEmp M x :=
  (SatR_all _ _).trans (forall_congr' fun w => imp_congr Iff.rfl
    (imp_congr (SatR_mem_at (look_z w v) (look_s w h)) Iff.rfl))

theorem sat_goodT {v : List S} {g : Nat} {xg : S} (hg : v[g]? = some xg) :
    SatR (U1 M.toBase) M.mem Eq (F.goodT g) v ↔ GoodT M xg :=
  (SatR_all _ _).trans (forall_congr' fun z => imp_congr Iff.rfl
    ((SatR_imp _ _ _).trans (imp_congr (SatR_mem_at (look_z z v) (look_s z hg))
      ((SatR_or _ _ _).trans (J_congr (or_congr (sat_emp M (look_z z v))
        (jex_congr fun a _ => jex_congr fun b _ =>
          and_congr (sat_kp M (look_s b (look_s a (look_z z v))) (look_s b (look_z a _)) (look_z b _))
            (and_congr (SatR_mem_at (look_s b (look_z a _)) (look_s b (look_s a (look_s z hg))))
              (SatR_mem_at (look_z b _) (look_s b (look_s a (look_s z hg))))))))))))

theorem ClT.mono {g g' z : S} (h : ClT M g z) (hm : ∀ y, M.mem y g → M.mem y g') : ClT M g' z := by
  jcases h with h | h
  · exact ret (Or.inl h)
  · jobtain ⟨a, ha, h⟩ := h
    jobtain ⟨b, hb, hk, hag, hbg⟩ := h
    exact ret (Or.inr (ret ⟨a, ha, ret ⟨b, hb, hk, hm a hag, hm b hbg⟩⟩))

/-- **The members of such a set are codes**, by induction on `∈`. -/
theorem goodT_sound {g : S} (hg : GoodT M g) (z : S) :
    (U1 M.toBase z → M.mem z g → J (∃ t, z = (cd M dc t).1)) ∧
      ∀ y, M.mem y z → U1 M.toBase y → M.mem y g → J (∃ t, y = (cd M dc t).1) := by
  refine M.wf.induction (C := fun z => (U1 M.toBase z → M.mem z g → J (∃ t, z = (cd M dc t).1)) ∧
      ∀ y, M.mem y z → U1 M.toBase y → M.mem y g → J (∃ t, y = (cd M dc t).1)) z ?_
  intro z ih
  refine ⟨fun hz hzg => ?_, fun y hy hyU hyg => (ih y hy).1 hyU hyg⟩
  jcases hg z hz hzg with he | hk
  · exact ret ⟨.leaf, he.eq M dc hz⟩
  · jobtain ⟨a, ha, hk⟩ := hk
    jobtain ⟨b, hb, hk, hag, hbg⟩ := hk
    have hk' := hk
    jobtain ⟨u, hu, hs, h2⟩ := hk'
    jobtain ⟨w, hw, hup, hpp⟩ := h2
    have uz : M.mem u z := (hpp u hu).2 (ret (Or.inl rfl))
    have wz : M.mem w z := (hpp w hw).2 (ret (Or.inr rfl))
    have au : M.mem a u := (hs a ha).2 rfl
    have bw : M.mem b w := (hup b hb).2 (ret (Or.inr rfl))
    jobtain ⟨t1, e1⟩ := (ih u uz).2 a au ha hag
    jobtain ⟨t2, e2⟩ := (ih w wz).2 b bw hb hbg
    subst e1
    subst e2
    exact ret ⟨.node t1 t2, eq_kpU M dc hz _ _ hk⟩

theorem goodT_adj {g g' p : S} (hg : GoodT M g) (hg' : ∀ z, M.mem z g' ↔ J (M.mem z g ∨ z = p))
    (hp : ClT M g' p) : GoodT M g' := by
  intro z hz hzg'
  jcases (hg' z).1 hzg' with h | e
  · exact (hg z hz h).mono M fun y hy => (hg' y).2 (ret (Or.inl hy))
  · rw [e]
    exact hp

/-- Every code is a member of such a set, above a given one. -/
theorem tree_ex : ∀ (t : T) (g0 : S), U1 M.toBase g0 → GoodT M g0 →
    ∃ g, U1 M.toBase g ∧ GoodT M g ∧ (∀ z, M.mem z g0 → M.mem z g) ∧ M.mem (cd M dc t).1 g
  | .leaf, g0, h0, hg0 => by
    obtain ⟨g, hg, hm⟩ := exists_adj M h0 (emU M dc).2
    exact ⟨g, hg, goodT_adj M hg0 hm (ret (Or.inl (isEmp_emU M dc))), fun z hz => (hm z).2 (ret (Or.inl hz)),
      (hm _).2 (ret (Or.inr rfl))⟩
  | .node a b, g0, h0, hg0 => by
    obtain ⟨g1, h1, hg1, hs1, ha⟩ := tree_ex a g0 h0 hg0
    obtain ⟨g2, h2, hg2, hs2, hb⟩ := tree_ex b g1 h1 hg1
    obtain ⟨g, hg, hm⟩ := exists_adj M h2 (kpU M dc (cd M dc a) (cd M dc b)).2
    have hsub : ∀ z, M.mem z g2 → M.mem z g := fun z hz => (hm z).2 (ret (Or.inl hz))
    exact ⟨g, hg, goodT_adj M hg2 hm (ret (Or.inr (ret ⟨_, (cd M dc a).2, ret ⟨_, (cd M dc b).2,
      isKp_kpU M dc _ _, hsub _ (hs2 _ ha), hsub _ hb⟩⟩))), fun z hz => hsub z (hs2 z (hs1 z hz)),
      (hm _).2 (ret (Or.inr rfl))⟩

theorem treeI_iff {z : S} (hz : U1 M.toBase z) : TreeI M z ↔ J (∃ t, z = (cd M dc t).1) := by
  constructor
  · intro h
    jobtain ⟨g, _, hg, hzg⟩ := h
    exact (goodT_sound M dc hg z).1 hz hzg
  · intro h
    jobtain ⟨t, e⟩ := h
    obtain ⟨e0, he, hem⟩ := exists_empty M
    obtain ⟨g, hg, hgood, _, hm⟩ := tree_ex M dc t e0 he (fun z _ hz => absurd' (hem z hz))
    rw [e]
    exact ret ⟨g, hg, hgood, hm⟩

theorem tree_set : ∃ x, U1 M.toBase x ∧ ∀ z, M.mem z x ↔ J (∃ t, z = (cd M dc t).1) := by
  obtain ⟨x, hx⟩ := M.sep' (.ex (.and (F.goodT 0) (.mem 1 0))) [] all_nil
  have h1 : ∀ z, M.mem z x ↔ U1 M.toBase z ∧ TreeI M z := fun z =>
    (hx z).trans (and_congr Iff.rfl (jex_congr fun g _ => and_congr (sat_goodT M (look_z g _))
      (SatR_mem_at (look_s g (look_z z _)) (look_z g _))))
  have h2 : ∀ z, M.mem z x ↔ J (∃ t, z = (cd M dc t).1) := fun z =>
    ⟨fun h => (treeI_iff M dc ((h1 z).1 h).1).1 ((h1 z).1 h).2, fun h => by
      have hz : U1 M.toBase z := by
        jobtain ⟨t, e⟩ := h
        rw [e]
        exact (cd M dc t).2
      exact (h1 z).2 ⟨hz, (treeI_iff M dc hz).2 h⟩⟩
  refine ⟨x, U1.of_sub (b := bw M) fun z hz => ?_, h2⟩
  jobtain ⟨t, e⟩ := (h2 z).1 hz
  rw [e]
  exact cd_w M dc t

/-- **The set of the codes of the trees.** -/
def TREE : S := pick M dc (fun z => J (∃ t, z = (cd M dc t).1)) (tree_set M dc)

theorem mem_TREE (z : S) : M.mem z (TREE M dc) ↔ J (∃ t, z = (cd M dc t).1) :=
  pick_iff M dc _ (tree_set M dc) z

theorem TREE_U1 : U1 M.toBase (TREE M dc) := pick_U1 M dc _ (tree_set M dc)

theorem cd_TREE (t : T) : M.mem (cd M dc t).1 (TREE M dc) := (mem_TREE M dc _).2 (ret ⟨t, rfl⟩)

end Constructive
