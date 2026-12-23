/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.GroundOperations

/-!
# The evaluation at the shape `ty` is a set of `L`

Over the ground operations of `Constructive.Majorant.GroundOperations`.

* `Tables M A`: **the syntax as sets.** The states of the shape `ty` over the leaf names `A` have names
  `num q` in a set `N` of `U1`, the leaf names have names `numA a`, and three relations on the states are sets
  of `U1`: `RED` (the reduction `Red`), `NXT` (`Nx`), `BASE` (`Bs`). The names are injective under the
  modality. For `A := Nat` the relations are recursively enumerable relations on a countable syntax that does not
  mention the model.
* `stV V a`: the class at the leaf `a` that the set `V` (a valuation) gives: the union of the transitive sets
  `l` with `(numA a, l) ∈ V`.
* `ConsI V g`: the set `g` of pairs (state, set) is consistent; `EI V p`: the pair `p` is a member of a
  consistent set of `U1`. `F.cons`, `F.ei`: their formulas, with `sat_cons`, `sat_ei`.
* `EI_iff`: **for a pair `p` of the name of a state `q` and a set `x` of `U1`: `EI V p` iff `x` is a member of
  the class that `q` denotes at the leaves `stV V`.**
  - `EI_sound`: a consistent set of `U1` is a consistent relation of `Constructive.Majorant.HeadReduction`.
  - `EI_complete`: by induction on `∈`. The consistent set for `(q, x)` is cut out of `U1` by a formula
    (`F.gset`): the pairs `(m, y)` with `m ∈ N` and `y` in the stage of a bound of `x` that lie in some
    consistent set, and `p`. It is a subset of a set of `U1`, so it is in `U1` by `pow` for data. No
    derivation is chosen for the members of `x`.
* `ev_set`, `ev_set3`: **the evaluation is a set**: `{p ∈ U1 | EI V p}`, and the set of the triples
  `(V, (m, x))` for all valuations at once.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe v u

variable [Truth] {S : Type v} {B : Type u}

/-- **The syntax as sets of `U1`.** -/
structure Tables (M : Ground S B) (A : Type) where
  /-- The name of a state of the shape `ty`. -/
  num : Clo A .ty → S
  /-- The name of a leaf name. -/
  numA : A → S
  /-- A set that contains the names of the states. -/
  N : S
  /-- The reduction, the relation "is `nxt` of", the relation "is the leaf". -/
  RED : S
  NXT : S
  BASE : S
  N_U1 : U1 M.toBase N
  num_N : ∀ q, M.mem (num q) N
  numA_U1 : ∀ a, U1 M.toBase (numA a)
  RED_U1 : U1 M.toBase RED
  NXT_U1 : U1 M.toBase NXT
  BASE_U1 : U1 M.toBase BASE
  num_inj : ∀ q q', num q = num q' → J (q = q')
  numA_inj : ∀ a a', numA a = numA a' → J (a = a')
  red_iff : ∀ p, U1 M.toBase p → (M.mem p RED ↔ J (∃ q q', IsKp M p (num q) (num q') ∧ Red q q'))
  nxt_iff : ∀ p, U1 M.toBase p → (M.mem p NXT ↔ J (∃ q q', IsKp M p (num q) (num q') ∧ Nx q q'))
  base_iff : ∀ p, U1 M.toBase p → (M.mem p BASE ↔ J (∃ q a, IsKp M p (num q) (numA a) ∧ Bs q a))

variable (M : Ground S B) {A : Type} (tb : Tables M A)

namespace Tables

theorem num_U1 (q : Clo A .ty) : U1 M.toBase (tb.num q) := tb.N_U1.trans (tb.num_N q)

theorem dec_red {m m' : S} (hm : U1 M.toBase m) (hm' : U1 M.toBase m') (h : InR M tb.RED m m') :
    J (∃ q t, m = tb.num q ∧ m' = tb.num t ∧ Red q t) := by
  jobtain ⟨p, hp, hk, hmem⟩ := h
  jobtain ⟨q, t, hk', hr⟩ := (tb.red_iff p hp).1 hmem
  obtain ⟨e1, e2⟩ := kp_inj M hm hm' (tb.num_U1 M q) (tb.num_U1 M t) hk hk'
  exact ret ⟨q, t, e1, e2, hr⟩

theorem dec_nxt {m m' : S} (hm : U1 M.toBase m) (hm' : U1 M.toBase m') (h : InR M tb.NXT m m') :
    J (∃ q t, m = tb.num q ∧ m' = tb.num t ∧ Nx q t) := by
  jobtain ⟨p, hp, hk, hmem⟩ := h
  jobtain ⟨q, t, hk', hr⟩ := (tb.nxt_iff p hp).1 hmem
  obtain ⟨e1, e2⟩ := kp_inj M hm hm' (tb.num_U1 M q) (tb.num_U1 M t) hk hk'
  exact ret ⟨q, t, e1, e2, hr⟩

theorem dec_base {m a : S} (hm : U1 M.toBase m) (ha : U1 M.toBase a) (h : InR M tb.BASE m a) :
    J (∃ q a0, m = tb.num q ∧ a = tb.numA a0 ∧ Bs q a0) := by
  jobtain ⟨p, hp, hk, hmem⟩ := h
  jobtain ⟨q, a0, hk', hr⟩ := (tb.base_iff p hp).1 hmem
  obtain ⟨e1, e2⟩ := kp_inj M hm ha (tb.num_U1 M q) (tb.numA_U1 a0) hk hk'
  exact ret ⟨q, a0, e1, e2, hr⟩

theorem dec_red_num {q : Clo A .ty} {m' : S} (hm' : U1 M.toBase m') (h : InR M tb.RED (tb.num q) m') :
    J (∃ t, m' = tb.num t ∧ Red q t) := by
  jobtain ⟨q1, t, e1, e2, hr⟩ := tb.dec_red M (tb.num_U1 M q) hm' h
  jobtain rfl := tb.num_inj _ _ e1
  exact ret ⟨t, e2, hr⟩

theorem dec_nxt_num {q : Clo A .ty} {m' : S} (hm' : U1 M.toBase m') (h : InR M tb.NXT (tb.num q) m') :
    J (∃ t, m' = tb.num t ∧ Nx q t) := by
  jobtain ⟨q1, t, e1, e2, hr⟩ := tb.dec_nxt M (tb.num_U1 M q) hm' h
  jobtain rfl := tb.num_inj _ _ e1
  exact ret ⟨t, e2, hr⟩

theorem dec_base_num {q : Clo A .ty} {a : S} (ha : U1 M.toBase a) (h : InR M tb.BASE (tb.num q) a) :
    J (∃ a0, a = tb.numA a0 ∧ Bs q a0) := by
  jobtain ⟨q1, a0, e1, e2, hr⟩ := tb.dec_base M (tb.num_U1 M q) ha h
  jobtain rfl := tb.num_inj _ _ e1
  exact ret ⟨a0, e2, hr⟩

theorem enc_red {q t : Clo A .ty} (h : Red q t) : InR M tb.RED (tb.num q) (tb.num t) := by
  obtain ⟨p, hp, hk⟩ := exists_kp M (tb.num_U1 M q) (tb.num_U1 M t)
  exact ret ⟨p, hp, hk, (tb.red_iff p hp).2 (ret ⟨q, t, hk, h⟩)⟩

theorem enc_nxt {q t : Clo A .ty} (h : Nx q t) : InR M tb.NXT (tb.num q) (tb.num t) := by
  obtain ⟨p, hp, hk⟩ := exists_kp M (tb.num_U1 M q) (tb.num_U1 M t)
  exact ret ⟨p, hp, hk, (tb.nxt_iff p hp).2 (ret ⟨q, t, hk, h⟩)⟩

theorem enc_base {q : Clo A .ty} {a : A} (h : Bs q a) : InR M tb.BASE (tb.num q) (tb.numA a) := by
  obtain ⟨p, hp, hk⟩ := exists_kp M (tb.num_U1 M q) (tb.numA_U1 a)
  exact ret ⟨p, hp, hk, (tb.base_iff p hp).2 (ret ⟨q, a, hk, h⟩)⟩

end Tables

/-- **The class at the leaf `a` that the valuation `V` gives.** -/
def stV (V : S) (a : A) : SCls M.toBase where
  P z := J (∃ l, U1 M.toBase l ∧ (InR M V (tb.numA a) l ∧ (Tr M l ∧ M.mem z l)))
  cl _ := inferInstanceAs (Closed (J _))
  trans z w hz hw := by
    jobtain ⟨l, hl, hin, htr, hzl⟩ := hz
    exact ret ⟨l, hl, hin, htr, htr z (hl.trans hzl) hzl w ((hl.trans hzl).trans hw) hw⟩

/-! ## Consistent sets -/

/-- **The justification of the pair of the name `m` and the set `x`**, with the set `g` for the members. -/
def ClauseI (V g m x : S) : Prop :=
  J (∃ m', U1 M.toBase m' ∧ (InR M tb.RED m m' ∧ J (
    J (∃ a, U1 M.toBase a ∧ (InR M tb.BASE m' a ∧
      J (∃ l, U1 M.toBase l ∧ (InR M V a l ∧ (Tr M l ∧ M.mem x l))))) ∨
    J (∃ m'', U1 M.toBase m'' ∧ (InR M tb.NXT m' m'' ∧
      ∀ z, U1 M.toBase z → (M.mem z x → InR M g m'' z))))))

/-- **The set `g` is consistent.** -/
def ConsI (V g : S) : Prop :=
  ∀ p, U1 M.toBase p → (M.mem p g →
    J (∃ m, U1 M.toBase m ∧ J (∃ x, U1 M.toBase x ∧ (IsKp M p m x ∧ ClauseI M tb V g m x))))

/-- **The pair `p` is a member of a consistent set of `U1`.** -/
def EI (V p : S) : Prop := J (∃ g, U1 M.toBase g ∧ (ConsI M tb V g ∧ M.mem p g))

instance (V g m x : S) : Closed (ClauseI M tb V g m x) := inferInstanceAs (Closed (J _))
instance (V p : S) : Closed (EI M tb V p) := inferInstanceAs (Closed (J _))

namespace F

def clause (m x V g RED NXT BASE : Nat) : Form :=
  .ex (.and (inR (RED + 1) (m + 1) 0)
    (.or
      (.ex (.and (inR (BASE + 2) 1 0)
        (.ex (.and (inR (V + 3) 1 0) (.and (tr 0) (.mem (x + 3) 0))))))
      (.ex (.and (inR (NXT + 2) 1 0)
        (.all (.imp (.mem 0 (x + 3)) (inR (g + 3) 1 0)))))))

def cons (V g RED NXT BASE : Nat) : Form :=
  .all (.imp (.mem 0 (g + 1))
    (.ex (.ex (.and (kp 2 1 0) (clause 1 0 (V + 3) (g + 3) (RED + 3) (NXT + 3) (BASE + 3))))))

def ei (p V RED NXT BASE : Nat) : Form :=
  .ex (.and (cons (V + 1) 0 (RED + 1) (NXT + 1) (BASE + 1)) (.mem (p + 1) 0))

/-- The consistent set of `EI_complete`, over the variables `z, p, V, N, T, RED, NXT, BASE`. -/
def gset : Form :=
  .or (.eq 0 1) (.and (ei 0 2 5 6 7) (.ex (.and (.mem 0 4) (.ex (.and (.mem 0 6) (kp 2 1 0))))))

end F

section Sat

variable {v : List S}

theorem sat_clause {m x V g RED NXT BASE : Nat} {xm xx xV xg : S} (hm : v[m]? = some xm)
    (hx : v[x]? = some xx) (hV : v[V]? = some xV) (hg : v[g]? = some xg) (hR : v[RED]? = some tb.RED)
    (hN : v[NXT]? = some tb.NXT) (hB : v[BASE]? = some tb.BASE) :
    SatR (U1 M.toBase) M.mem Eq (F.clause m x V g RED NXT BASE) v ↔ ClauseI M tb xV xg xm xx :=
  jex_congr fun m' _ => and_congr (sat_inR M (look_s m' hR) (look_s m' hm) (look_z m' v))
    ((SatR_or _ _ _).trans (J_congr (or_congr
      (jex_congr fun a _ =>
        and_congr (sat_inR M (look_s a (look_s m' hB)) (look_s a (look_z m' v)) (look_z a _))
          (jex_congr fun l _ =>
            and_congr (sat_inR M (look_s l (look_s a (look_s m' hV))) (look_s l (look_z a _)) (look_z l _))
              (and_congr (sat_tr M (look_z l _))
                (SatR_mem_at (look_s l (look_s a (look_s m' hx))) (look_z l _)))))
      (jex_congr fun m'' _ =>
        and_congr (sat_inR M (look_s m'' (look_s m' hN)) (look_s m'' (look_z m' v)) (look_z m'' _))
          ((SatR_all _ _).trans (forall_congr' fun z => imp_congr Iff.rfl
            ((SatR_imp _ _ _).trans
              (imp_congr (SatR_mem_at (look_z z _) (look_s z (look_s m'' (look_s m' hx))))
                (sat_inR M (look_s z (look_s m'' (look_s m' hg))) (look_s z (look_z m'' _))
                  (look_z z _))))))))))

theorem sat_cons {V g RED NXT BASE : Nat} {xV xg : S} (hV : v[V]? = some xV) (hg : v[g]? = some xg)
    (hR : v[RED]? = some tb.RED) (hN : v[NXT]? = some tb.NXT) (hB : v[BASE]? = some tb.BASE) :
    SatR (U1 M.toBase) M.mem Eq (F.cons V g RED NXT BASE) v ↔ ConsI M tb xV xg :=
  (SatR_all _ _).trans (forall_congr' fun p => imp_congr Iff.rfl
    ((SatR_imp _ _ _).trans (imp_congr (SatR_mem_at (look_z p v) (look_s p hg))
      (jex_congr fun m _ => jex_congr fun x _ =>
        and_congr (sat_kp M (look_s x (look_s m (look_z p v))) (look_s x (look_z m _)) (look_z x _))
          (sat_clause M tb (look_s x (look_z m _)) (look_z x _) (look_s x (look_s m (look_s p hV)))
            (look_s x (look_s m (look_s p hg))) (look_s x (look_s m (look_s p hR)))
            (look_s x (look_s m (look_s p hN))) (look_s x (look_s m (look_s p hB))))))))

theorem sat_ei {p V RED NXT BASE : Nat} {xp xV : S} (hp : v[p]? = some xp) (hV : v[V]? = some xV)
    (hR : v[RED]? = some tb.RED) (hN : v[NXT]? = some tb.NXT) (hB : v[BASE]? = some tb.BASE) :
    SatR (U1 M.toBase) M.mem Eq (F.ei p V RED NXT BASE) v ↔ EI M tb xV xp :=
  jex_congr fun g _ => and_congr
    (sat_cons M tb (look_s g hV) (look_z g v) (look_s g hR) (look_s g hN) (look_s g hB))
    (SatR_mem_at (look_s g hp) (look_z g v))

end Sat

/-- The members of the consistent set of `EI_complete`. -/
def GI (V p T z : S) : Prop :=
  J (z = p ∨ (EI M tb V z ∧
    J (∃ m, U1 M.toBase m ∧ (M.mem m tb.N ∧ J (∃ y, U1 M.toBase y ∧ (M.mem y T ∧ IsKp M z m y))))))

theorem sat_gset (z p V T : S) (rest : List S) :
    SatR (U1 M.toBase) M.mem Eq F.gset (z :: p :: V :: tb.N :: T :: tb.RED :: tb.NXT :: tb.BASE :: rest) ↔
      GI M tb V p T z := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  exact (SatR_or _ _ _).trans (J_congr (or_congr (SatR_eq_at rfl rfl)
    (and_congr (sat_ei M tb rfl rfl rfl rfl rfl)
      (jex_congr fun m _ => and_congr (SatR_mem_at rfl rfl)
        (jex_congr fun y _ => and_congr (SatR_mem_at rfl rfl) (sat_kp M rfl rfl rfl))))))

/-! ## A consistent set of `U1` is a consistent relation -/

theorem EI_sound {V : S} {q : Clo A .ty} {x p : S} (hx : U1 M.toBase x) (hp : U1 M.toBase p)
    (hk : IsKp M p (tb.num q) x) (h : EI M tb V p) : EvC M.toBase (stV M tb V) q x := by
  jobtain ⟨g, _, hc, hpg⟩ := h
  refine cons_sound M.toBase (stV M tb V) M.wf
    (g := fun q x => U1 M.toBase x ∧ InR M g (tb.num q) x) ?_ x q ⟨hx, ret ⟨p, hp, hk, hpg⟩⟩
  intro q x ⟨hx, hin⟩
  jobtain ⟨p, hp, hk, hpg⟩ := hin
  jobtain ⟨m, hm, h1⟩ := hc p hp hpg
  jobtain ⟨x', hx', hk', hcl⟩ := h1
  obtain ⟨e1, e2⟩ := kp_inj M hm hx' (tb.num_U1 M q) hx hk' hk
  rw [e1, e2] at hcl
  jobtain ⟨m', hm', hred, hor⟩ := hcl
  jobtain ⟨t, e3, hr⟩ := tb.dec_red_num M hm' hred
  rw [e3] at hor
  jcases hor with hb | hn
  · jobtain ⟨a, ha, hbase, hl⟩ := hb
    jobtain ⟨a0, e4, hbs⟩ := tb.dec_base_num M ha hbase
    rw [e4] at hl
    exact ret ⟨t, hr, Or.inl ⟨a0, hbs, hl⟩⟩
  · jobtain ⟨m'', hm'', hnxt, hall⟩ := hn
    jobtain ⟨t', e4, hnx⟩ := tb.dec_nxt_num M hm'' hnxt
    rw [e4] at hall
    exact ret ⟨t, hr, Or.inr ⟨t', hnx, fun z hz => ⟨hx.trans hz, hall z (hx.trans hz) hz⟩⟩⟩

/-! ## The evaluation is a member of a consistent set of `U1` -/

/-- The justification is monotone in the set, for the pairs whose first component is in `N`. -/
theorem ClauseI.mono {V g1 g m x : S} (h : ClauseI M tb V g1 m x)
    (hmono : ∀ m'' z, U1 M.toBase m'' → U1 M.toBase z → M.mem m'' tb.N → M.mem z x → InR M g1 m'' z →
      InR M g m'' z) : ClauseI M tb V g m x := by
  jobtain ⟨m', hm', hred, hor⟩ := h
  refine ret ⟨m', hm', hred, ?_⟩
  jcases hor with hb | hn
  · exact ret (Or.inl hb)
  · jobtain ⟨m'', hm'', hnxt, hall⟩ := hn
    jobtain ⟨t, t', _, e, _⟩ := tb.dec_nxt M hm' hm'' hnxt
    exact ret (Or.inr (ret ⟨m'', hm'', hnxt, fun z hz hzx =>
      hmono m'' z hm'' hz (e ▸ tb.num_N t') hzx (hall z hz hzx)⟩))

theorem EI_complete {V : S} (hV : U1 M.toBase V) (x : S) : ∀ (q : Clo A .ty) (p : S), U1 M.toBase x →
    U1 M.toBase p → IsKp M p (tb.num q) x → EvC M.toBase (stV M tb V) q x → EI M tb V p := by
  refine M.wf.induction (C := fun x => ∀ (q : Clo A .ty) (p : S), U1 M.toBase x → U1 M.toBase p →
    IsKp M p (tb.num q) x → EvC M.toBase (stV M tb V) q x → EI M tb V p) x ?_
  intro x ih q p hx hp hk hev
  jobtain ⟨bx, hbx⟩ := hx
  jobtain ⟨bN, hbN⟩ := tb.N_U1
  jobtain ⟨bp, hbp⟩ := hp
  have hT : U1 M.toBase (M.stS (M.sup2 bx bN)) := M.stS_U1 _
  obtain ⟨g, hg0⟩ := M.sep' F.gset [p, V, tb.N, M.stS (M.sup2 bx bN), tb.RED, tb.NXT, tb.BASE]
    (all_cons hp (all_cons hV (all_cons tb.N_U1 (all_cons hT (all_cons tb.RED_U1 (all_cons tb.NXT_U1
      (all_cons tb.BASE_U1 all_nil)))))))
  have hg : ∀ z, M.mem z g ↔ U1 M.toBase z ∧ GI M tb V p (M.stS (M.sup2 bx bN)) z := fun z =>
    (hg0 z).trans (and_congr Iff.rfl (sat_gset M tb z p V _ []))
  -- the set is in `U1`, by `pow` for data
  have hgU : U1 M.toBase g := by
    refine U1.of_sub (b := M.sup2 bp (M.nxt (M.nxt (M.sup2 bx bN)))) fun z hz => ?_
    obtain ⟨hzU, hz⟩ := (hg z).1 hz
    jcases hz with e | ⟨_, hd⟩
    · exact e ▸ M.sup2_l _ _ _ hbp
    · jobtain ⟨m, _, hmN, hd⟩ := hd
      jobtain ⟨y, _, hyT, hkz⟩ := hd
      exact M.sup2_r _ _ _ (kp_inSt M hzU hkz (M.sup2_r _ _ _ (M.st_trans _ _ _ hbN hmN))
        ((M.stS_iff _ _).1 hyT))
  -- the set is consistent
  have hcons : ConsI M tb V g := by
    intro p' hp' hp'g
    obtain ⟨_, hGI⟩ := (hg p').1 hp'g
    jcases hGI with e | ⟨hei, hd⟩
    · rw [e]
      refine ret ⟨tb.num q, tb.num_U1 M q, ret ⟨x, hx, hk, ?_⟩⟩
      jobtain ⟨t, hr, ht⟩ := (den_iff_fin M.toBase (stV M tb V) q x).1 hev
      refine ret ⟨tb.num t, tb.num_U1 M t, tb.enc_red M hr, ?_⟩
      rcases ht with ⟨a, hbs, hxa⟩ | ⟨t', hnx, hall⟩
      · exact ret (Or.inl (ret ⟨tb.numA a, tb.numA_U1 a, tb.enc_base M hbs, hxa⟩))
      · refine ret (Or.inr (ret ⟨tb.num t', tb.num_U1 M t', tb.enc_nxt M hnx, fun z hz hzx => ?_⟩))
        obtain ⟨pz, hpz, hkz⟩ := exists_kp M (tb.num_U1 M t') hz
        have hei : EI M tb V pz := ih z hzx t' pz hz hpz hkz (hall z hzx)
        exact ret ⟨pz, hpz, hkz, (hg pz).2 ⟨hpz, ret (Or.inr ⟨hei, ret ⟨tb.num t', tb.num_U1 M t',
          tb.num_N t', ret ⟨z, hz, (M.stS_iff _ _).2 (M.sup2_l _ _ _ (M.st_trans _ _ _ hbx hzx)),
            hkz⟩⟩⟩)⟩⟩
    · jobtain ⟨g1, hg1, hc1, hm1⟩ := hei
      jobtain ⟨m0, hm0, _, hd⟩ := hd
      jobtain ⟨y, hy, hyT, hk0⟩ := hd
      jobtain ⟨m, hm, h1⟩ := hc1 p' hp' hm1
      jobtain ⟨x1, hx1, hk1, hcl⟩ := h1
      obtain ⟨_, e2⟩ := kp_inj M hm hx1 hm0 hy hk1 hk0
      refine ret ⟨m, hm, ret ⟨x1, hx1, hk1, ClauseI.mono M tb hcl fun m'' z hm'' hz hmN hzx hin1 => ?_⟩⟩
      jobtain ⟨pz, hpz, hkz, hpzg1⟩ := hin1
      have hzT : M.mem z (M.stS (M.sup2 bx bN)) :=
        (M.stS_iff _ _).2 (M.st_trans _ _ _ ((M.stS_iff _ _).1 hyT) (e2 ▸ hzx))
      exact ret ⟨pz, hpz, hkz, (hg pz).2 ⟨hpz, ret (Or.inr ⟨ret ⟨g1, hg1, hc1, hpzg1⟩,
        ret ⟨m'', hm'', hmN, ret ⟨z, hz, hzT, hkz⟩⟩⟩)⟩⟩
  exact ret ⟨g, hgU, hcons, (hg p).2 ⟨hp, ret (Or.inl rfl)⟩⟩

/-- **Membership in the evaluation.** For the pair `p` of the name of the state `q` and a set `x` of `U1`: `p` is a
member of a consistent set of `U1` iff `x` is a member of the class that `q` denotes, at the leaves that `V`
gives. -/
theorem EI_iff {V : S} (hV : U1 M.toBase V) {q : Clo A .ty} {x p : S} (hx : U1 M.toBase x)
    (hp : U1 M.toBase p) (hk : IsKp M p (tb.num q) x) : EI M tb V p ↔ EvC M.toBase (stV M tb V) q x :=
  ⟨EI_sound M tb hx hp hk, EI_complete M tb hV x q p hx hp hk⟩

/-! ## The evaluation is a set -/

/-- **The evaluation at the valuation `V` is a set**, cut out of `U1` by one formula with the parameters `V`
and the three tables. -/
theorem ev_set {V : S} (hV : U1 M.toBase V) : ∃ E : S, ∀ p, M.mem p E ↔ U1 M.toBase p ∧ EI M tb V p := by
  obtain ⟨E, hE⟩ := M.sep' (F.ei 0 1 2 3 4) [V, tb.RED, tb.NXT, tb.BASE]
    (all_cons hV (all_cons tb.RED_U1 (all_cons tb.NXT_U1 (all_cons tb.BASE_U1 all_nil))))
  exact ⟨E, fun p => (hE p).trans (and_congr Iff.rfl (sat_ei M tb rfl rfl rfl rfl rfl))⟩

/-- A triple of a valuation, a name and a set, with the pair of the last two in the evaluation. -/
def EI3 (t : S) : Prop :=
  J (∃ V, U1 M.toBase V ∧ J (∃ p, U1 M.toBase p ∧ (IsKp M t V p ∧ EI M tb V p)))

/-- **The evaluation at all valuations is one set**, with the three tables as the only parameters. -/
theorem ev_set3 : ∃ E : S, ∀ t, M.mem t E ↔ U1 M.toBase t ∧ EI3 M tb t := by
  obtain ⟨E, hE⟩ := M.sep' (.ex (.ex (.and (F.kp 2 1 0) (F.ei 0 1 3 4 5)))) [tb.RED, tb.NXT, tb.BASE]
    (all_cons tb.RED_U1 (all_cons tb.NXT_U1 (all_cons tb.BASE_U1 all_nil)))
  exact ⟨E, fun t => (hE t).trans (and_congr Iff.rfl
    (jex_congr fun V _ => jex_congr fun p _ =>
      and_congr (sat_kp M rfl rfl rfl) (sat_ei M tb rfl rfl rfl rfl rfl)))⟩

/-- **The members of the set of `ev_set3`.** There is a set `E` such that for every valuation `V` of `U1`, state
`q` and set `x` of `U1`: the triple `(V, (num q, x))` is a member of `E` iff `x` is a member of the class of `q`
at `V`. -/
theorem ev_set_spec : ∃ E : S, ∀ (V : S), U1 M.toBase V → ∀ (q : Clo A .ty) (x p t : S), U1 M.toBase x →
    U1 M.toBase p → U1 M.toBase t → IsKp M p (tb.num q) x → IsKp M t V p →
    (M.mem t E ↔ EvC M.toBase (stV M tb V) q x) := by
  obtain ⟨E, hE⟩ := ev_set3 M tb
  refine ⟨E, fun V hV q x p t hx hp ht hk hkt => ?_⟩
  rw [hE t]
  constructor
  · rintro ⟨_, h⟩
    jobtain ⟨V', hV', h⟩ := h
    jobtain ⟨p', hp', hkt', hei⟩ := h
    obtain ⟨e1, e2⟩ := kp_inj M hV' hp' hV hp hkt' hkt
    rw [e1, e2] at hei
    exact EI_sound M tb hx hp hk hei
  · intro h
    exact ⟨ht, ret ⟨V, hV, ret ⟨p, hp, hkt, EI_complete M tb hV x q p hx hp hk h⟩⟩⟩

end Constructive
