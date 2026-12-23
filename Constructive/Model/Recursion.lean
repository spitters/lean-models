/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.Quotient

/-!
# The rule of definability of the recursion on the numbers

`recV z s n` is `recN nu z s k` at `n = nu k`. Under an environment the recursion is the application of one
set `H`: the union of the **attempts**, the sets `f` of triples `((d, m), v)` inside a set `Bd` such that
a triple at `m = emp` has the value of `z`, and a triple at `suc m` has the value of `s` at a triple of `f` at
`m`.

* `rec_set`: under `PowS`, the union of the attempts inside a set is a set (one separation; `PowS` gives one
  stage that contains all these attempts).
* `rec_app`: `app H (d, nu k) = recN nu z s k`, by induction on `k : Nat`.
* `dt_extE`: a binder, with the environment of the extension (so that it can be iterated).
* `TowerCore.dt_rec`: the recursion is a definable term.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

attribute [local instance] uEqCl

/-- The numerals. -/
abbrev TowerCore.nu (k : Nat) : U o := itr c.suc c.emp k

theorem TowerCore.pr_ne_emp (a b : U o) (h : c.pr a b = c.emp) : J False := by
  have hk := prU_spec o c.unb a b
  jobtain ⟨u, _, hk⟩ := hk
  jobtain ⟨t, _, hp⟩ := hk
  have hm : U.mem o u (c.pr a b) := (hp u).2 (ret (Or.inl rfl))
  rw [h] at hm
  exact c.mem_emp _ hm

/-! ## Attempts -/

/-- **`f` is an attempt**: its triples at `emp` have the values of `GZ`, its triples at `suc m` have the value
of `GS` at a triple of `f` at `m`. -/
def TowerCore.Att (GZ GS f : U o) : Prop :=
  (∀ d v, U.mem o (c.pr (c.pr d c.emp) v) f → U.mem o (c.pr d v) GZ) ∧
    ∀ d m v, U.mem o (c.pr (c.pr d (c.suc m)) v) f →
      J (∃ v', U.mem o (c.pr (c.pr d m) v') f ∧ U.mem o (c.pr (c.pr (c.pr d m) v') v) GS)

/-- The formula of the attempts inside `Bd` that contain `t`, with the valuation `f, t, Bd, GZ, GS, emp`. -/
def recF : Form :=
  .and (.mem 1 0) (.and (.all (.imp (.mem 0 1) (.mem 0 3)))
    (.and (.all (.all (.all (.all (.imp (F.kp 1 3 9) (.imp (F.kp 0 1 2) (.imp (.mem 0 4) (F.inR 7 3 2))))))))
      (.all (.all (.all (.all (.all (.all (.imp (F.kp 2 11 4) (.imp (F.kp 1 5 2) (.imp (F.kp 0 1 3)
        (.imp (.mem 0 6) (.ex (.ex (.ex (.and (F.kp 1 8 7) (.and (F.kp 0 1 2)
          (.and (.mem 0 9) (F.inR 13 0 6)))))))))))))))))))

theorem TowerCore.sat_recF (v2 : HasUC.Val W) {f t Bd GZ GS : U o} (ef : U.stageLt o v2 f)
    (eGZ : U.stageLt o v2 GZ) (eGS : U.stageLt o v2 GS) (ee : U.stageLt o v2 c.emp) :
    SatR (U.stageLt o v2) (U.mem o) Eq recF (f :: t :: [Bd, GZ, GS, c.emp]) ↔
      U.mem o t f ∧ (∀ p, U.mem o p f → U.mem o p Bd) ∧ c.Att GZ GS f := by
  show SatR (U.stageLt o v2) (U.mem o) Eq (.mem 1 0) (f :: t :: [Bd, GZ, GS, c.emp]) ∧
    SatR (U.stageLt o v2) (U.mem o) Eq (.all (.imp (.mem 0 1) (.mem 0 3))) (f :: t :: [Bd, GZ, GS, c.emp]) ∧
    SatR (U.stageLt o v2) (U.mem o) Eq
      (.all (.all (.all (.all (.imp (F.kp 1 3 9) (.imp (F.kp 0 1 2) (.imp (.mem 0 4) (F.inR 7 3 2))))))))
      (f :: t :: [Bd, GZ, GS, c.emp]) ∧
    SatR (U.stageLt o v2) (U.mem o) Eq
      (.all (.all (.all (.all (.all (.all (.imp (F.kp 2 11 4) (.imp (F.kp 1 5 2) (.imp (F.kp 0 1 3)
        (.imp (.mem 0 6) (.ex (.ex (.ex (.and (F.kp 1 8 7) (.and (F.kp 0 1 2)
          (.and (.mem 0 9) (F.inR 13 0 6)))))))))))))))))
      (f :: t :: [Bd, GZ, GS, c.emp]) ↔ _
  rw [SatR_mem_at (a := t) (b := f) rfl rfl]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · rw [SatR_all]
    exact forall_congr' fun p => ⟨fun H hp => (SatR_mem_at (a := p) (b := Bd) rfl rfl).1
        ((SatR_imp _ _ _).1 (H (U.trans_stage o ef hp)) ((SatR_mem_at (a := p) (b := f) rfl rfl).2 hp)),
      fun H _ => (SatR_imp _ _ _).2 fun hp => (SatR_mem_at (a := p) (b := Bd) rfl rfl).2
        (H ((SatR_mem_at (a := p) (b := f) rfl rfl).1 hp))⟩
  · constructor
    · intro H d v hm
      have ep : U.stageLt o v2 (c.pr (c.pr d c.emp) v) := U.trans_stage o ef hm
      have ek : U.stageLt o v2 (c.pr d c.emp) := (kp_st o (prU_spec o c.unb (c.pr d c.emp) v) ep).1
      have ev : U.stageLt o v2 v := (kp_st o (prU_spec o c.unb (c.pr d c.emp) v) ep).2
      have ed : U.stageLt o v2 d := (kp_st o (prU_spec o c.unb d c.emp) ek).1
      have H1 := (SatR_all _ _).1 ((SatR_all _ _).1 ((SatR_all _ _).1 ((SatR_all _ _).1 H d ed) v ev) _ ek) _ ep
      exact (c.sat_inR v2 (f := GZ) (y := d) (z := v) rfl rfl rfl eGZ ed ev).1
        ((SatR_imp _ _ _).1 ((SatR_imp _ _ _).1 ((SatR_imp _ _ _).1 H1
          ((sat_prU o c.data v2 c.unb (x := c.pr d c.emp) (e := d) (y := c.emp) rfl rfl rfl ek ed ee).2 rfl))
          ((sat_prU o c.data v2 c.unb (x := c.pr (c.pr d c.emp) v) (e := c.pr d c.emp) (y := v) rfl rfl rfl
            ep ek ev).2 rfl))
          ((SatR_mem_at (a := c.pr (c.pr d c.emp) v) (b := f) rfl rfl).2 hm))
    · intro h0
      refine (SatR_all _ _).2 fun d ed => (SatR_all _ _).2 fun v ev => (SatR_all _ _).2 fun k ek =>
        (SatR_all _ _).2 fun p ep => (SatR_imp _ _ _).2 fun h1 => (SatR_imp _ _ _).2 fun h2 =>
          (SatR_imp _ _ _).2 fun h3 => ?_
      have e1 : k = c.pr d c.emp :=
        (sat_prU o c.data v2 c.unb (x := k) (e := d) (y := c.emp) rfl rfl rfl ek ed ee).1 h1
      have e2 : p = c.pr k v := (sat_prU o c.data v2 c.unb (x := p) (e := k) (y := v) rfl rfl rfl ep ek ev).1 h2
      have h3' : U.mem o p f := (SatR_mem_at (a := p) (b := f) rfl rfl).1 h3
      rw [e2, e1] at h3'
      exact (c.sat_inR v2 (f := GZ) (y := d) (z := v) rfl rfl rfl eGZ ed ev).2 (h0 d v h3')
  · constructor
    · intro H d m v hm
      have ep : U.stageLt o v2 (c.pr (c.pr d (c.suc m)) v) := U.trans_stage o ef hm
      have ek : U.stageLt o v2 (c.pr d (c.suc m)) := (kp_st o (prU_spec o c.unb (c.pr d (c.suc m)) v) ep).1
      have ev : U.stageLt o v2 v := (kp_st o (prU_spec o c.unb (c.pr d (c.suc m)) v) ep).2
      have ed : U.stageLt o v2 d := (kp_st o (prU_spec o c.unb d (c.suc m)) ek).1
      have esm : U.stageLt o v2 (c.suc m) := (kp_st o (prU_spec o c.unb d (c.suc m)) ek).2
      have em : U.stageLt o v2 m := (kp_st o (prU_spec o c.unb c.emp m) esm).2
      have H1 := (SatR_all _ _).1 ((SatR_all _ _).1 ((SatR_all _ _).1 ((SatR_all _ _).1 ((SatR_all _ _).1
        ((SatR_all _ _).1 H d ed) m em) v ev) _ esm) _ ek) _ ep
      have H2 := (SatR_imp _ _ _).1 ((SatR_imp _ _ _).1 ((SatR_imp _ _ _).1 ((SatR_imp _ _ _).1 H1
        ((sat_prU o c.data v2 c.unb (x := c.suc m) (e := c.emp) (y := m) rfl rfl rfl esm ee em).2 rfl))
        ((sat_prU o c.data v2 c.unb (x := c.pr d (c.suc m)) (e := d) (y := c.suc m) rfl rfl rfl ek ed esm).2 rfl))
        ((sat_prU o c.data v2 c.unb (x := c.pr (c.pr d (c.suc m)) v) (e := c.pr d (c.suc m)) (y := v)
          rfl rfl rfl ep ek ev).2 rfl))
        ((SatR_mem_at (a := c.pr (c.pr d (c.suc m)) v) (b := f) rfl rfl).2 hm)
      have H2 : J (∃ v', U.stageLt o v2 v' ∧ J (∃ k', U.stageLt o v2 k' ∧ J (∃ p', U.stageLt o v2 p' ∧
          (SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 1 8 7)
              (p' :: k' :: v' :: c.pr (c.pr d (c.suc m)) v :: c.pr d (c.suc m) :: c.suc m :: v :: m :: d :: f ::
                t :: [Bd, GZ, GS, c.emp]) ∧
            SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 0 1 2)
              (p' :: k' :: v' :: c.pr (c.pr d (c.suc m)) v :: c.pr d (c.suc m) :: c.suc m :: v :: m :: d :: f ::
                t :: [Bd, GZ, GS, c.emp]) ∧
            SatR (U.stageLt o v2) (U.mem o) Eq (.mem 0 9)
              (p' :: k' :: v' :: c.pr (c.pr d (c.suc m)) v :: c.pr d (c.suc m) :: c.suc m :: v :: m :: d :: f ::
                t :: [Bd, GZ, GS, c.emp]) ∧
            SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 13 0 6)
              (p' :: k' :: v' :: c.pr (c.pr d (c.suc m)) v :: c.pr d (c.suc m) :: c.suc m :: v :: m :: d :: f ::
                t :: [Bd, GZ, GS, c.emp]))))) := H2
      jobtain ⟨v', ev', H2⟩ := H2
      jobtain ⟨k', ek', H2⟩ := H2
      jobtain ⟨p', ep', g1, g2, g3, g4⟩ := H2
      have e1 : k' = c.pr d m :=
        (sat_prU o c.data v2 c.unb (x := k') (e := d) (y := m) rfl rfl rfl ek' ed em).1 g1
      have e2 : p' = c.pr k' v' :=
        (sat_prU o c.data v2 c.unb (x := p') (e := k') (y := v') rfl rfl rfl ep' ek' ev').1 g2
      have h3 : U.mem o p' f := (SatR_mem_at (a := p') (b := f) rfl rfl).1 g3
      have h4 : U.mem o (c.pr p' v) GS :=
        (c.sat_inR v2 (f := GS) (y := p') (z := v) rfl rfl rfl eGS ep' ev).1 g4
      rw [e2, e1] at h3 h4
      exact ret ⟨v', h3, h4⟩
    · intro h1
      refine (SatR_all _ _).2 fun d ed => (SatR_all _ _).2 fun m em => (SatR_all _ _).2 fun v ev =>
        (SatR_all _ _).2 fun sm esm => (SatR_all _ _).2 fun k ek => (SatR_all _ _).2 fun p ep =>
          (SatR_imp _ _ _).2 fun g1 => (SatR_imp _ _ _).2 fun g2 => (SatR_imp _ _ _).2 fun g3 =>
            (SatR_imp _ _ _).2 fun g4 => ?_
      have e1 : sm = c.pr c.emp m :=
        (sat_prU o c.data v2 c.unb (x := sm) (e := c.emp) (y := m) rfl rfl rfl esm ee em).1 g1
      have e2 : k = c.pr d sm := (sat_prU o c.data v2 c.unb (x := k) (e := d) (y := sm) rfl rfl rfl ek ed esm).1 g2
      have e3 : p = c.pr k v := (sat_prU o c.data v2 c.unb (x := p) (e := k) (y := v) rfl rfl rfl ep ek ev).1 g3
      have hpf : U.mem o p f := (SatR_mem_at (a := p) (b := f) rfl rfl).1 g4
      rw [e3, e2, e1] at hpf
      jobtain ⟨v', hv'f, hGS⟩ := h1 d m v hpf
      have ep' : U.stageLt o v2 (c.pr (c.pr d m) v') := U.trans_stage o ef hv'f
      have ek' : U.stageLt o v2 (c.pr d m) := (kp_st o (prU_spec o c.unb (c.pr d m) v') ep').1
      have ev' : U.stageLt o v2 v' := (kp_st o (prU_spec o c.unb (c.pr d m) v') ep').2
      show J (∃ v', U.stageLt o v2 v' ∧ J (∃ k', U.stageLt o v2 k' ∧ J (∃ p', U.stageLt o v2 p' ∧
          (SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 1 8 7)
              (p' :: k' :: v' :: p :: k :: sm :: v :: m :: d :: f :: t :: [Bd, GZ, GS, c.emp]) ∧
            SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 0 1 2)
              (p' :: k' :: v' :: p :: k :: sm :: v :: m :: d :: f :: t :: [Bd, GZ, GS, c.emp]) ∧
            SatR (U.stageLt o v2) (U.mem o) Eq (.mem 0 9)
              (p' :: k' :: v' :: p :: k :: sm :: v :: m :: d :: f :: t :: [Bd, GZ, GS, c.emp]) ∧
            SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 13 0 6)
              (p' :: k' :: v' :: p :: k :: sm :: v :: m :: d :: f :: t :: [Bd, GZ, GS, c.emp])))))
      exact ret ⟨v', ev', ret ⟨c.pr d m, ek', ret ⟨c.pr (c.pr d m) v', ep',
        (sat_prU o c.data v2 c.unb (x := c.pr d m) (e := d) (y := m) rfl rfl rfl ek' ed em).2 rfl,
        (sat_prU o c.data v2 c.unb (x := c.pr (c.pr d m) v') (e := c.pr d m) (y := v') rfl rfl rfl
          ep' ek' ev').2 rfl,
        (SatR_mem_at (a := c.pr (c.pr d m) v') (b := f) rfl rfl).2 hv'f,
        (c.sat_inR v2 (f := GS) (y := c.pr (c.pr d m) v') (z := v) rfl rfl rfl eGS ep' ev).2 hGS⟩⟩⟩

/-- **Under `PowS`, the union of the attempts inside a set is a set.** -/
theorem TowerCore.rec_set (hP : PowS o) (Bd GZ GS : U o) :
    ∃ H : U o, ∀ t, U.mem o t H ↔
      J (∃ f, U.mem o t f ∧ (∀ p, U.mem o p f → U.mem o p Bd) ∧ c.Att GZ GS f) := by
  apply U.desc o fun t => J (∃ f, U.mem o t f ∧ (∀ p, U.mem o p f → U.mem o p Bd) ∧ c.Att GZ GS f)
  jobtain ⟨w, hw⟩ := c.stages [Bd, GZ, GS, c.emp]
  jobtain ⟨w', hw'⟩ := hP w
  jobtain ⟨v, hv1, hv2, _⟩ := o.val.exists_max w' w
  have upw : ∀ {x : U o}, U.stageLt o w x → U.stageLt o v x := fun hx => U.stageLt_mono o hv2 hx
  have hBd : U.stageLt o w Bd := hw Bd (by simp)
  have hGZ : U.stageLt o w GZ := hw GZ (by simp)
  have hGS : U.stageLt o w GS := hw GS (by simp)
  have he : U.stageLt o w c.emp := hw c.emp (by simp)
  obtain ⟨H, hH⟩ := U.sep o v (.ex recF) [Bd, GZ, GS, c.emp]
    (all_cons (upw hBd) (all_cons (upw hGZ) (all_cons (upw hGS) (all_cons (upw he) all_nil))))
  refine ret ⟨H, fun t => (hH t).trans ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩⟩
  · have h : J (∃ f, U.stageLt o v f ∧
        SatR (U.stageLt o v) (U.mem o) Eq recF (f :: t :: [Bd, GZ, GS, c.emp])) := h
    jobtain ⟨f, ef, h⟩ := h
    exact ret ⟨f, (c.sat_recF v ef (upw hGZ) (upw hGS) (upw he)).1 h⟩
  · jobtain ⟨f, htf, hsub, hatt⟩ := h
    have ef : U.stageLt o v f :=
      U.stageLt_mono o hv1 (hw' f fun p hp => U.trans_stage o hBd (hsub p hp))
    refine ⟨U.trans_stage o ef htf, ?_⟩
    show J (∃ f, U.stageLt o v f ∧
        SatR (U.stageLt o v) (U.mem o) Eq recF (f :: t :: [Bd, GZ, GS, c.emp]))
    exact ret ⟨f, ef, (c.sat_recF v ef (upw hGZ) (upw hGS) (upw he)).2 ⟨htf, hsub, hatt⟩⟩

/-- **The union of the attempts computes the recursion.** -/
theorem TowerCore.rec_app {Bd GZ GS H : U o}
    (hH : ∀ t, U.mem o t H ↔ J (∃ f, U.mem o t f ∧ (∀ p, U.mem o p f → U.mem o p Bd) ∧ c.Att GZ GS f))
    (z : U o) (sf : U o → U o → U o) (d : U o)
    (hz : ∀ v, U.mem o (c.pr d v) GZ → v = z) (hz' : U.mem o (c.pr d z) GZ)
    (hs : ∀ k v, U.mem o (c.pr (c.pr (c.pr d (c.nu k)) (recN c.nu z sf k)) v) GS →
      v = sf (c.nu k) (recN c.nu z sf k))
    (hs' : ∀ k, U.mem o (c.pr (c.pr (c.pr d (c.nu k)) (recN c.nu z sf k)) (sf (c.nu k) (recN c.nu z sf k))) GS)
    (hB : ∀ k, U.mem o (c.pr (c.pr d (c.nu k)) (recN c.nu z sf k)) Bd) (k : Nat) :
    c.app H (c.pr d (c.nu k)) = recN c.nu z sf k := by
  have uniq : ∀ f, c.Att GZ GS f → ∀ k v, U.mem o (c.pr (c.pr d (c.nu k)) v) f → v = recN c.nu z sf k := by
    intro f hf k
    induction k with
    | zero => exact fun v hm => hz v (hf.1 d v hm)
    | succ k ih =>
      intro v hm
      jobtain ⟨v', h1, h2⟩ := hf.2 d (c.nu k) v hm
      have e := ih v' h1
      subst e
      exact hs k v h2
  have exist : ∀ k, ∃ f, (∀ p, U.mem o p f → U.mem o p Bd) ∧ c.Att GZ GS f ∧
      U.mem o (c.pr (c.pr d (c.nu k)) (recN c.nu z sf k)) f := by
    intro k
    induction k with
    | zero =>
      obtain ⟨f, hf⟩ := up_ex o c.unb (c.pr (c.pr d c.emp) z) (c.pr (c.pr d c.emp) z)
      have hf' : ∀ x, U.mem o x f → x = c.pr (c.pr d c.emp) z := fun x hx => by
        jcases (hf x).1 hx with e | e
        · exact e
        · exact e
      refine ⟨f, fun p hp => ?_, ⟨fun d' v hm => ?_, fun d' m v hm => ?_⟩, (hf _).2 (ret (Or.inl rfl))⟩
      · rw [hf' p hp]
        exact hB 0
      · obtain ⟨e1, e2⟩ := prU_inj o c.unb (hf' _ hm)
        rw [(prU_inj o c.unb e1).1, e2]
        exact hz'
      · exact absurd' (c.pr_ne_emp c.emp m (prU_inj o c.unb (prU_inj o c.unb (hf' _ hm)).1).2)
    | succ k ih =>
      obtain ⟨f, hsub, hatt, hk⟩ := ih
      obtain ⟨g, hg⟩ := up_ex o c.unb (c.pr (c.pr d (c.nu (k + 1))) (recN c.nu z sf (k + 1)))
        (c.pr (c.pr d (c.nu (k + 1))) (recN c.nu z sf (k + 1)))
      have hg' : ∀ x, U.mem o x g → x = c.pr (c.pr d (c.nu (k + 1))) (recN c.nu z sf (k + 1)) := fun x hx => by
        jcases (hg x).1 hx with e | e
        · exact e
        · exact e
      obtain ⟨f', hf'⟩ := c.un_ex f g
      refine ⟨f', fun p hp => ?_, ⟨fun d' v hm => ?_, fun d' m v hm => ?_⟩,
        (hf' _).2 (ret (Or.inr ((hg _).2 (ret (Or.inl rfl)))))⟩
      · jcases (hf' p).1 hp with h | h
        · exact hsub p h
        · rw [hg' p h]
          exact hB (k + 1)
      · jcases (hf' _).1 hm with h | h
        · exact hatt.1 d' v h
        · exact absurd' (c.pr_ne_emp c.emp (c.nu k)
            (prU_inj o c.unb (prU_inj o c.unb (hg' _ h)).1).2.symm)
      · jcases (hf' _).1 hm with h | h
        · jobtain ⟨v', a1, a2⟩ := hatt.2 d' m v h
          exact ret ⟨v', (hf' _).2 (ret (Or.inl a1)), a2⟩
        · obtain ⟨e1, e2⟩ := prU_inj o c.unb (hg' _ h)
          obtain ⟨e3, e4⟩ := prU_inj o c.unb e1
          have e5 : m = c.nu k := (prU_inj o c.unb e4).2
          subst e3
          subst e5
          subst e2
          exact ret ⟨recN c.nu z sf k, (hf' _).2 (ret (Or.inl hk)), hs' k⟩
  obtain ⟨f, hsub, hatt, hk⟩ := exist k
  exact c.app_of_fun (fun z' hz' => by
    jobtain ⟨f', htf, _, hatt'⟩ := (hH _).1 hz'
    exact uniq f' hatt' k z' htf) ((hH _).2 (ret ⟨f, hk, hsub, hatt⟩))

/-! ## A binder, with its environment -/

/-- **A binder**: the set of the pairs `(d, a)` with `a` in `A (ε d)`, the environments on it, and the graphs
of the variables of the extended environment. -/
theorem TowerCore.dt_extE {E : Type u} {V : (E → U o) → Prop} {A : E → U o} (hA : c.DT V A)
    (D : U o) (ε : El (U.mem o) D → E) (hv : ∀ v, V v → c.Rep D fun d => v (ε d)) :
    ∃ (D' : U o) (ε' : El (U.mem o) D' → Ext (U.mem o) A),
      (∀ p, U.mem o p D' ↔ J (∃ d : El (U.mem o) D, ∃ a, U.mem o a (A (ε d)) ∧ p = c.pr d.1 a)) ∧
      (∀ v, extV (U.mem o) V A v → c.Rep D' fun q => v (ε' q)) ∧
      ∀ (d : El (U.mem o) D) (a : U o) (h : U.mem o (c.pr d.1 a) D'), (ε' ⟨c.pr d.1 a, h⟩).1 = (ε d, a) := by
  obtain ⟨D', hD'⟩ := c.sig_ex (hA D ε hv)
  have h1 : ∀ q : El (U.mem o) D', U.mem o (fstU o c.unb q.1) D := fun q => by
    jobtain ⟨d, a, _, e⟩ := (hD' _).1 q.2
    rw [e, fstU_pr]
    exact d.2
  have h2 : ∀ q : El (U.mem o) D', U.mem o (sndU o c.unb q.1) (A (ε ⟨fstU o c.unb q.1, h1 q⟩)) := fun q => by
    jobtain ⟨d, a, ha, e⟩ := (hD' _).1 q.2
    have key : ∀ (x : U o) (hx : U.mem o (fstU o c.unb x) D), x = c.pr d.1 a →
        U.mem o (sndU o c.unb x) (A (ε ⟨fstU o c.unb x, hx⟩)) := by
      intro x hx ex
      subst ex
      have ed : (⟨fstU o c.unb (c.pr d.1 a), hx⟩ : El (U.mem o) D) = d := Subtype.ext (fstU_pr o c.unb _ _)
      rw [ed, sndU_pr]
      exact ha
    exact key q.1 (h1 q) e
  refine ⟨D', fun q => ⟨(ε ⟨fstU o c.unb q.1, h1 q⟩, sndU o c.unb q.1), h2 q⟩, hD', ?_, ?_⟩
  · rintro v (hv1 | ⟨v0, hV, hv0⟩)
    · have e : (fun q : El (U.mem o) D' =>
          v ⟨(ε ⟨fstU o c.unb q.1, h1 q⟩, sndU o c.unb q.1), h2 q⟩) = fun q => sndU o c.unb q.1 :=
        funext fun q => hv1 _
      rw [e]
      exact c.rep_snd (c.rep_id D')
    · obtain ⟨G0, hG0⟩ := hv v0 hV
      have e : (fun q : El (U.mem o) D' =>
          v ⟨(ε ⟨fstU o c.unb q.1, h1 q⟩, sndU o c.unb q.1), h2 q⟩) = fun q => c.app G0 (fstU o c.unb q.1) :=
        funext fun q => by
          rw [hv0]
          exact (c.app_graph hG0 ⟨_, h1 q⟩).symm
      rw [e]
      exact c.rep_app (c.rep_const D' G0) (c.rep_fst (c.rep_id D'))
  · intro d a h
    show (ε ⟨fstU o c.unb (c.pr d.1 a), h1 ⟨_, h⟩⟩, sndU o c.unb (c.pr d.1 a)) = (ε d, a)
    have ed : (⟨fstU o c.unb (c.pr d.1 a), h1 ⟨_, h⟩⟩ : El (U.mem o) D) = d :=
      Subtype.ext (fstU_pr o c.unb _ _)
    rw [ed, sndU_pr]

/-! ## The field -/

theorem TowerCore.dt_rec (hP : PowS o) {E : Type u} {V : (E → U o) → Prop} {z n : E → U o}
    {s : E → U o → U o → U o} {C : E → U o → U o} (hz : c.DT V z) (hn : c.DT V n)
    (hnom : ∀ e, U.mem o (n e) c.om)
    (hC : c.DT (extV (U.mem o) V fun _ => c.om) (fun p => C p.1.1 p.1.2))
    (hs : c.DT (extV (U.mem o) (extV (U.mem o) V fun _ => c.om) fun p => C p.1.1 p.1.2)
      (fun q => s q.1.1.1.1 q.1.1.1.2 q.1.2))
    (tz : ∀ e, U.mem o (z e) (C e c.emp))
    (ts : ∀ e m, U.mem o m c.om → ∀ v, U.mem o v (C e m) → U.mem o (s e m v) (C e (c.suc m))) :
    c.DT V fun e => c.recV (z e) (s e) (n e) := by
  intro D ε hv
  obtain ⟨D1, ε1, hD1, hv1, hε1⟩ := c.dt_extE (A := fun _ => c.om) (c.dt_const V c.om) D ε hv
  obtain ⟨D2, ε2, hD2, hv2, hε2⟩ := c.dt_extE (A := fun p => C p.1.1 p.1.2) hC D1 ε1 hv1
  obtain ⟨GZ, hGZ⟩ := hz D ε hv
  obtain ⟨GS, hGS⟩ := hs D2 ε2 hv2
  obtain ⟨H, hH⟩ := c.rec_set hP D2 GZ GS
  have mD1 : ∀ (d : El (U.mem o) D) m, U.mem o m c.om → U.mem o (c.pr d.1 m) D1 := fun d m hm =>
    (hD1 _).2 (ret ⟨d, m, hm, rfl⟩)
  have mD2 : ∀ (d : El (U.mem o) D) m v (hm : U.mem o m c.om), U.mem o v (C (ε d) m) →
      U.mem o (c.pr (c.pr d.1 m) v) D2 := fun d m v hm hv' =>
    (hD2 _).2 (ret ⟨⟨_, mD1 d m hm⟩, v, by
      show U.mem o v (C (ε1 ⟨c.pr d.1 m, mD1 d m hm⟩).1.1 (ε1 ⟨c.pr d.1 m, mD1 d m hm⟩).1.2)
      rw [hε1 d m (mD1 d m hm)]
      exact hv', rfl⟩)
  have gs : ∀ (d : El (U.mem o) D) m v (hm : U.mem o m c.om) (ht : U.mem o (c.pr (c.pr d.1 m) v) D2),
      s (ε2 ⟨_, ht⟩).1.1.1.1 (ε2 ⟨_, ht⟩).1.1.1.2 (ε2 ⟨_, ht⟩).1.2 = s (ε d) m v := fun d m v hm ht => by
    have e2 := hε2 ⟨c.pr d.1 m, mD1 d m hm⟩ v ht
    have e1 := hε1 d m (mD1 d m hm)
    rw [e2]
    dsimp only
    rw [e1]
  have ty : ∀ (d : El (U.mem o) D) k, U.mem o (recN c.nu (z (ε d)) (s (ε d)) k) (C (ε d) (c.nu k)) := fun d k => by
    induction k with
    | zero => exact tz (ε d)
    | succ k ih => exact ts (ε d) _ (c.nu_mem k) _ ih
  have key : ∀ (d : El (U.mem o) D) k, c.app H (c.pr d.1 (c.nu k)) = recN c.nu (z (ε d)) (s (ε d)) k :=
    fun d k => c.rec_app hH (z (ε d)) (s (ε d)) d.1
      (fun v hm => (c.graph_iff hGZ d v).1 hm) ((c.graph_iff hGZ d _).2 rfl)
      (fun k v hm => ((c.graph_iff hGS ⟨_, mD2 d _ _ (c.nu_mem k) (ty d k)⟩ v).1 hm).trans
        (gs d _ _ (c.nu_mem k) _))
      (fun k => (c.graph_iff hGS ⟨_, mD2 d _ _ (c.nu_mem k) (ty d k)⟩ _).2 (gs d _ _ (c.nu_mem k) _).symm)
      (fun k => mD2 d _ _ (c.nu_mem k) (ty d k)) k
  have e : (fun d => c.recV (z (ε d)) (s (ε d)) (n (ε d))) =
      fun d : El (U.mem o) D => c.app H (c.pr d.1 (n (ε d))) := funext fun d => by
    jobtain ⟨k, hk⟩ := c.mem_om _ (hnom (ε d))
    rw [hk, c.recV_nu, key d k]
  rw [e]
  exact c.rep_app (c.rep_const D H) (c.rep_pr (c.rep_id D) (hn D ε hv))

end Constructive
