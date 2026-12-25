/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueLiftNat
import SheafModel.GlueSum

/-!
# The sums of two consecutive levels of the sheaf model

The sum of two codes of a level of the sheaf model is the dependent sum over the sheaf of booleans of the family of
the two codes (`Sheaf.Glue.Cd.coprod`). The code of the level above of the sum of two codes (`liftU`) has as raw
elements the `ULift` of the raw elements of the sum; the sum of the level above of the codes of the level above of
the two codes has as raw elements pairs of a boolean of the level above and a `ULift` of an element. This file
compares the two.

* `SumLift.XCases`, `SumLift.xcase`: the case analysis on the sum of a family of codes over a constant sheaf into a
  target of the elimination (`Sheaf.Glue.LE.Target`) of another universe, with `xcase_el`, `xcase_rel`, `xcase_res`,
  `xcase_inj`. It is the case analysis `Sheaf.Glue.Cd.ccase` with the code of the target replaced by a target.
* `SumLift.toRaw`: a raw element of the sum as a raw element of the sum of the level above, the case analysis into
  the sum of the level above whose branches are the injections of the level above; `SumLift.fromRaw`: the case
  analysis of the level above into the code of the level above of the sum, whose branches are the injections.
  `toRaw_rel2`, `fromRaw_rel2`: both respect the relation across two pairs of codes with equal members, proved on the
  cover where the argument is an injection; `from_to`, `to_from`: they are inverse to each other up to the relation.
* `sumLift`: the isomorphism in the core of the level above; `sumLift_along`.
-/

set_option autoImplicit false

universe v u u₂

namespace SheafModel

open Sheaf Sheaf.Glue

namespace SumLift

variable {K : BasePreorder.{v}} [Topology K]

/-! ## Case analysis into a target of another universe -/

section XCase

variable {ι : Type (max v u)} {X : ι → Type (max v u)} {Bs₀ : Base.{v, u} K} [Base.Strict Bs₀] {i : ι} {p : K.P}
  {F : CFam.{v, u} X Bs₀ i p} {M : ∀ q, K.le q p → Type (max v u₂)}

/-- The branches of a case analysis on the sum into a target: for every value a map of the elements of the code of
the value, at every stage, into the elements of the target, that respects the relation of elements across the
stages. -/
structure XCases (F : CFam.{v, u} X Bs₀ i p) (T : Glue.LE.Target.{v, u₂} M) where
  /-- The branch of a value at a stage. -/
  f : ∀ (a : X i) t (k : K.le t p) (y : Sec.{v, u} (F.L a t k) t (K.refl t)), Cd.el (F.cd a t k) t (K.refl t) y →
    Sec.{v, u₂} M t k
  f_el : ∀ a t k y hy, T.el t k (f a t k y hy)
  f_rel : ∀ a t k y hy t' k' y' hy' w (kw : K.le w t) (kw' : K.le w t'),
    Cd.rel (F.cd a t k) (F.cd a t' k') w kw kw' (rs y kw) (rs y' kw') →
    T.r w (K.trans kw k) (rs (f a t k y hy) kw) (rs (f a t' k' y' hy') kw')

variable {T : Glue.LE.Target.{v, u₂} M}

/-- The specification of the case analysis on a local element `τ` with an element `y` of its code: wherever `τ` is
the constant of a value, the result is related to the branch of that value at every element related to `y`. -/
def XCases.Spec (B : XCases F T) {s : K.P} {hs : K.le s p} (τ : Glue.LE.{v, u} (ConstL.{v, u} X i p) s hs)
    (y : Sec.{v, u} (F.brL τ) s (K.refl s)) (r : Sec.{v, u₂} M s hs) : Prop :=
  ∀ w (kw : K.le w s) (a : X i) (y₁ : Sec.{v, u} (F.L a w (K.trans kw hs)) w (K.refl w))
    (hy₁ : Cd.el (F.cd a w (K.trans kw hs)) w (K.refl w) y₁),
    LE.NR (ConstQ.{v, u} X i i) τ (.ret (fun _ _ => a) : Glue.LE.{v, u} (ConstL.{v, u} X i p) w (K.trans kw hs)) w kw
      (K.refl w) →
    Cd.rel (F.br τ) (F.cd a w (K.trans kw hs)) w kw (K.refl w) (rs y kw) y₁ →
    T.r w (K.trans kw hs) (rs r kw) (B.f a w (K.trans kw hs) y₁ hy₁)

/-- A branch at two equal values, at a stage and at a later stage. -/
theorem XCases.leaf (B : XCases F T) {a₀ a : X i} (ea : a₀ = a) {s : K.P} {hs : K.le s p}
    {y : Sec.{v, u} (F.L a₀ s hs) s (K.refl s)} (hy : Cd.el (F.cd a₀ s hs) s (K.refl s) y) {w : K.P} (kw : K.le w s)
    {y₁ : Sec.{v, u} (F.L a w (K.trans kw hs)) w (K.refl w)}
    (hy₁ : Cd.el (F.cd a w (K.trans kw hs)) w (K.refl w) y₁)
    (R : Cd.rel (F.cd a₀ s hs) (F.cd a w (K.trans kw hs)) w kw (K.refl w) (rs y kw) y₁) :
    T.r w (K.trans kw hs) (rs (B.f a₀ s hs y hy) kw) (B.f a w (K.trans kw hs) y₁ hy₁) := by
  cases ea
  exact B.f_rel a₀ s hs y hy w _ y₁ hy₁ w kw (K.refl w) R

/-- The branch of the value of a leaf satisfies the specification. -/
theorem XCases.spec_ret (B : XCases F T) {s : K.P} {hs : K.le s p} (x : Sec.{v, u} (ConstL.{v, u} X i p) s hs)
    (e : ConstE.{v, u} X i s hs x) (y : Sec.{v, u} (F.L (x s (K.refl s)) s hs) s (K.refl s))
    (hy : Cd.el (F.cd (x s (K.refl s)) s hs) s (K.refl s) y) :
    B.Spec (.ret x) y (B.f (x s (K.refl s)) s hs y hy) :=
  fun _ kw _ _ hy₁ n R => T.r_loc (Loc.mono (fun t kt G => G.elim fun ei A =>
    T.r_mono (B.leaf ((e t _).symm.trans ((constTp_self ei).1 A)) hy kw hy₁ R) t kt) n)

variable (S : Base.Amalg (CBase.{v, u} X Bs₀)) (g : F.Good) (B : XCases F T)

include S g in
/-- Two results that satisfy the specification, at related local elements and related elements of their codes, are
related: the local elements are constants on a cover. -/
theorem XCases.resp {s : K.P} {hs : K.le s p} (τ : Glue.LE.{v, u} (ConstL.{v, u} X i p) s hs)
    (e : LE.elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) τ) {s' : K.P} {hs' : K.le s' p}
    (τ' : Glue.LE.{v, u} (ConstL.{v, u} X i p) s' hs') (e' : LE.elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) τ')
    {y : Sec.{v, u} (F.brL τ) s (K.refl s)} {y' : Sec.{v, u} (F.brL τ') s' (K.refl s')}
    (hy : Cd.el (F.br τ) s (K.refl s) y) {r : Sec.{v, u₂} M s hs} {r' : Sec.{v, u₂} M s' hs'} (sp : B.Spec τ y r)
    (sp' : B.Spec τ' y' r') {t : K.P} (kt : K.le t s) (kt' : K.le t s')
    (N : LE.NR (ConstQ.{v, u} X i i) τ τ' t kt kt')
    (R : Cd.rel (F.br τ) (F.br τ') t kt kt' (rs y kt) (rs y' kt')) :
    T.r t (K.trans kt hs) (rs r kt) (rs r' kt') := by
  refine T.r_loc (Loc.mono (fun w kw G => G.elim fun a n => ?_) (Loc.res (elN_const τ e) t kt))
  have E : Cd.eq (F.br τ) (F.cd a w (K.trans (K.trans kw kt) hs)) w (K.trans kw kt) (K.refl w) :=
    CFam.br_eq g g (CFam.Link.refl g w) τ e
      (.ret (fun _ _ => a) : Glue.LE.{v, u} (ConstL.{v, u} X i p) w (K.trans (K.trans kw kt) hs)) (fun _ _ => rfl) w
      (K.trans kw kt) (K.refl w) (K.refl w) n
  have ob := CFam.br_ok g τ e
  have hyu := Cd.el_mono _ hy w (K.trans kw kt)
  have E' : Cd.eq (F.br τ') (F.br τ) w (K.trans kw kt') (K.trans kw kt) :=
    Cd.eq_symm _ _ (Cd.eq_mono _ _ t kt kt' (CFam.br_eq g g (CFam.Link.refl g t) τ e τ' e' t kt kt' (K.refl t) N)
      w kw)
  have n' : LE.NR (ConstQ.{v, u} X i i) τ'
      (.ret (fun _ _ => a) : Glue.LE.{v, u} (ConstL.{v, u} X i p) w (K.trans (K.trans kw kt') hs')) w
      (K.trans kw kt') (K.refl w) :=
    constNR_trans (ConstQ.nr_symm (LE.NR_mono _ _ N w kw)) n
  have h1 := sp w (K.trans kw kt) a _ (Cd.coe_el S ob (g.ok a w _) E hyu) n (Cd.coe_rel S ob (g.ok a w _) E hyu)
  have h2 := sp' w (K.trans kw kt') a _ (Cd.coe_el S ob (g.ok a w _) E hyu) n'
    (Cd.rel_trans _ (F.br τ) _ E' E (Cd.rel_symm _ _ (Cd.rel_mono _ _ t kt kt' _ _ R w kw))
      (Cd.coe_rel S ob (g.ok a w _) E hyu))
  exact T.r_trans h1 (T.r_symm h2)

include S g in
/-- An amalgamation of results that satisfy the specification for the components of a gluing satisfies the
specification for the gluing. -/
theorem XCases.spec_gn {s : K.P} {hs : K.le s p} (C : Cover K s)
    (c' : ∀ w (k : K.le w s), C.C w k → Glue.LE.{v, u} (ConstL.{v, u} X i p) w (K.trans k hs))
    (e : LE.elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i)
      (.gn C c' : Glue.LE.{v, u} (ConstL.{v, u} X i p) s hs))
    (y : Sec.{v, u} (F.brL (.gn C c' : Glue.LE.{v, u} (ConstL.{v, u} X i p) s hs)) s (K.refl s))
    (hy : Cd.el (F.br (.gn C c' : Glue.LE.{v, u} (ConstL.{v, u} X i p) s hs)) s (K.refl s) y)
    (rc : ∀ w (k : K.le w s), C.C w k → Sec.{v, u₂} M w (K.trans k hs))
    (spc : ∀ w k m, B.Spec (c' w k m) (y w k m) (rc w k m)) (r : Sec.{v, u₂} M s hs)
    (gs : ∀ w k m, T.r w (K.trans k hs) (rc w k m) (rs r k)) :
    B.Spec (.gn C c') y r := by
  intro t kt a y₁ hy₁ n R
  have og : Cd.Ok (Cd.glue C (fun t kt m => F.br (c' t kt m))) :=
    CFam.br_ok g (.gn C c' : Glue.LE.{v, u} (ConstL.{v, u} X i p) s hs) e
  have Eg : Cd.eq (Cd.glue C (fun t kt m => F.br (c' t kt m))) (F.cd a t (K.trans kt hs)) t kt (K.refl t) :=
    CFam.br_eq g g (CFam.Link.refl g t) (.gn C c' : Glue.LE.{v, u} (ConstL.{v, u} X i p) s hs) e
      (.ret (fun _ _ => a) : Glue.LE.{v, u} (ConstL.{v, u} X i p) t (K.trans kt hs)) (fun _ _ => rfl) t kt (K.refl t)
      (K.refl t) n
  refine T.r_loc (Loc.of_cover_all (Cover.res kt C) (Loc.mono (fun w kw G m => ?_) n))
  have nw : LE.NR (ConstQ.{v, u} X i i) (c' w (K.trans kw kt) m)
      (.ret (fun _ _ => a) : Glue.LE.{v, u} (ConstL.{v, u} X i p) w (K.trans (K.trans kw kt) hs)) w (K.refl w)
      (K.refl w) :=
    ConstQ.nr_ret_const (K.refl w) (G m)
  have hyw := CFam.tr_el S g hy₁ w kw
  have Ew := Cd.eq_mono _ _ t _ _ Eg w kw
  have R2 : Cd.rel (F.br (c' w (K.trans kw kt) m)) (F.cd a w (K.trans kw (K.trans kt hs))) w (K.refl w) (K.refl w)
      (y w (K.trans kw kt) m) (F.tr S g a (K.trans kt hs) y₁ hy₁ w kw) :=
    Cd.rel_trans _ (Cd.glue C (fun t kt m => F.br (c' t kt m))) _ (Cd.glue_amalg og w (K.trans kw kt) m)
      (Cd.eq_trans _ (F.cd a t (K.trans kt hs)) _ Ew (g.coh a t _ w kw))
      (Cd.rel_glue_member og hy w (K.trans kw kt) m)
      (Cd.rel_trans _ (F.cd a t (K.trans kt hs)) _ Ew (g.coh a t _ w kw) (Cd.rel_mono _ _ t _ _ _ _ R w kw)
        (CFam.tr_rel S g hy₁ w kw))
  have s1 := spc w (K.trans kw kt) m w (K.refl w) a _ hyw nw R2
  have s2 := gs w (K.trans kw kt) m
  have s3 := B.f_rel a t _ y₁ hy₁ w _ _ hyw w kw (K.refl w) (CFam.tr_rel S g hy₁ w kw)
  exact T.r_trans (T.r_symm s2) (T.r_trans s1 (T.r_symm s3))

/-- The case analysis on a local element that is an element, with an element of its code, by recursion: a leaf goes
to the branch of its value, a gluing to the amalgamation in the target of the results of its components. -/
def XCases.caseN : {s : K.P} → {hs : K.le s p} → (τ : Glue.LE.{v, u} (ConstL.{v, u} X i p) s hs) →
    LE.elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) τ → (y : Sec.{v, u} (F.brL τ) s (K.refl s)) →
    Cd.el (F.br τ) s (K.refl s) y → {r : Sec.{v, u₂} M s hs // T.el s hs r ∧ B.Spec τ y r}
  | s, hs, .ret x, e, y, hy => ⟨B.f (x s (K.refl s)) s hs y hy, B.f_el _ s hs y hy, B.spec_ret x e y hy⟩
  | s, hs, .gn C c', e, y, hy =>
    ⟨T.gl s hs C (fun w k m => (caseN (c' w k m) (e.1 w k m) (y w k m) ((hy w k).1 m)).1)
        (fun w k m => (caseN (c' w k m) (e.1 w k m) (y w k m) ((hy w k).1 m)).2.1)
        (fun w k m t kt m' => B.resp S g (c' w k m) (e.1 w k m) (c' t (K.trans kt k) m') (e.1 t _ m')
          ((hy w k).1 m) (caseN (c' w k m) (e.1 w k m) (y w k m) ((hy w k).1 m)).2.2
          (caseN (c' t (K.trans kt k) m') (e.1 t _ m') (y t (K.trans kt k) m') ((hy t (K.trans kt k)).1 m')).2.2
          kt (K.refl t) (e.2 w k m t kt m') ((hy w k).2 t kt m m')),
      T.gl_el _ _ _ _ _ _,
      B.spec_gn S g C c' e y hy _
        (fun w k m => (caseN (c' w k m) (e.1 w k m) (y w k m) ((hy w k).1 m)).2.2) _ (T.gl_spec _ _ _ _ _ _)⟩

variable {q : K.P} {h : K.le q p}

/-- **Case analysis on the sum into a target of another universe**: the case analysis on the tree at the stage of
the element. -/
def xcase (z : Sec.{v, u} F.sumL q h) (hz : Cd.el (Cd.coprod F) q h z) : Sec.{v, u₂} M q h :=
  (B.caseN S g ((z q (K.refl q)).1 q (K.refl q)) ((z q (K.refl q)).2.1.down q (K.refl q)).1 (z q (K.refl q)).2.2
    (hz q (K.refl q)).1).1

variable {z z' : Sec.{v, u} F.sumL q h} (hz : Cd.el (Cd.coprod F) q h z) (hz' : Cd.el (Cd.coprod F) q h z')

/-- Case analysis gives an element of the target. -/
theorem xcase_el : T.el q h (xcase S g B z hz) :=
  (B.caseN S g ((z q (K.refl q)).1 q (K.refl q)) ((z q (K.refl q)).2.1.down q (K.refl q)).1 (z q (K.refl q)).2.2
    (hz q (K.refl q)).1).2.1

/-- The result of the case analysis satisfies the specification. -/
theorem xcase_spec : B.Spec ((z q (K.refl q)).1 q (K.refl q)) (z q (K.refl q)).2.2 (xcase S g B z hz) :=
  (B.caseN S g ((z q (K.refl q)).1 q (K.refl q)) ((z q (K.refl q)).2.1.down q (K.refl q)).1 (z q (K.refl q)).2.2
    (hz q (K.refl q)).1).2.2

/-- Case analysis respects the relation of elements. -/
theorem xcase_rel (R : Cd.rel (Cd.coprod F) (Cd.coprod F) q h h z z') :
    T.r q h (xcase S g B z hz) (xcase S g B z' hz') := by
  have e0 : ∀ t (k k' : K.le t p), (Base.const.{v, u} X (K := K)).e (p := p) (p' := p) i i t k k' :=
    fun _ _ _ => Loc.unit fun _ _ => rfl
  refine T.r_loc (Loc.mono (fun s k D => ?_) (Cd.coprod_rel_diag R))
  have A := (hz q (K.refl q)).2 s k
  have A' := (hz' q (K.refl q)).2 s k
  have d := (z q (K.refl q)).2.1.down
  have d' := (z' q (K.refl q)).2.1.down
  have ds := (z s k).2.1.down
  have ds' := (z' s k).2.1.down
  have r1 := (Base.const.{v, u} X (K := K)).rT (e0 s _ _) (e0 s _ _)
    ((Base.const.{v, u} X (K := K)).rT (e0 s _ _) (e0 s _ _) A.1 D.1) ((Base.const.{v, u} X (K := K)).r_symm A'.1)
  have N := const_nr_of_sr d d' k k r1
  have E1 := Cd.coprod_coh g q _ (z q (K.refl q)).1 d s k (z s k).1 ds A.1
  have E2 := Cd.coprod_coh g s _ (z s k).1 ds s (K.refl s) (z' s k).1 ds' D.1
  have E3 := Cd.coprod_coh g q _ (z' q (K.refl q)).1 d' s k (z' s k).1 ds' A'.1
  exact B.resp S g _ (d q (K.refl q)).1 _ (d' q (K.refl q)).1 (hz q (K.refl q)).1 (xcase_spec S g B hz)
    (xcase_spec S g B hz') k k N
    (Cd.rel_trans _ _ _ E1 (Cd.eq_trans _ _ _ E2 (Cd.eq_symm _ _ E3)) A.2
      (Cd.rel_trans _ _ _ E2 (Cd.eq_symm _ _ E3) D.2 (Cd.rel_symm _ _ A'.2)))

/-- Case analysis commutes with restriction, up to the relation of the target. -/
theorem xcase_res (s : K.P) (k : K.le s q) :
    T.r s (K.trans k h) (rs (xcase S g B z hz) k) (xcase S g B (rs z k) (Cd.el_mono (Cd.coprod F) hz s k)) :=
  B.resp S g _ ((z q (K.refl q)).2.1.down q (K.refl q)).1 _ ((z s k).2.1.down s (K.refl s)).1
    (hz q (K.refl q)).1 (xcase_spec S g B hz) (xcase_spec S g B (Cd.el_mono (Cd.coprod F) hz s k)) k (K.refl s)
    (const_nr_of_sr (z q (K.refl q)).2.1.down (z s k).2.1.down k (K.refl s) ((hz q (K.refl q)).2 s k).1)
    ((hz q (K.refl q)).2 s k).2

/-- The computation rule: case analysis on an injection is the branch of the value. -/
theorem xcase_inj (a : X i) {y : Sec.{v, u} (F.L a q h) q (K.refl q)} (hy : Cd.el (F.cd a q h) q (K.refl q) y) :
    T.r q h (xcase S g B (Cd.inj S g a h y hy) (Cd.inj_el S g hy)) (B.f a q h y hy) :=
  xcase_spec S g B (Cd.inj_el S g hy) q (K.refl q) a y hy (Loc.unit fun _ _ => ⟨rfl, rfl⟩)
    (Cd.rel_symm _ _ (CFam.tr_rel S g hy q (K.refl q)))

end XCase

/-! ## The raw elements of the two sums -/

section Raw

variable [XE : ExtraBase.{v, u} K] {p : K.P}

/-- The family of the level above of the codes of the level above of two sections of codes. -/
abbrev upFam (A B : GCode (modelLevelE.{v, u} K) p) :
    CFam.{v, max v u + 1} Cd.XB.{max v (max v u + 1)} (modelBase₀.{v, max v u + 1} (XE := nextExtra.{v, u} K) K)
      PUnit.unit p :=
  sumFam.{v, max v u + 1} (XE := nextExtra.{v, u} K) (liftCode A) (liftCode B)

theorem upFam_good (A B : GCode (modelLevelE.{v, u} K) p) : (upFam A B).Good :=
  sumFam_good.{v, max v u + 1} (XE := nextExtra.{v, u} K) (liftCode A) (liftCode B)

/-- The sum of the level above of the codes of the level above of two sections of codes. -/
abbrev upSum (A B : GCode (modelLevelE.{v, u} K) p) : UCode (nextLevel.{v, u} K).Bs p :=
  sumU.{v, max v u + 1} (XE := nextExtra.{v, u} K) (liftCode A) (liftCode B)

/-- The code of the level above of the sum of two sections of codes. -/
abbrev loSum (A B : GCode (modelLevelE.{v, u} K) p) : UCode (nextLevel.{v, u} K).Bs p :=
  liftUCode (sumU A B)

/-- An element of a summand as an element of the summand of the level above. -/
def upY (A B : GCode (modelLevelE.{v, u} K) p) (b : ULift.{max v u} Bool) {t : K.P} (k : K.le t p)
    (y : Sec.{v, u} ((sumFam A B).L b t k) t (K.refl t)) :
    Sec.{v, max v u + 1} ((upFam A B).L ⟨b.down⟩ t k) t (K.refl t) :=
  match b, y with
  | ⟨true⟩, y => fun s ks => ⟨y s ks⟩
  | ⟨false⟩, y => fun s ks => ⟨y s ks⟩

/-- An element of a summand of the level above as an element of the summand. -/
def dnY (A B : GCode (modelLevelE.{v, u} K) p) (b : ULift.{max v (max v u + 1)} Bool) {t : K.P} (k : K.le t p)
    (y : Sec.{v, max v u + 1} ((upFam A B).L b t k) t (K.refl t)) :
    Sec.{v, u} ((sumFam A B).L ⟨b.down⟩ t k) t (K.refl t) :=
  match b, y with
  | ⟨true⟩, y => fun s ks => (y s ks).down
  | ⟨false⟩, y => fun s ks => (y s ks).down

theorem upY_el (A B : GCode (modelLevelE.{v, u} K) p) (b : ULift.{max v u} Bool) {t : K.P} (k : K.le t p)
    {y : Sec.{v, u} ((sumFam A B).L b t k) t (K.refl t)} (hy : Cd.el ((sumFam A B).cd b t k) t (K.refl t) y) :
    Cd.el ((upFam A B).cd ⟨b.down⟩ t k) t (K.refl t) (upY A B b k y) :=
  match b, y, hy with
  | ⟨true⟩, _, hy => hy
  | ⟨false⟩, _, hy => hy

theorem dnY_el (A B : GCode (modelLevelE.{v, u} K) p) (b : ULift.{max v (max v u + 1)} Bool) {t : K.P}
    (k : K.le t p) {y : Sec.{v, max v u + 1} ((upFam A B).L b t k) t (K.refl t)}
    (hy : Cd.el ((upFam A B).cd b t k) t (K.refl t) y) :
    Cd.el ((sumFam A B).cd ⟨b.down⟩ t k) t (K.refl t) (dnY A B b k y) :=
  match b, y, hy with
  | ⟨true⟩, _, hy => hy
  | ⟨false⟩, _, hy => hy

/-- Related elements of the summands of two pairs of sections are related as elements of the summands of the level
above. -/
theorem upY_crel {p' : K.P} (A B : GCode (modelLevelE.{v, u} K) p) (A₁ B₁ : GCode (modelLevelE.{v, u} K) p')
    (b : ULift.{max v u} Bool) {t t' : K.P} (k : K.le t p) (k' : K.le t' p')
    {y : Sec.{v, u} ((sumFam A B).L b t k) t (K.refl t)} {y' : Sec.{v, u} ((sumFam A₁ B₁).L b t' k') t' (K.refl t')}
    {w : K.P} (kw : K.le w t) (kw' : K.le w t')
    (R : CRel ((sumFam A B).cd b t k) ((sumFam A₁ B₁).cd b t' k') w kw kw' (rs y kw) (rs y' kw')) :
    CRel ((upFam A B).cd ⟨b.down⟩ t k) ((upFam A₁ B₁).cd ⟨b.down⟩ t' k') w kw kw' (rs (upY A B b k y) kw)
      (rs (upY A₁ B₁ b k' y') kw') :=
  match b, y, y', R with
  | ⟨true⟩, _, _, R => R
  | ⟨false⟩, _, _, R => R

/-- Related elements of the summands of the level above are related as elements of the summands. -/
theorem dnY_crel {p' : K.P} (A B : GCode (modelLevelE.{v, u} K) p) (A₁ B₁ : GCode (modelLevelE.{v, u} K) p')
    (b : ULift.{max v (max v u + 1)} Bool) {t t' : K.P} (k : K.le t p) (k' : K.le t' p')
    {y : Sec.{v, max v u + 1} ((upFam A B).L b t k) t (K.refl t)}
    {y' : Sec.{v, max v u + 1} ((upFam A₁ B₁).L b t' k') t' (K.refl t')}
    {w : K.P} (kw : K.le w t) (kw' : K.le w t')
    (R : CRel ((upFam A B).cd b t k) ((upFam A₁ B₁).cd b t' k') w kw kw' (rs y kw) (rs y' kw')) :
    CRel ((sumFam A B).cd ⟨b.down⟩ t k) ((sumFam A₁ B₁).cd ⟨b.down⟩ t' k') w kw kw' (rs (dnY A B b k y) kw)
      (rs (dnY A₁ B₁ b k' y') kw') :=
  match b, y, y', R with
  | ⟨true⟩, _, _, R => R
  | ⟨false⟩, _, _, R => R

/-- The codes of two families whose members are equal below a stage are equal there. -/
theorem sumFam_link {p' : K.P} {A B : GCode (modelLevelE.{v, u} K) p} {A₁ B₁ : GCode (modelLevelE.{v, u} K) p'}
    {q : K.P}
    (EA : ∀ w (k : K.le w p) (k' : K.le w p'), K.le w q →
      Cd.eq (A.sec w k).code (A₁.sec w k').code w (K.refl w) (K.refl w))
    (EB : ∀ w (k : K.le w p) (k' : K.le w p'), K.le w q →
      Cd.eq (B.sec w k).code (B₁.sec w k').code w (K.refl w) (K.refl w)) :
    (sumFam A B).Link (sumFam A₁ B₁) q :=
  fun b => match b with
    | ⟨true⟩ => EA
    | ⟨false⟩ => EB

theorem upFam_link {p' : K.P} {A B : GCode (modelLevelE.{v, u} K) p} {A₁ B₁ : GCode (modelLevelE.{v, u} K) p'}
    {q : K.P}
    (EA : ∀ w (k : K.le w p) (k' : K.le w p'), K.le w q →
      Cd.eq (A.sec w k).code (A₁.sec w k').code w (K.refl w) (K.refl w))
    (EB : ∀ w (k : K.le w p) (k' : K.le w p'), K.le w q →
      Cd.eq (B.sec w k).code (B₁.sec w k').code w (K.refl w) (K.refl w)) :
    (upFam A B).Link (upFam A₁ B₁) q :=
  fun b => match b with
    | ⟨true⟩ => EA
    | ⟨false⟩ => EB

/-! ### From the sum to the sum of the level above -/

/-- The branches of the map into the sum of the level above: the injections of the level above. -/
def upCases (A B : GCode (modelLevelE.{v, u} K) p) :
    XCases.{v, u, max v u + 1} (sumFam A B) (Cd.qTarget (nextLevel.{v, u} K).am (upSum A B).ok) where
  f := fun b _ k y hy =>
    Cd.inj (nextLevel.{v, u} K).am (upFam_good A B) ⟨b.down⟩ k (upY A B b k y) (upY_el A B b k hy)
  f_el := fun b _ k _ hy => Cd.inj_el (nextLevel.{v, u} K).am (upFam_good A B) (upY_el A B b k hy)
  f_rel := fun b _ k _ hy _ k' _ hy' w kw kw' R =>
    inj_rel2 (nextLevel.{v, u} K).am (upFam_good A B) (upFam_good A B) ⟨b.down⟩ (upY_el A B b k hy)
      (upY_el A B b k' hy') kw kw'
      (upY_crel A B A B b k k' kw kw'
        ⟨CFam.cd_eq (sumFam_good A B) (sumFam_good A B) (CFam.Link.refl (sumFam_good A B) w) rfl k k' kw kw'
          (K.refl w), R⟩)

/-- **A raw element of the sum as a raw element of the sum of the level above.** -/
def toRaw (A B : GCode (modelLevelE.{v, u} K) p) {q : K.P} (h : K.le q p) (z : Sec.{v, u} (sumU A B).L q h)
    (hz : Cd.el (sumU A B).code q h z) : Sec.{v, max v u + 1} (upSum A B).L q h :=
  xcase.{v, u, max v u + 1} (modelLevelE.{v, u} K).am (sumFam_good A B) (upCases A B) z hz

section

variable (A B : GCode (modelLevelE.{v, u} K) p) {q : K.P} {h : K.le q p} {z z' : Sec.{v, u} (sumU A B).L q h}
  (hz : Cd.el (sumU A B).code q h z) (hz' : Cd.el (sumU A B).code q h z')

theorem toRaw_el : Cd.el (upSum A B).code q h (toRaw A B h z hz) :=
  xcase_el.{v, u, max v u + 1} (modelLevelE.{v, u} K).am (sumFam_good A B) (upCases A B) hz

theorem toRaw_rel (R : Cd.rel (sumU A B).code (sumU A B).code q h h z z') :
    Cd.rel (upSum A B).code (upSum A B).code q h h (toRaw A B h z hz) (toRaw A B h z' hz') :=
  xcase_rel.{v, u, max v u + 1} (modelLevelE.{v, u} K).am (sumFam_good A B) (upCases A B) hz hz' R

theorem toRaw_res (s : K.P) (k : K.le s q) :
    Cd.rel (upSum A B).code (upSum A B).code s (K.trans k h) (K.trans k h) (rs (toRaw A B h z hz) k)
      (toRaw A B (K.trans k h) (rs z k) (Cd.el_mono _ hz s k)) :=
  xcase_res.{v, u, max v u + 1} (modelLevelE.{v, u} K).am (sumFam_good A B) (upCases A B) hz s k

theorem toRaw_inj (b : ULift.{max v u} Bool) {y : Sec.{v, u} ((sumFam A B).L b q h) q (K.refl q)}
    (hy : Cd.el ((sumFam A B).cd b q h) q (K.refl q) y) :
    Cd.rel (upSum A B).code (upSum A B).code q h h
      (toRaw A B h (Cd.inj (modelLevelE.{v, u} K).am (sumFam_good A B) b h y hy)
        (Cd.inj_el (modelLevelE.{v, u} K).am (sumFam_good A B) hy))
      (Cd.inj (nextLevel.{v, u} K).am (upFam_good A B) ⟨b.down⟩ h (upY A B b h y) (upY_el A B b h hy)) :=
  xcase_inj.{v, u, max v u + 1} (modelLevelE.{v, u} K).am (sumFam_good A B) (upCases A B) b hy

end

/-- **The maps into the sums of the level above of two pairs of sections whose members are equal send related
elements to related elements.** On the cover where the first element is an injection both sides are injections of
the level above, by the computation rule. -/
theorem toRaw_rel2 {p' : K.P} (A B : GCode (modelLevelE.{v, u} K) p) (A₁ B₁ : GCode (modelLevelE.{v, u} K) p')
    {q : K.P} (h : K.le q p) (h' : K.le q p')
    (EA : ∀ w (k : K.le w p) (k' : K.le w p'), K.le w q →
      Cd.eq (A.sec w k).code (A₁.sec w k').code w (K.refl w) (K.refl w))
    (EB : ∀ w (k : K.le w p) (k' : K.le w p'), K.le w q →
      Cd.eq (B.sec w k).code (B₁.sec w k').code w (K.refl w) (K.refl w))
    {z : Sec.{v, u} (sumU A B).L q h} (hz : Cd.el (sumU A B).code q h z)
    {z' : Sec.{v, u} (sumU A₁ B₁).L q h'} (hz' : Cd.el (sumU A₁ B₁).code q h' z')
    (R : Cd.rel (sumU A B).code (sumU A₁ B₁).code q h h' z z') :
    Cd.rel (upSum A B).code (upSum A₁ B₁).code q h h' (toRaw A B h z hz) (toRaw A₁ B₁ h' z' hz') := by
  have g := sumFam_good A B
  have g₁ := sumFam_good A₁ B₁
  have lk := sumFam_link EA EB
  have ES : Cd.eq (sumU A B).code (sumU A₁ B₁).code q h h' :=
    Cd.coprod_congr (modelLevelE.{v, u} K).am g g₁ lk
  have ES' : Cd.eq (upSum A B).code (upSum A₁ B₁).code q h h' :=
    Cd.coprod_congr (nextLevel.{v, u} K).am (upFam_good A B) (upFam_good A₁ B₁) (upFam_link EA EB)
  refine Cd.rel_loc _ _ q h h' _ _ (Loc.mono (fun s k H => ?_)
    (Cd.coprod_locally_inj (modelLevelE.{v, u} K).am g hz))
  obtain ⟨b, y₁, hy₁, Rz⟩ := H
  have E1 := lk b s (K.trans k h) (K.trans k h') k
  have hy₂ := Cd.coe_el (modelLevelE.{v, u} K).am (g.ok b s _) (g₁.ok b s _) E1 hy₁
  have r12 : CRel ((sumFam A B).cd b s (K.trans k h)) ((sumFam A₁ B₁).cd b s (K.trans k h')) s (K.refl s)
      (K.refl s) y₁ (Cd.coe (modelLevelE.{v, u} K).am (g.ok b s _) (g₁.ok b s _) E1 y₁ hy₁) :=
    ⟨E1, Cd.coe_rel (modelLevelE.{v, u} K).am (g.ok b s _) (g₁.ok b s _) E1 hy₁⟩
  have ESs := Cd.eq_mono _ _ q h h' ES s k
  have ESs' := Cd.eq_mono _ _ q h h' ES' s k
  have a123 : Cd.rel (upSum A B).code (upSum A B).code s (K.trans k h) (K.trans k h) (rs (toRaw A B h z hz) k)
      (Cd.inj (nextLevel.{v, u} K).am (upFam_good A B) ⟨b.down⟩ (K.trans k h) (upY A B b _ y₁)
        (upY_el A B b _ hy₁)) :=
    Cd.rel_trans_self (upSum A B).ok (toRaw_res A B hz s k)
      (Cd.rel_trans_self (upSum A B).ok
        (toRaw_rel A B (Cd.el_mono _ hz s k) (Cd.inj_el (modelLevelE.{v, u} K).am g hy₁) Rz)
        (toRaw_inj A B b hy₁))
  have a4 := inj_rel2 (nextLevel.{v, u} K).am (upFam_good A B) (upFam_good A₁ B₁) ⟨b.down⟩ (upY_el A B b _ hy₁)
    (upY_el A₁ B₁ b _ hy₂) (K.refl s) (K.refl s) (upY_crel A B A₁ B₁ b _ _ (K.refl s) (K.refl s) r12)
  have b1 := inj_rel2 (modelLevelE.{v, u} K).am g g₁ b hy₁ hy₂ (K.refl s) (K.refl s) r12
  have b2 : Cd.rel (sumU A₁ B₁).code (sumU A₁ B₁).code s (K.trans k h') (K.trans k h') (rs z' k)
      (Cd.inj (modelLevelE.{v, u} K).am g₁ b (K.trans k h') _ hy₂) :=
    Cd.rel_trans _ (sumU A B).code _ (Cd.eq_symm _ _ ESs) ESs
      (Cd.rel_symm _ _ (Cd.rel_mono _ _ q h h' _ _ R s k))
      (Cd.rel_trans _ (sumU A B).code _ (Cd.ok_refl _ (sumU A B).ok _ _) ESs Rz b1)
  have a5 : Cd.rel (upSum A₁ B₁).code (upSum A₁ B₁).code s (K.trans k h') (K.trans k h')
      (rs (toRaw A₁ B₁ h' z' hz') k)
      (Cd.inj (nextLevel.{v, u} K).am (upFam_good A₁ B₁) ⟨b.down⟩ (K.trans k h') (upY A₁ B₁ b _ _)
        (upY_el A₁ B₁ b _ hy₂)) :=
    Cd.rel_trans_self (upSum A₁ B₁).ok (toRaw_res A₁ B₁ hz' s k)
      (Cd.rel_trans_self (upSum A₁ B₁).ok
        (toRaw_rel A₁ B₁ (Cd.el_mono _ hz' s k) (Cd.inj_el (modelLevelE.{v, u} K).am g₁ hy₂) b2)
        (toRaw_inj A₁ B₁ b hy₂))
  exact Cd.rel_trans _ (upSum A B).code _ (Cd.ok_refl _ (upSum A B).ok _ _) ESs' a123
    (Cd.rel_trans _ (upSum A₁ B₁).code _ ESs' (Cd.ok_refl _ (upSum A₁ B₁).ok _ _) a4 (Cd.rel_symm _ _ a5))

/-! ### From the sum of the level above to the sum -/

/-- The branches of the map from the sum of the level above: the injections. -/
def dnCases (A B : GCode (modelLevelE.{v, u} K) p) : Cd.CCases (upFam A B) (loSum A B).code where
  f := fun b _ k y hy => fun s ks =>
    ⟨Cd.inj (modelLevelE.{v, u} K).am (sumFam_good A B) ⟨b.down⟩ k (dnY A B b k y) (dnY_el A B b k hy) s ks⟩
  f_el := fun b _ k _ hy => Cd.inj_el (modelLevelE.{v, u} K).am (sumFam_good A B) (dnY_el A B b k hy)
  f_rel := fun b _ k _ hy _ k' _ hy' w kw kw' R =>
    inj_rel2 (modelLevelE.{v, u} K).am (sumFam_good A B) (sumFam_good A B) ⟨b.down⟩ (dnY_el A B b k hy)
      (dnY_el A B b k' hy') kw kw'
      (dnY_crel A B A B b k k' kw kw'
        ⟨CFam.cd_eq (upFam_good A B) (upFam_good A B) (CFam.Link.refl (upFam_good A B) w) rfl k k' kw kw'
          (K.refl w), R⟩)

/-- **A raw element of the sum of the level above as a raw element of the code of the level above of the sum.** -/
def fromRaw (A B : GCode (modelLevelE.{v, u} K) p) {q : K.P} (h : K.le q p)
    (z : Sec.{v, max v u + 1} (upSum A B).L q h) (hz : Cd.el (upSum A B).code q h z) :
    Sec.{v, max v u + 1} (loSum A B).L q h :=
  Cd.ccase (nextLevel.{v, u} K).am (upFam_good A B) (loSum A B).ok (dnCases A B) z hz

section

variable (A B : GCode (modelLevelE.{v, u} K) p) {q : K.P} {h : K.le q p}
  {z z' : Sec.{v, max v u + 1} (upSum A B).L q h} (hz : Cd.el (upSum A B).code q h z)
  (hz' : Cd.el (upSum A B).code q h z')

theorem fromRaw_el : Cd.el (loSum A B).code q h (fromRaw A B h z hz) :=
  Cd.ccase_el (nextLevel.{v, u} K).am (upFam_good A B) (loSum A B).ok (dnCases A B) hz

theorem fromRaw_rel (R : Cd.rel (upSum A B).code (upSum A B).code q h h z z') :
    Cd.rel (loSum A B).code (loSum A B).code q h h (fromRaw A B h z hz) (fromRaw A B h z' hz') :=
  Cd.ccase_rel (nextLevel.{v, u} K).am (upFam_good A B) (loSum A B).ok (dnCases A B) hz hz' R

theorem fromRaw_res (s : K.P) (k : K.le s q) :
    Cd.rel (loSum A B).code (loSum A B).code s (K.trans k h) (K.trans k h) (rs (fromRaw A B h z hz) k)
      (fromRaw A B (K.trans k h) (rs z k) (Cd.el_mono _ hz s k)) :=
  Cd.ccase_res (nextLevel.{v, u} K).am (upFam_good A B) (loSum A B).ok (dnCases A B) hz s k

theorem fromRaw_inj (b : ULift.{max v (max v u + 1)} Bool)
    {y : Sec.{v, max v u + 1} ((upFam A B).L b q h) q (K.refl q)}
    (hy : Cd.el ((upFam A B).cd b q h) q (K.refl q) y) :
    Cd.rel (loSum A B).code (loSum A B).code q h h
      (fromRaw A B h (Cd.inj (nextLevel.{v, u} K).am (upFam_good A B) b h y hy)
        (Cd.inj_el (nextLevel.{v, u} K).am (upFam_good A B) hy))
      (fun s ks => ⟨Cd.inj (modelLevelE.{v, u} K).am (sumFam_good A B) ⟨b.down⟩ h (dnY A B b h y)
        (dnY_el A B b h hy) s ks⟩) :=
  Cd.ccase_inj (nextLevel.{v, u} K).am (upFam_good A B) (loSum A B).ok (dnCases A B) b hy

end

/-- **The maps from the sums of the level above of two pairs of sections whose members are equal send related
elements to related elements.** -/
theorem fromRaw_rel2 {p' : K.P} (A B : GCode (modelLevelE.{v, u} K) p) (A₁ B₁ : GCode (modelLevelE.{v, u} K) p')
    {q : K.P} (h : K.le q p) (h' : K.le q p')
    (EA : ∀ w (k : K.le w p) (k' : K.le w p'), K.le w q →
      Cd.eq (A.sec w k).code (A₁.sec w k').code w (K.refl w) (K.refl w))
    (EB : ∀ w (k : K.le w p) (k' : K.le w p'), K.le w q →
      Cd.eq (B.sec w k).code (B₁.sec w k').code w (K.refl w) (K.refl w))
    {z : Sec.{v, max v u + 1} (upSum A B).L q h} (hz : Cd.el (upSum A B).code q h z)
    {z' : Sec.{v, max v u + 1} (upSum A₁ B₁).L q h'} (hz' : Cd.el (upSum A₁ B₁).code q h' z')
    (R : Cd.rel (upSum A B).code (upSum A₁ B₁).code q h h' z z') :
    Cd.rel (loSum A B).code (loSum A₁ B₁).code q h h' (fromRaw A B h z hz) (fromRaw A₁ B₁ h' z' hz') := by
  have g := upFam_good A B
  have g₁ := upFam_good A₁ B₁
  have lk := upFam_link EA EB
  have ES : Cd.eq (loSum A B).code (loSum A₁ B₁).code q h h' :=
    Cd.coprod_congr (h := h) (h' := h') (modelLevelE.{v, u} K).am (sumFam_good A B) (sumFam_good A₁ B₁)
      (sumFam_link EA EB)
  have ES' : Cd.eq (upSum A B).code (upSum A₁ B₁).code q h h' :=
    Cd.coprod_congr (nextLevel.{v, u} K).am g g₁ lk
  refine Cd.rel_loc _ _ q h h' _ _ (Loc.mono (fun s k H => ?_)
    (Cd.coprod_locally_inj (nextLevel.{v, u} K).am g hz))
  obtain ⟨b, y₁, hy₁, Rz⟩ := H
  have E1 := lk b s (K.trans k h) (K.trans k h') k
  have hy₂ := Cd.coe_el (nextLevel.{v, u} K).am (g.ok b s _) (g₁.ok b s _) E1 hy₁
  have r12 : CRel ((upFam A B).cd b s (K.trans k h)) ((upFam A₁ B₁).cd b s (K.trans k h')) s (K.refl s)
      (K.refl s) y₁ (Cd.coe (nextLevel.{v, u} K).am (g.ok b s _) (g₁.ok b s _) E1 y₁ hy₁) :=
    ⟨E1, Cd.coe_rel (nextLevel.{v, u} K).am (g.ok b s _) (g₁.ok b s _) E1 hy₁⟩
  have ESs := Cd.eq_mono _ _ q h h' ES s k
  have ESs' := Cd.eq_mono _ _ q h h' ES' s k
  have a123 : Cd.rel (loSum A B).code (loSum A B).code s (K.trans k h) (K.trans k h) (rs (fromRaw A B h z hz) k)
      (fun s' ks => ⟨Cd.inj (modelLevelE.{v, u} K).am (sumFam_good A B) ⟨b.down⟩ (K.trans k h) (dnY A B b _ y₁)
        (dnY_el A B b _ hy₁) s' ks⟩) :=
    Cd.rel_trans_self (loSum A B).ok (fromRaw_res A B hz s k)
      (Cd.rel_trans_self (loSum A B).ok
        (fromRaw_rel A B (Cd.el_mono _ hz s k) (Cd.inj_el (nextLevel.{v, u} K).am g hy₁) Rz)
        (fromRaw_inj A B b hy₁))
  have a4 : Cd.rel (loSum A B).code (loSum A₁ B₁).code s (K.trans k h) (K.trans k h')
      (fun s' ks => ⟨Cd.inj (modelLevelE.{v, u} K).am (sumFam_good A B) ⟨b.down⟩ (K.trans k h) (dnY A B b _ y₁)
        (dnY_el A B b _ hy₁) s' ks⟩)
      (fun s' ks => ⟨Cd.inj (modelLevelE.{v, u} K).am (sumFam_good A₁ B₁) ⟨b.down⟩ (K.trans k h') (dnY A₁ B₁ b _ _)
        (dnY_el A₁ B₁ b _ hy₂) s' ks⟩) :=
    inj_rel2 (modelLevelE.{v, u} K).am (sumFam_good A B) (sumFam_good A₁ B₁) ⟨b.down⟩ (dnY_el A B b _ hy₁)
      (dnY_el A₁ B₁ b _ hy₂) (K.refl s) (K.refl s) (dnY_crel A B A₁ B₁ b _ _ (K.refl s) (K.refl s) r12)
  have b1 := inj_rel2 (nextLevel.{v, u} K).am g g₁ b hy₁ hy₂ (K.refl s) (K.refl s) r12
  have b2 : Cd.rel (upSum A₁ B₁).code (upSum A₁ B₁).code s (K.trans k h') (K.trans k h') (rs z' k)
      (Cd.inj (nextLevel.{v, u} K).am g₁ b (K.trans k h') _ hy₂) :=
    Cd.rel_trans _ (upSum A B).code _ (Cd.eq_symm _ _ ESs') ESs'
      (Cd.rel_symm _ _ (Cd.rel_mono _ _ q h h' _ _ R s k))
      (Cd.rel_trans _ (upSum A B).code _ (Cd.ok_refl _ (upSum A B).ok _ _) ESs' Rz b1)
  have a5 : Cd.rel (loSum A₁ B₁).code (loSum A₁ B₁).code s (K.trans k h') (K.trans k h')
      (rs (fromRaw A₁ B₁ h' z' hz') k)
      (fun s' ks => ⟨Cd.inj (modelLevelE.{v, u} K).am (sumFam_good A₁ B₁) ⟨b.down⟩ (K.trans k h') (dnY A₁ B₁ b _ _)
        (dnY_el A₁ B₁ b _ hy₂) s' ks⟩) :=
    Cd.rel_trans_self (loSum A₁ B₁).ok (fromRaw_res A₁ B₁ hz' s k)
      (Cd.rel_trans_self (loSum A₁ B₁).ok
        (fromRaw_rel A₁ B₁ (Cd.el_mono _ hz' s k) (Cd.inj_el (nextLevel.{v, u} K).am g₁ hy₂) b2)
        (fromRaw_inj A₁ B₁ b hy₂))
  exact Cd.rel_trans _ (loSum A B).code _ (Cd.ok_refl _ (loSum A B).ok _ _) ESs a123
    (Cd.rel_trans _ (loSum A₁ B₁).code _ ESs (Cd.ok_refl _ (loSum A₁ B₁).ok _ _) a4 (Cd.rel_symm _ _ a5))

/-! ### The two maps are inverse to each other -/

/-- The injection of an element of a summand that went to the level above and back is related to its injection. -/
theorem dn_up_inj (A B : GCode (modelLevelE.{v, u} K) p) (b : ULift.{max v u} Bool) {t : K.P} (k : K.le t p)
    {y : Sec.{v, u} ((sumFam A B).L b t k) t (K.refl t)} (hy : Cd.el ((sumFam A B).cd b t k) t (K.refl t) y) :
    Cd.rel (sumU A B).code (sumU A B).code t k k
      (Cd.inj (modelLevelE.{v, u} K).am (sumFam_good A B) ⟨(ULift.up.{max v (max v u + 1)} b.down).down⟩ k
        (dnY A B ⟨b.down⟩ k (upY A B b k y)) (dnY_el A B ⟨b.down⟩ k (upY_el A B b k hy)))
      (Cd.inj (modelLevelE.{v, u} K).am (sumFam_good A B) b k y hy) :=
  match b, y, hy with
  | ⟨true⟩, _, hy => Cd.el_rel _ (Cd.inj_el (modelLevelE.{v, u} K).am (sumFam_good A B) hy)
  | ⟨false⟩, _, hy => Cd.el_rel _ (Cd.inj_el (modelLevelE.{v, u} K).am (sumFam_good A B) hy)

/-- The injection of the level above of an element of a summand of the level above that went to the level and back
is related to its injection. -/
theorem up_dn_inj (A B : GCode (modelLevelE.{v, u} K) p) (b : ULift.{max v (max v u + 1)} Bool) {t : K.P}
    (k : K.le t p) {y : Sec.{v, max v u + 1} ((upFam A B).L b t k) t (K.refl t)}
    (hy : Cd.el ((upFam A B).cd b t k) t (K.refl t) y) :
    Cd.rel (upSum A B).code (upSum A B).code t k k
      (Cd.inj (nextLevel.{v, u} K).am (upFam_good A B) ⟨(ULift.up.{max v u} b.down).down⟩ k
        (upY A B ⟨b.down⟩ k (dnY A B b k y)) (upY_el A B ⟨b.down⟩ k (dnY_el A B b k hy)))
      (Cd.inj (nextLevel.{v, u} K).am (upFam_good A B) b k y hy) :=
  match b, y, hy with
  | ⟨true⟩, _, hy => Cd.el_rel _ (Cd.inj_el (nextLevel.{v, u} K).am (upFam_good A B) hy)
  | ⟨false⟩, _, hy => Cd.el_rel _ (Cd.inj_el (nextLevel.{v, u} K).am (upFam_good A B) hy)

/-- **An element of the sum that went to the sum of the level above and back is related to itself.** -/
theorem from_to (A B : GCode (modelLevelE.{v, u} K) p) {q : K.P} {h : K.le q p} {z : Sec.{v, u} (sumU A B).L q h}
    (hz : Cd.el (sumU A B).code q h z) :
    Cd.rel (loSum A B).code (loSum A B).code q h h (fromRaw A B h (toRaw A B h z hz) (toRaw_el A B hz))
      (fun s k => ⟨z s k⟩) := by
  have g := sumFam_good A B
  refine Cd.rel_loc _ _ q h h _ _ (Loc.mono (fun s k H => ?_)
    (Cd.coprod_locally_inj (modelLevelE.{v, u} K).am g hz))
  obtain ⟨b, y₁, hy₁, Rz⟩ := H
  have a123 : Cd.rel (upSum A B).code (upSum A B).code s (K.trans k h) (K.trans k h) (rs (toRaw A B h z hz) k)
      (Cd.inj (nextLevel.{v, u} K).am (upFam_good A B) ⟨b.down⟩ (K.trans k h) (upY A B b _ y₁)
        (upY_el A B b _ hy₁)) :=
    Cd.rel_trans_self (upSum A B).ok (toRaw_res A B hz s k)
      (Cd.rel_trans_self (upSum A B).ok
        (toRaw_rel A B (Cd.el_mono _ hz s k) (Cd.inj_el (modelLevelE.{v, u} K).am g hy₁) Rz)
        (toRaw_inj A B b hy₁))
  have c : Cd.rel (loSum A B).code (loSum A B).code s (K.trans k h) (K.trans k h)
      (rs (fromRaw A B h (toRaw A B h z hz) (toRaw_el A B hz)) k)
      (fun s' ks => ⟨Cd.inj (modelLevelE.{v, u} K).am g ⟨(ULift.up.{max v (max v u + 1)} b.down).down⟩ (K.trans k h)
        (dnY A B ⟨b.down⟩ _ (upY A B b _ y₁)) (dnY_el A B ⟨b.down⟩ _ (upY_el A B b _ hy₁)) s' ks⟩) :=
    Cd.rel_trans_self (loSum A B).ok (fromRaw_res A B (toRaw_el A B hz) s k)
      (Cd.rel_trans_self (loSum A B).ok
        (fromRaw_rel A B (Cd.el_mono _ (toRaw_el A B hz) s k)
          (Cd.inj_el (nextLevel.{v, u} K).am (upFam_good A B) (upY_el A B b _ hy₁)) a123)
        (fromRaw_inj A B ⟨b.down⟩ (upY_el A B b _ hy₁)))
  have d : Cd.rel (loSum A B).code (loSum A B).code s (K.trans k h) (K.trans k h)
      (fun s' ks => ⟨Cd.inj (modelLevelE.{v, u} K).am g ⟨(ULift.up.{max v (max v u + 1)} b.down).down⟩ (K.trans k h)
        (dnY A B ⟨b.down⟩ _ (upY A B b _ y₁)) (dnY_el A B ⟨b.down⟩ _ (upY_el A B b _ hy₁)) s' ks⟩)
      (fun s' ks => ⟨z s' (K.trans ks k)⟩) :=
    Cd.rel_trans_self (sumU A B).ok (dn_up_inj A B b _ hy₁) (Cd.rel_symm _ _ Rz)
  exact Cd.rel_trans_self (loSum A B).ok c d

/-- **An element of the sum of the level above that went to the sum and back is related to itself.** -/
theorem to_from (A B : GCode (modelLevelE.{v, u} K) p) {q : K.P} {h : K.le q p}
    {z : Sec.{v, max v u + 1} (upSum A B).L q h} (hz : Cd.el (upSum A B).code q h z) :
    Cd.rel (upSum A B).code (upSum A B).code q h h
      (toRaw A B h (fun s k => (fromRaw A B h z hz s k).down) (fromRaw_el A B hz)) z := by
  have g := upFam_good A B
  refine Cd.rel_loc _ _ q h h _ _ (Loc.mono (fun s k H => ?_)
    (Cd.coprod_locally_inj (nextLevel.{v, u} K).am g hz))
  obtain ⟨b, y₁, hy₁, Rz⟩ := H
  have c0 : Cd.rel (loSum A B).code (loSum A B).code s (K.trans k h) (K.trans k h) (rs (fromRaw A B h z hz) k)
      (fun s' ks => ⟨Cd.inj (modelLevelE.{v, u} K).am (sumFam_good A B) ⟨b.down⟩ (K.trans k h) (dnY A B b _ y₁)
        (dnY_el A B b _ hy₁) s' ks⟩) :=
    Cd.rel_trans_self (loSum A B).ok (fromRaw_res A B hz s k)
      (Cd.rel_trans_self (loSum A B).ok
        (fromRaw_rel A B (Cd.el_mono _ hz s k) (Cd.inj_el (nextLevel.{v, u} K).am g hy₁) Rz)
        (fromRaw_inj A B b hy₁))
  have c : Cd.rel (upSum A B).code (upSum A B).code s (K.trans k h) (K.trans k h)
      (rs (toRaw A B h (fun s k => (fromRaw A B h z hz s k).down) (fromRaw_el A B hz)) k)
      (Cd.inj (nextLevel.{v, u} K).am g ⟨(ULift.up.{max v u} b.down).down⟩ (K.trans k h)
        (upY A B ⟨b.down⟩ _ (dnY A B b _ y₁)) (upY_el A B ⟨b.down⟩ _ (dnY_el A B b _ hy₁))) :=
    Cd.rel_trans_self (upSum A B).ok
      (toRaw_res A B (z := fun s k => (fromRaw A B h z hz s k).down) (fromRaw_el A B hz) s k)
      (Cd.rel_trans_self (upSum A B).ok
        (toRaw_rel A B (z := fun s' ks => (fromRaw A B h z hz s' (K.trans ks k)).down)
          (Cd.el_mono _ (fromRaw_el A B hz) s k)
          (Cd.inj_el (modelLevelE.{v, u} K).am (sumFam_good A B) (dnY_el A B b _ hy₁)) c0)
        (toRaw_inj A B ⟨b.down⟩ (dnY_el A B b _ hy₁)))
  exact Cd.rel_trans_self (upSum A B).ok c
    (Cd.rel_trans_self (upSum A B).ok (up_dn_inj A B b _ hy₁) (Cd.rel_symm _ _ Rz))

end Raw

/-! ## The elements of the two sums -/

section Elements

variable [XE : ExtraBase.{v, u} K]

/-- An element of the code of the level above of the sum, as an element of the sum of the level above. -/
def toEl {q : K.P} (A B : GCode (modelLevelE.{v, u} K) q) (y : GEl (liftCode (sumSec A B))) :
    GEl (sumSec.{v, max v u + 1} (XE := nextExtra.{v, u} K) (liftCode A) (liftCode B)) :=
  ⟨toRaw A B (K.refl q) (fun s k => (y.val s k).down) y.el, toRaw_el A B y.el⟩

/-- An element of the sum of the level above, as an element of the code of the level above of the sum. -/
def fromEl {q : K.P} (A B : GCode (modelLevelE.{v, u} K) q)
    (y : GEl (sumSec.{v, max v u + 1} (XE := nextExtra.{v, u} K) (liftCode A) (liftCode B))) :
    GEl (liftCode (sumSec A B)) :=
  ⟨fromRaw A B (K.refl q) y.val y.el, fromRaw_el A B y.el⟩

/-- **The elements of the sums of the level above of two elements, of two pairs of sections whose members are
equal, that are related below both stages, are related there.** -/
theorem toEl_hrel {q q' t : K.P} (A B : GCode (modelLevelE.{v, u} K) q) (A₁ B₁ : GCode (modelLevelE.{v, u} K) q')
    (kt : K.le t q) (kt' : K.le t q')
    (EA : ∀ w (k : K.le w q) (k' : K.le w q'), K.le w t →
      Cd.eq (A.sec w k).code (A₁.sec w k').code w (K.refl w) (K.refl w))
    (EB : ∀ w (k : K.le w q) (k' : K.le w q'), K.le w t →
      Cd.eq (B.sec w k).code (B₁.sec w k').code w (K.refl w) (K.refl w))
    (y : GEl (liftCode (sumSec A B))) (y' : GEl (liftCode (sumSec A₁ B₁)))
    (r : HRel (liftCode (sumSec A B)).top (liftCode (sumSec A₁ B₁)).top t kt kt' (rs y.val kt) (rs y'.val kt')) :
    HRel (sumSec.{v, max v u + 1} (XE := nextExtra.{v, u} K) (liftCode A) (liftCode B)).top
      (sumSec.{v, max v u + 1} (XE := nextExtra.{v, u} K) (liftCode A₁) (liftCode B₁)).top t kt kt'
      (rs (toEl A B y).val kt) (rs (toEl A₁ B₁ y').val kt') := by
  have ES' : Cd.eq (upSum A B).code (upSum A₁ B₁).code t kt kt' :=
    Cd.coprod_congr (nextLevel.{v, u} K).am (upFam_good A B) (upFam_good A₁ B₁) (upFam_link EA EB)
  have m : Cd.rel (upSum A B).code (upSum A₁ B₁).code t kt kt'
      (toRaw A B kt (fun s k => (y.val s (K.trans k kt)).down) (Cd.el_mono _ y.el t kt))
      (toRaw A₁ B₁ kt' (fun s k => (y'.val s (K.trans k kt')).down) (Cd.el_mono _ y'.el t kt')) :=
    toRaw_rel2 A B A₁ B₁ kt kt' EA EB (Cd.el_mono _ y.el t kt) (Cd.el_mono _ y'.el t kt') r.2
  exact ⟨ES', Cd.rel_trans _ (upSum A B).code _ (Cd.ok_refl _ (upSum A B).ok _ _) ES'
    (toRaw_res A B (z := fun s k => (y.val s k).down) y.el t kt)
    (Cd.rel_trans _ (upSum A₁ B₁).code _ ES' (Cd.ok_refl _ (upSum A₁ B₁).ok _ _) m
      (Cd.rel_symm _ _ (toRaw_res A₁ B₁ (z := fun s k => (y'.val s k).down) y'.el t kt')))⟩

/-- **The elements of the codes of the level above of the sums of two elements of the sums of the level above, of
two pairs of sections whose members are equal, that are related below both stages, are related there.** -/
theorem fromEl_hrel {q q' t : K.P} (A B : GCode (modelLevelE.{v, u} K) q)
    (A₁ B₁ : GCode (modelLevelE.{v, u} K) q') (kt : K.le t q) (kt' : K.le t q')
    (EA : ∀ w (k : K.le w q) (k' : K.le w q'), K.le w t →
      Cd.eq (A.sec w k).code (A₁.sec w k').code w (K.refl w) (K.refl w))
    (EB : ∀ w (k : K.le w q) (k' : K.le w q'), K.le w t →
      Cd.eq (B.sec w k).code (B₁.sec w k').code w (K.refl w) (K.refl w))
    (y : GEl (sumSec.{v, max v u + 1} (XE := nextExtra.{v, u} K) (liftCode A) (liftCode B)))
    (y' : GEl (sumSec.{v, max v u + 1} (XE := nextExtra.{v, u} K) (liftCode A₁) (liftCode B₁)))
    (r : HRel (sumSec.{v, max v u + 1} (XE := nextExtra.{v, u} K) (liftCode A) (liftCode B)).top
      (sumSec.{v, max v u + 1} (XE := nextExtra.{v, u} K) (liftCode A₁) (liftCode B₁)).top t kt kt'
      (rs y.val kt) (rs y'.val kt')) :
    HRel (liftCode (sumSec A B)).top (liftCode (sumSec A₁ B₁)).top t kt kt' (rs (fromEl A B y).val kt)
      (rs (fromEl A₁ B₁ y').val kt') := by
  have ES : Cd.eq (loSum A B).code (loSum A₁ B₁).code t kt kt' :=
    Cd.coprod_congr (h := kt) (h' := kt') (modelLevelE.{v, u} K).am (sumFam_good A B) (sumFam_good A₁ B₁)
      (sumFam_link EA EB)
  have m : Cd.rel (loSum A B).code (loSum A₁ B₁).code t kt kt'
      (fromRaw A B kt (rs y.val kt) (Cd.el_mono _ y.el t kt))
      (fromRaw A₁ B₁ kt' (rs y'.val kt') (Cd.el_mono _ y'.el t kt')) :=
    fromRaw_rel2 A B A₁ B₁ kt kt' EA EB (Cd.el_mono _ y.el t kt) (Cd.el_mono _ y'.el t kt') r.2
  exact ⟨ES, Cd.rel_trans _ (loSum A B).code _ (Cd.ok_refl _ (loSum A B).ok _ _) ES
    (fromRaw_res A B (z := y.val) y.el t kt)
    (Cd.rel_trans _ (loSum A₁ B₁).code _ ES (Cd.ok_refl _ (loSum A₁ B₁).ok _ _) m
      (Cd.rel_symm _ _ (fromRaw_res A₁ B₁ (z := y'.val) y'.el t kt')))⟩

end Elements

/-! ## The two functions -/

section Functions

variable [XE : ExtraBase.{v, u} K] {p : K.P} {ℓ : Nat}

/-- The code of the level above of the sum of two codes. -/
abbrev SLo (A B : GU (modelLevelE.{v, u} K) p (ℓ + 1)) : GU (nextLevel.{v, u} K) p (ℓ + 1) :=
  liftU (gSum (Nat.succ_le_succ (Nat.zero_le ℓ)) A B)

/-- The sum of the level above of the codes of the level above of two codes. -/
abbrev SUp (A B : GU (modelLevelE.{v, u} K) p (ℓ + 1)) : GU (nextLevel.{v, u} K) p (ℓ + 1) :=
  gSum.{v, max v u + 1} (XE := nextExtra.{v, u} K) (Nat.succ_le_succ (Nat.zero_le ℓ)) (liftU A) (liftU B)

/-- The members of a section at two stages below a stage are equal. -/
theorem sec_link (A : GCode (modelLevelE.{v, u} K) p) {q q' : K.P} (h : K.le q p) (h' : K.le q' p) (t : K.P) :
    ∀ w (k : K.le w q) (k' : K.le w q'), K.le w t →
      Cd.eq ((A.res h).sec w k).code ((A.res h').sec w k').code w (K.refl w) (K.refl w) :=
  fun w k _ _ => Cd.ok_refl _ (A.sec w (K.trans k h)).ok w (K.refl w)

/-- The function from the code of the level above of the sum to the sum of the level above. -/
def sumTo (A B : GU (modelLevelE.{v, u} K) p (ℓ + 1)) :
    KripkeFunction (nextCore.{v, u} K) (SLo A B) (constFamily (nextCore.{v, u} K) (SLo A B) (SUp A B)) :=
  KripkeFunction.mkConst (fun {_} h y => toEl (A.code.res h) (B.code.res h) y)
    (fun {q} h {y y'} r => (related_iff (A := (SUp A B).res h) (B := (SUp A B).res h) _ _).2
      (toEl_hrel (A.code.res h) (B.code.res h) (A.code.res h) (B.code.res h) (K.refl q) (K.refl q)
        (sec_link A.code h h q) (sec_link B.code h h q) y y'
        ((related_iff (A := (SLo A B).res h) (B := (SLo A B).res h) y y').1 r)))
    (fun {_ s} h h' y =>
      (related_iff (A := ((SUp A B).res h).res h') (B := (SUp A B).res (K.trans h' h)) _ _).2
        ((gResEl_hrel (A := (SUp A B).code.res h) h' (toEl (A.code.res h) (B.code.res h) y)).symm.trans
          (toEl_hrel (A.code.res h) (B.code.res h) (A.code.res (K.trans h' h)) (B.code.res (K.trans h' h)) h'
            (K.refl s) (sec_link A.code h (K.trans h' h) s) (sec_link B.code h (K.trans h' h) s) y
            (resR (nextCore.{v, u} K) h h' y)
            ((gResEl_hrel (A := (SLo A B).code.res h) h' y).trans
              ((related_iff (A := ((SLo A B).res h).res h') (B := (SLo A B).res (K.trans h' h)) _ _).1
                (resR_related h h' y))))))

/-- The function from the sum of the level above to the code of the level above of the sum. -/
def sumFrom (A B : GU (modelLevelE.{v, u} K) p (ℓ + 1)) :
    KripkeFunction (nextCore.{v, u} K) (SUp A B) (constFamily (nextCore.{v, u} K) (SUp A B) (SLo A B)) :=
  KripkeFunction.mkConst (fun {_} h y => fromEl (A.code.res h) (B.code.res h) y)
    (fun {q} h {y y'} r => (related_iff (A := (SLo A B).res h) (B := (SLo A B).res h) _ _).2
      (fromEl_hrel (A.code.res h) (B.code.res h) (A.code.res h) (B.code.res h) (K.refl q) (K.refl q)
        (sec_link A.code h h q) (sec_link B.code h h q) y y'
        ((related_iff (A := (SUp A B).res h) (B := (SUp A B).res h) y y').1 r)))
    (fun {_ s} h h' y =>
      (related_iff (A := ((SLo A B).res h).res h') (B := (SLo A B).res (K.trans h' h)) _ _).2
        ((gResEl_hrel (A := (SLo A B).code.res h) h' (fromEl (A.code.res h) (B.code.res h) y)).symm.trans
          (fromEl_hrel (A.code.res h) (B.code.res h) (A.code.res (K.trans h' h)) (B.code.res (K.trans h' h)) h'
            (K.refl s) (sec_link A.code h (K.trans h' h) s) (sec_link B.code h (K.trans h' h) s) y
            (resR (nextCore.{v, u} K) h h' y)
            ((gResEl_hrel (A := (SUp A B).code.res h) h' y).trans
              ((related_iff (A := ((SUp A B).res h).res h') (B := (SUp A B).res (K.trans h' h)) _ _).1
                (resR_related h h' y))))))

end Functions

end SumLift

open SumLift

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K]

/-- **The code of the level above of the sum of two codes of a level is isomorphic to the sum of the level above of
the codes of the level above of the two codes.** -/
def sumLift {p : K.P} {ℓ : Nat} (A B : GU (modelLevelE.{v, u} K) p (ℓ + 1)) :
    KIso (nextCore.{v, u} K) (liftU ((glueFullSum.{v, u} K).sum (Nat.succ_le_succ (Nat.zero_le ℓ)) A B))
      ((glueFullSum.{v, max v u + 1} (XE := nextExtra.{v, u} K) K).sum (Nat.succ_le_succ (Nat.zero_le ℓ)) (liftU A)
        (liftU B)) where
  to := sumTo A B
  inv := sumFrom A B
  inv_to := fun {_} h x => (related_iff (A := (SLo A B).res h) (B := (SLo A B).res h) _ _).2
    ⟨(GEl.hrel x).1, Cd.rel_trans_self (loSum (A.code.res h) (B.code.res h)).ok
      (from_to (A.code.res h) (B.code.res h) (z := fun s k => (x.val s k).down) x.el) (GEl.hrel x).2⟩
  to_inv := fun {_} h y => (related_iff (A := (SUp A B).res h) (B := (SUp A B).res h) _ _).2
    ⟨(GEl.hrel y).1, to_from (A.code.res h) (B.code.res h) y.el⟩

/-- The isomorphism at a later stage, for codes that are restrictions, is the restriction of the isomorphism. -/
theorem sumLift_along {p q : K.P} (h : K.le q p) {ℓ : Nat} {A B : GU (modelLevelE.{v, u} K) p (ℓ + 1)}
    {A₁ B₁ : GU (modelLevelE.{v, u} K) q (ℓ + 1)} (cA : CodeAlong (modelCoreE.{v, u} K) h A A₁)
    (cB : CodeAlong (modelCoreE.{v, u} K) h B B₁) : KIso.Along h (sumLift A B) (sumLift A₁ B₁) :=
  ⟨fun {s} h' y y₁ r =>
      (related_iff (A := (SUp A B).res (K.trans h' h)) (B := (SUp A₁ B₁).res h') _ _).2
        (toEl_hrel (A.code.res (K.trans h' h)) (B.code.res (K.trans h' h)) (A₁.code.res h') (B₁.code.res h')
          (K.refl s) (K.refl s)
          (fun w k k' _ => link_of_eq ((codeAlong_iff h A A₁).1 cA) w (K.trans k (K.trans h' h)) (K.trans k' h')
            (K.trans k' h'))
          (fun w k k' _ => link_of_eq ((codeAlong_iff h B B₁).1 cB) w (K.trans k (K.trans h' h)) (K.trans k' h')
            (K.trans k' h'))
          y y₁ ((related_iff (A := (SLo A B).res (K.trans h' h)) (B := (SLo A₁ B₁).res h') y y₁).1 r)),
    fun {s} h' y y₁ r =>
      (related_iff (A := (SLo A B).res (K.trans h' h)) (B := (SLo A₁ B₁).res h') _ _).2
        (fromEl_hrel (A.code.res (K.trans h' h)) (B.code.res (K.trans h' h)) (A₁.code.res h') (B₁.code.res h')
          (K.refl s) (K.refl s)
          (fun w k k' _ => link_of_eq ((codeAlong_iff h A A₁).1 cA) w (K.trans k (K.trans h' h)) (K.trans k' h')
            (K.trans k' h'))
          (fun w k k' _ => link_of_eq ((codeAlong_iff h B B₁).1 cB) w (K.trans k (K.trans h' h)) (K.trans k' h')
            (K.trans k' h'))
          y y₁ ((related_iff (A := (SUp A B).res (K.trans h' h)) (B := (SUp A₁ B₁).res h') y y₁).1 r))⟩

end SheafModel
