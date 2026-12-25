/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueAccLoc
import SheafModel.GlueNat
import SheafModel.FriedmanTopology

/-!
# The shift is not provable for Friedman's topology and for double negation

`Shift X` (`SheafModel/GlueAccLoc.lean`) is the introduction rule of the closure of stagewise accessibility under
covers. This file instantiates it at the real sheaf model and derives principles that are not provable.

* `emptyRel X A`: the empty relation on a code `A`: its value is the false proposition of the model, the closed
  sieve of the stages covered by the empty sieve (`botProp`).
* `not_kacc_of_bot`: at a stage covered by the empty sieve no element is stagewise accessible for the empty
  relation (every element is below itself there).
* `shift_loc_not_bot`: the shift, at the empty relation on a code with an element, gives a cover of the stage by
  stages that the empty sieve does not cover. This holds for every preorder, topology and level.
* `shift_friedman_gives_dne`: for Friedman's topology of `Q` on the preorder with one stage the empty sieve covers
  exactly when `Q`, and a cover by `G` is `(G → Q) → Q`; so the shift for all `Q` gives `¬¬Q → Q` for all `Q`.
* `srchRel t p`: the order of the unbounded search for `t : Nat → Nat → Bool`, as a relation on the natural numbers
  of the sheaf model (`NatModel.gNat`): the pairs and the top element are decoded from the numerals by `dec`, a
  surjection that need not be injective (`dec_surj`). Its value is the closed sieve "on a cover the two elements
  are numerals whose decodings are in the order" (`srchProp`).
* `hit_of_kacc`, `kacc_of_hit`: an element with the decoding `(n, k)` that is stagewise accessible gives an end of
  the search for `n`; conversely, if the empty sieve covers no stage, an end of the search gives stagewise
  accessibility. Both hold for every preorder and topology.
* `shift_nn_gives_sigma_dns`: the shift for double negation on the preorder with one stage gives the
  double-negation shift for `Σ⁰₁` predicates.
-/

set_option autoImplicit false

universe v u

namespace SheafModel.ShiftTest

open Sheaf Sheaf.Glue

/-! ## The empty relation -/

section Empty

variable {K : BasePreorder.{v}} [Topology K] (X : Glue.Level.{v, u} K)

/-- The false proposition of the sheaf model: the closed sieve of the stages covered by the empty sieve. -/
def botProp (q : K.P) : GProp.{v, u} q where
  P := fun s _ => Bot s
  mono := fun _ _ H t kt => Loc.res H t kt
  closed := fun _ _ H => Loc.join H

/-- The code of level `0` of the false proposition. -/
def botU (q : K.P) : GU X q 0 :=
  ⟨(botProp.{v, u} q).toCode X, fun _ => ⟨botProp.{v, u} q, rfl⟩⟩

/-- **The empty relation** on a code: its value at every two elements is the false proposition. -/
def emptyRel {p : K.P} {ℓ : Nat} (A : GU X p ℓ) : KripkeRelation (glueCore X) A where
  rel := fun {q} _ _ _ => botU X q
  coh := fun {_ s} _ h' _ _ _ _ _ _ =>
    GU.codeEq_of_iff (X := X) (GU.res (botU X _) h') (botU X s) fun _ _ => Iff.rfl

variable {X}

/-- At a stage covered by the empty sieve no element is stagewise accessible for the empty relation. -/
theorem not_kacc_of_bot {p : K.P} {ℓ : Nat} {A : GU X p ℓ} {q : K.P} {h : K.le q p}
    {x : ((glueCore X).S q).El ((glueCore X).resU h A)} (a : KAcc (glueCore X) (emptyRel X A) h x) : ¬ Bot q := by
  induction a with
  | intro h x _ ih =>
    exact fun b => ih (K.refl _) (resR (glueCore X) h (K.refl _) x) ((botProp _).elem (X := X) b) b

/-- **The shift at the empty relation**: every stage that carries an element of some code is covered by stages
that the empty sieve does not cover. -/
theorem shift_loc_not_bot (hS : Shift X) {p : K.P} {ℓ : Nat} (A : GU X p ℓ) (x : GEl A.code) :
    Loc p (fun t _ => ¬ Bot t) :=
  Loc.mono (fun _ _ a => not_kacc_of_bot a)
    (hS (emptyRel X A) (K.refl p) x fun _ _ r =>
      Loc.mono (fun _ _ f => f.elim) ((botProp _).holds_of_el (X := X) r))

/-- The true proposition of the sheaf model. -/
def trueProp (q : K.P) : GProp.{v, u} q where
  P := fun _ _ => True
  mono := fun _ _ _ _ _ => trivial
  closed := fun _ _ _ => trivial

variable (X)

/-- The code of level `0` of the true proposition. -/
def trueU (q : K.P) : GU X q 0 :=
  ⟨(trueProp.{v, u} q).toCode X, fun _ => ⟨trueProp.{v, u} q, rfl⟩⟩

variable {X}

/-- **The shift gives a cover of every stage by stages that the empty sieve does not cover.** -/
theorem shift_loc_not_bot' (hS : Shift X) (p : K.P) : Loc p (fun t _ => ¬ Bot t) :=
  shift_loc_not_bot hS (trueU X p) ((trueProp p).elem (X := X) trivial)

end Empty

/-! ## The preorder with one stage -/

/-- The preorder with one stage. -/
@[reducible] def Pt : BasePreorder.{0} where
  P := PUnit
  le := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ => trivial

theorem bot_friedman_iff (Q : Prop) (p : Pt.P) : @Bot Pt (Topology.friedman Q) p ↔ Q :=
  ⟨fun H => H p trivial fun s _ m => (m s trivial).elim, fun a _ _ _ => a⟩

theorem loc_friedman_pt (Q : Prop) (p : Pt.P) (G : ∀ s : Pt.P, Pt.le s p → Prop) :
    @Loc Pt (Topology.friedman Q) p G ↔ ((G p trivial → Q) → Q) :=
  ⟨fun H f => H p trivial fun _ _ m => f (m p trivial), fun H _ _ n => H fun g => n p trivial fun _ _ => g⟩

/-- **The shift for Friedman's topology on the preorder with one stage, at the level of the sheaf model, is
double-negation elimination.** -/
theorem shift_friedman_gives_dne
    (H : ∀ Q : Prop, @Shift Pt (Topology.friedman Q) (@modelLevel.{0, u} Pt (Topology.friedman Q))) :
    ∀ Q : Prop, ¬¬ Q → Q := by
  intro Q nnq
  let _ : Topology Pt := Topology.friedman Q
  exact (loc_friedman_pt Q PUnit.unit (fun t _ => ¬ Bot t)).1 (shift_loc_not_bot' (H Q) PUnit.unit)
    fun nb => absurd (fun q => nb ((bot_friedman_iff Q PUnit.unit).2 q)) nnq

/-! ## The order of an unbounded search, on the natural numbers -/

/-- One step of the walk through the pairs of natural numbers along the antidiagonals. -/
def step : Nat × Nat → Nat × Nat
  | (0, k) => (k + 1, 0)
  | (n + 1, k) => (n, k + 1)

/-- The walk through the pairs of natural numbers along the antidiagonals. -/
def walk : Nat → Nat × Nat
  | 0 => (0, 0)
  | a + 1 => step (walk a)

theorem walk_down : ∀ j n k a, walk a = (n + j, k) → ∃ a', walk a' = (n, k + j) := by
  intro j
  induction j with
  | zero => exact fun n k a e => ⟨a, e⟩
  | succ j ih =>
    intro n k a e
    have e' : walk (a + 1) = (n + j, k + 1) := congrArg step e
    exact (ih n (k + 1) (a + 1) e').elim fun a' ea =>
      ⟨a', ea.trans (congrArg (fun m => (n, m)) (Nat.succ_add k j))⟩

theorem walk_row : ∀ d, ∃ a, walk a = (d, 0) := by
  intro d
  induction d with
  | zero => exact ⟨0, rfl⟩
  | succ d ih =>
    refine ih.elim fun a e => ?_
    have e0 : walk a = (0 + d, 0) := e.trans (congrArg (fun m => (m, 0)) (Nat.zero_add d).symm)
    refine (walk_down d 0 0 a e0).elim fun a' e' => ?_
    have e1 : walk (a' + 1) = (0 + d + 1, 0) := congrArg step e'
    exact ⟨a' + 1, e1.trans (congrArg (fun m => (m + 1, 0)) (Nat.zero_add d))⟩

/-- The walk reaches every pair. -/
theorem walk_surj (n k : Nat) : ∃ a, walk a = (n, k) :=
  (walk_row (n + k)).elim fun a e => (walk_down k n 0 a e).elim fun a' e' =>
    ⟨a', e'.trans (congrArg (fun m => (n, m)) (Nat.zero_add k))⟩

/-- The decoding of a natural number: `0` is the top element, `a + 1` is the pair that the walk reaches at `a`. -/
def dec : Nat → Option (Nat × Nat)
  | 0 => none
  | a + 1 => some (walk a)

theorem dec_surj (n k : Nat) : ∃ a, dec a = some (n, k) :=
  (walk_surj n k).elim fun a e => ⟨a + 1, congrArg some e⟩

/-- The order of an unbounded search: `(n, k + 1)` is below `(n, k)` when the search for `n` has not ended at `k`,
and every `(n, 0)` is below the top element. -/
inductive rT (t : Nat → Nat → Bool) : Option (Nat × Nat) → Option (Nat × Nat) → Prop where
  | top (n : Nat) : rT t (some (n, 0)) none
  | step (n k : Nat) : t n k = false → rT t (some (n, k + 1)) (some (n, k))

theorem rT_of_eq {t : Nat → Nat → Bool} {o o' : Option (Nat × Nat)} {a b : Nat} (ea : dec a = o) (eb : dec b = o')
    (r : rT t o o') : rT t (dec a) (dec b) := by
  subst ea
  subst eb
  exact r

theorem rT_cast {t : Nat → Nat → Bool} {o' : Option (Nat × Nat)} {a b b' : Nat} (e : b = b') (eb : dec b' = o')
    (r : rT t (dec a) (dec b)) : rT t (dec a) o' := by
  subst e
  subst eb
  exact r

theorem rT_step_inv {t : Nat → Nat → Bool} {o : Option (Nat × Nat)} {n k : Nat} (r : rT t o (some (n, k))) :
    o = some (n, k + 1) ∧ t n k = false := by
  cases r with
  | step _ _ hf => exact ⟨rfl, hf⟩

theorem rT_top_inv {t : Nat → Nat → Bool} {o : Option (Nat × Nat)} (r : rT t o none) : ∃ n, o = some (n, 0) := by
  cases r with
  | top n => exact ⟨n, rfl⟩

/-! ## The order of the search as a relation on the natural numbers of the sheaf model -/

section Search

open NatModel

variable {K : BasePreorder.{v}} [Topology K]

/-- The raw element `x` of the natural numbers at `q` is the numeral `a` at the later stage `s`. -/
abbrev Num (a : Nat) {q : K.P} (x : NSec.{v, u} K q q (K.refl q)) (s : K.P) (k : K.le s q) : Prop :=
  NRel s k k (rs x k) (numRaw.{v, u} a s k)

theorem Num.mono {a : Nat} {q : K.P} {x : NSec.{v, u} K q q (K.refl q)} {s : K.P} {k : K.le s q} (r : Num a x s k)
    (w : K.P) (kw : K.le w s) : Num a x w (K.trans kw k) :=
  NRel.mono (x := rs x k) (y := numRaw.{v, u} a s k) r w kw

/-- A numeral is a numeral at every later stage. -/
theorem num_numRaw (a : Nat) {q : K.P} (s : K.P) (k : K.le s q) : Num a (numRaw.{v, u} a q (K.refl q)) s k :=
  numRaw_rel.{v, u} a s k k

/-- Two raw elements related along an arrow of stages are the same numerals at the later stages. -/
theorem num_transfer {q s : K.P} {h' : K.le s q} {x : NSec.{v, u} K q q (K.refl q)}
    {x' : NSec.{v, u} K s s (K.refl s)} (ex : NRel s h' (K.refl s) (rs x h') x') {a : Nat} {w : K.P}
    (j : K.le w s) : Num a x w (K.trans j h') ↔ Num a x' w j :=
  ⟨fun r => (NRel.trans (NRel.symm (NRel.mono ex w j)) r).trans (numRaw_rel.{v, u} a w (K.trans j h') j),
    fun r => (NRel.trans (NRel.mono ex w j) r).trans (numRaw_rel.{v, u} a w j (K.trans j h'))⟩

/-- A raw element that is two numerals at a stage: the values are equal on a cover. -/
theorem num_inj {a b : Nat} {q : K.P} {x : NSec.{v, u} K q q (K.refl q)} {s : K.P} {k : K.le s q}
    (ra : Num a x s k) (rb : Num b x s k) : Loc s (fun _ _ => a = b) :=
  numRaw_inj (NRel.trans (NRel.symm ra) rb)

/-- The raw element is, on a cover of the stage `s`, a numeral with the decoding `o`. -/
def IsCode (o : Option (Nat × Nat)) {q : K.P} (x : NSec.{v, u} K q q (K.refl q)) (s : K.P) (k : K.le s q) : Prop :=
  Loc s (fun w kw => ∃ a, Num a x w (K.trans kw k) ∧ dec a = o)

variable (t : Nat → Nat → Bool)

/-- The proposition "`y` is below `x` in the order of the search": on a cover the two elements are numerals whose
decodings are in the order. A closed sieve. -/
def srchProp {q : K.P} (y x : NSec.{v, u} K q q (K.refl q)) : GProp.{v, u} q where
  P := fun s k => Loc s (fun w kw =>
    ∃ a b, Num a y w (K.trans kw k) ∧ Num b x w (K.trans kw k) ∧ rT t (dec a) (dec b))
  mono := fun _ _ H w kw => Loc.res H w kw
  closed := fun _ _ H => Loc.join H

/-- The code of level `0` of the order of the search. -/
def srchU {q : K.P} (y x : NSec.{v, u} K q q (K.refl q)) : GU (modelLevel.{v, u} K) q 0 :=
  ⟨(srchProp t y x).toCode _, fun _ => ⟨srchProp t y x, rfl⟩⟩

/-- The restriction of an element of the natural numbers is related to an element: the raw elements are
related. -/
theorem nrel_of_related {p q s : K.P} (h : K.le q p) (h' : K.le s q) (x : GEl ((gNat.{v, u} K p).res h).code)
    (x' : GEl ((gNat.{v, u} K p).res (K.trans h' h)).code)
    (rx : Related ((modelCore.{v, u} K).S s) ((modelCore.{v, u} K).resEl h' x) x') :
    NRel s h' (K.refl s) (rs x.val h') x'.val :=
  ((gResEl_hrel h' x).trans
    ((related_iff (A := ((gNat.{v, u} K p).res h).res h') (B := (gNat.{v, u} K p).res (K.trans h' h)) _ _).1 rx)).2

/-- **The order of the search as a relation on the natural numbers of the sheaf model.** -/
def srchRel (p : K.P) : KripkeRelation (modelCore.{v, u} K) (gNat.{v, u} K p) where
  rel := fun {_} _ y x => srchU t y.val x.val
  coh := fun {_ _} h h' x y x' y' rx ry =>
    GU.codeEq_of_iff (X := modelLevel.{v, u} K) (GU.res (srchU t x.val y.val) h') (srchU t x'.val y'.val) fun _ k =>
      ⟨fun H => Loc.mono (fun _ kw G => G.elim fun a G => G.elim fun b G =>
          ⟨a, b, (num_transfer (nrel_of_related h h' x x' rx) (K.trans kw k)).1 G.1,
            (num_transfer (nrel_of_related h h' y y' ry) (K.trans kw k)).1 G.2.1, G.2.2⟩) H,
        fun H => Loc.mono (fun _ kw G => G.elim fun a G => G.elim fun b G =>
          ⟨a, b, (num_transfer (nrel_of_related h h' x x' rx) (K.trans kw k)).2 G.1,
            (num_transfer (nrel_of_related h h' y y' ry) (K.trans kw k)).2 G.2.1, G.2.2⟩) H⟩

variable {t}

/-- The proof of the order of the search, from the numerals on a cover. -/
def srchEl {q : K.P} {y x : NSec.{v, u} K q q (K.refl q)}
    (H : Loc q (fun w kw => ∃ a b, Num a y w kw ∧ Num b x w kw ∧ rT t (dec a) (dec b))) : GEl (srchU t y x).code :=
  (srchProp t y x).elem (X := modelLevel.{v, u} K) H

theorem srchHolds {q : K.P} {y x : NSec.{v, u} K q q (K.refl q)} (r : GEl (srchU t y x).code) :
    Loc q (fun w kw => ∃ a b, Num a y w kw ∧ Num b x w kw ∧ rT t (dec a) (dec b)) :=
  (srchProp t y x).holds_of_el (X := modelLevel.{v, u} K) r

/-- The numerals of the restriction of an element. -/
theorem num_resR {p q s : K.P} (h : K.le q p) (h' : K.le s q) (y : GEl ((gNat.{v, u} K p).res h).code) {a : Nat}
    {w : K.P} (j : K.le w s) :
    Num a y.val w (K.trans j h') ↔ Num a (resR (modelCore.{v, u} K) h h' y).val w j :=
  num_transfer (resR_nrel K h h' y) j

/-- **A stagewise accessible element with the decoding `(n, k)`: the search for `n` ends.** -/
theorem hit_of_kacc {p q : K.P} {h : K.le q p}
    {y : ((modelCore.{v, u} K).S q).El ((modelCore.{v, u} K).resU h (gNat.{v, u} K p))}
    (a : KAcc (modelCore.{v, u} K) (srchRel t p) h y) :
    ∀ n k, IsCode (some (n, k)) y.val q (K.refl q) → ∃ k', t n k' = true := by
  induction a with
  | @intro q h y _ ih =>
    intro n k c
    match hb : t n k with
    | true => exact ⟨k, hb⟩
    | false =>
      refine (dec_surj n (k + 1)).elim fun a₁ e₁ => ?_
      refine ih (K.refl q) (numAt.{v, u} K (K.trans (K.refl q) h) a₁) ?_ n (k + 1)
        (Loc.unit fun w kw => ⟨a₁, num_numRaw a₁ w _, e₁⟩)
      exact srchEl (Loc.mono (fun w kw G => G.elim fun b G =>
        ⟨a₁, b, num_numRaw a₁ w _, (num_resR h (K.refl q) y kw).1 G.1, rT_of_eq e₁ G.2 (rT.step n k hb)⟩) c)

/-- A predecessor of an element with the decoding `(n, k)` has the decoding `(n, k + 1)`, and the search for `n`
has not ended at `k`. -/
theorem pred_code {p q s : K.P} (h : K.le q p) (h' : K.le s q) (y : GEl ((gNat.{v, u} K p).res h).code)
    (z : GEl ((gNat.{v, u} K p).res (K.trans h' h)).code)
    (r : GEl (srchU t z.val (resR (modelCore.{v, u} K) h h' y).val).code) {n k : Nat}
    (c : IsCode (some (n, k)) y.val q (K.refl q)) :
    Loc s (fun w kw => ∃ a, Num a z.val w kw ∧ dec a = some (n, k + 1) ∧ t n k = false) :=
  Loc.join (Loc.mono (fun _ kw G => G.1.elim fun a G1 => G1.elim fun b G1 => G.2.elim fun b' G2 =>
      Loc.mono (fun w' kw' (e : b = b') =>
        ⟨a, G1.1.mono w' kw', rT_step_inv (rT_cast e G2.2 G1.2.2)⟩)
        (num_inj G1.2.1 ((num_resR h h' y kw).1 G2.1)))
    (Loc.and (srchHolds r) (Loc.res c s h')))

/-- **An element with the decoding `(n, k)` is stagewise accessible when the search for `n` ends**, if the empty
sieve covers no stage. -/
theorem kacc_of_hit (nb : ∀ s : K.P, ¬ Bot s) {p : K.P} (n : Nat) :
    ∀ d k {q : K.P} (h : K.le q p) (y : GEl ((gNat.{v, u} K p).res h).code),
      IsCode (some (n, k)) y.val q (K.refl q) → t n (k + d) = true →
      KAcc (modelCore.{v, u} K) (srchRel t p) h y := by
  intro d
  induction d with
  | zero =>
    intro k q h y c ht
    refine KAcc.intro (C := modelCore.{v, u} K) (R := srchRel t p) h y fun {s} h' z r => ?_
    exact absurd (Loc.mono (fun _ _ G => G.elim fun _ G => Bool.noConfusion (ht.symm.trans G.2.2))
      (pred_code h h' y z r c)) (nb s)
  | succ d ih =>
    intro k q h y c ht
    refine KAcc.intro (C := modelCore.{v, u} K) (R := srchRel t p) h y fun {s} h' z r => ?_
    exact ih (k + 1) (K.trans h' h) z
      (Loc.mono (fun _ _ G => G.elim fun a G => ⟨a, G.1, G.2.1⟩) (pred_code h h' y z r c))
      ((Nat.succ_add k d).symm ▸ ht)

end Search

/-! ## Double negation on the preorder with one stage -/

theorem bot_nn_false (p : Pt.P) : ¬ @Bot Pt Topology.nn p :=
  fun H => H p trivial fun t _ m => m t trivial

theorem loc_nn_pt (p : Pt.P) (G : ∀ s : Pt.P, Pt.le s p → Prop) :
    @Loc Pt Topology.nn p G ↔ ¬¬ G p trivial :=
  ⟨fun H ng => H p trivial fun _ _ m => ng (m p trivial), fun nn _ _ n => nn fun g => n p trivial fun _ _ => g⟩

section NN

open NatModel

/-- **The shift for double negation on the preorder with one stage, at the level of the sheaf model, is the
double-negation shift for `Σ⁰₁` predicates.** -/
theorem shift_nn_gives_sigma_dns (H : @Shift Pt Topology.nn (@modelLevel.{0, u} Pt Topology.nn)) :
    ∀ t : Nat → Nat → Bool, (∀ n, ¬¬ ∃ k, t n k = true) → ¬¬ ∀ n, ∃ k, t n k = true := by
  intro t hyp nall
  let _ : Topology Pt := Topology.nn
  have L := H (srchRel.{0, u} t PUnit.unit) (Pt.refl PUnit.unit) (gNum.{0, u} Pt PUnit.unit 0)
    (fun {s} h' y r => (loc_nn_pt s _).2 fun na => by
      have H' := srchHolds r
      have c : Loc s (fun w (kw : Pt.le w s) => ∃ n a, Num.{0, u} a y.val w kw ∧ dec a = some (n, 0)) :=
        Loc.join (Loc.mono (fun w kw G => G.elim fun a G => G.elim fun b G =>
          Loc.mono (fun w' kw' (e : b = 0) => (rT_top_inv (rT_cast e rfl G.2.2)).elim fun n en =>
              ⟨n, a, G.1.mono w' kw', en⟩)
            (num_inj G.2.1 ((num_resR (Pt.refl PUnit.unit) h' (gNum.{0, u} Pt PUnit.unit 0) kw).1
              (num_numRaw 0 w _)))) H')
      exact (loc_nn_pt s _).1 c fun G => G.elim fun n G => G.elim fun a G => hyp n fun hk => hk.elim fun k hk =>
        na (kacc_of_hit bot_nn_false n k 0 _ _
          (Loc.unit fun w kw => ⟨a, (num_resR _ _ y kw).1 (G.1.mono w kw), G.2⟩) ((Nat.zero_add k).symm ▸ hk)))
  refine (loc_nn_pt PUnit.unit _).1 L fun a => nall fun n => ?_
  refine (dec_surj n 0).elim fun a₀ e₀ => ?_
  exact hit_of_kacc (KAcc.inv a (Pt.refl PUnit.unit) (numAt.{0, u} Pt _ a₀)
    (srchEl (Loc.unit fun w kw =>
      ⟨a₀, 0, num_numRaw a₀ w _, (num_resR _ _ _ kw).1 ((num_resR _ _ (gNum.{0, u} Pt PUnit.unit 0) _).1
        (num_numRaw 0 w _)), rT_of_eq e₀ rfl (rT.top n)⟩))) n 0
    (Loc.unit fun w kw => ⟨a₀, num_numRaw a₀ w _, e₀⟩)

end NN

end SheafModel.ShiftTest
