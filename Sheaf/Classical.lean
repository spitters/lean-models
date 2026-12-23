/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Classifier

/-!
# Classical logic in the sheaves for the double negation

Is every closed sieve stable under the double negation of the sheaf model? This depends on the metatheory. Over every
preorder, excluded middle in Lean gives the elimination of double negation for all propositions of the sheaves for the dense
topology (`Tm.doubleNegElim_of_em`). Over the preorder with one point, this elimination gives in turn the elimination of
double negation in Lean (`dne_of_doubleNegElim`).

The stable sieves (`Sieve.Stable`) contain their double negation. They are closed (`Sieve.Stable.closed`), form a sheaf
(`Ty.IsSheaf.omegaStable`) and are all closed sieves under excluded middle (`Sieve.stable_of_closed`). Their logic is classical
without any assumption:

* `Tm.stable_dne`: the elimination of double negation.
* `Tm.stable_em`: excluded middle, for the disjunction `Tm.stableOr`, the double negation of the union.
* `Tm.stableOr_inl`, `Tm.stableOr_inr`, `Tm.stableOr_elim`: this disjunction is the least upper bound among the stable sieves.
-/

set_option autoImplicit false

universe u

namespace Sheaf

-- The existential form of the topology (`Topology.exist`).
attribute [local instance] Topology.exist

open Sheaf.Setoid (Proof SmallSetoid)

variable {K : BasePreorder.{u}}

/-! ## Stable sieves -/

/-- A sieve is stable when it contains its Kripke double negation. -/
abbrev Sieve.Stable {p : K.P} (S : Sieve K p) : Prop :=
  ∀ q (h : K.le q p), (Sieve.neg (Sieve.neg S)).1 q h → S.1 q h

/-- A stable sieve is closed. -/
theorem Sieve.Stable.closed {p : K.P} {S : Sieve K p} (hS : S.Stable) (q : K.P) (h : K.le q p)
    (x : (Sieve.j S).1 q h) : S.1 q h :=
  hS q h (Sieve.j_imp_nn S h x)

/-- The Kripke negation of a sieve is stable. -/
theorem Sieve.neg_stable {p : K.P} (S : Sieve K p) : (Sieve.neg S).Stable :=
  fun _ _ x s h' y => x s h' fun t h'' n => n t (K.refl t) ((S.2 _ _ _ h'' y))

/-- Sieves that agree below `h` have negations that agree below `h`. -/
theorem Sieve.neg_R {p q : K.P} {h : K.le q p} {S : Sieve K p} {T : Sieve K q}
    (e : ∀ s (h' : K.le s q), S.1 s (K.trans h' h) ↔ T.1 s h') (s : K.P) (h' : K.le s q) :
    (Sieve.neg S).1 s (K.trans h' h) ↔ (Sieve.neg T).1 s h' :=
  ⟨fun x t k y => x t k ((e t (K.trans k h')).mpr y),
    fun x t k y => x t k ((e t (K.trans k h')).mp y)⟩

/-- Under excluded middle of the metatheory every closed sieve is stable. -/
theorem Sieve.stable_of_closed (em : ∀ φ : Prop, φ ∨ ¬ φ) {p : K.P} {S : Sieve K p}
    (hS : ∀ q (h : K.le q p), (Sieve.j S).1 q h → S.1 q h) : S.Stable := by
  intro q h x
  refine hS q h fun s h' => ?_
  rcases em (∃ t, ∃ h'' : K.le t s, S.1 t (K.trans h'' (K.trans h' h))) with y | y
  · exact y
  · exact (x s h' fun t h'' stable => y ⟨t, h'', stable⟩).elim

section Terms

variable {Γ Δ : Ctx K}

/-! ## Negation -/

/-- The negation of a closed proposition, as a closed proposition. -/
def Tm.closedNot (P : Tm Γ (Ty.omegaDense Γ)) : Tm Γ (Ty.omegaDense Γ) where
  V := fun p γ => ⟨Sieve.neg (P.V p γ).1, (Sieve.neg_stable _).closed⟩
  R := fun {_ _ h _ _} r => Sieve.neg_R (h := h) (P.R r)

/-! ## Double-negation elimination for `Ω¬¬` is equivalent to excluded middle -/

/-- Under excluded middle of the metatheory, every closed proposition satisfies double-negation
elimination, as an identity of the model. -/
def Tm.doubleNegElim_of_em (em : ∀ φ : Prop, φ ∨ ¬ φ) (P : Tm Γ (Ty.omegaDense Γ)) :
    Tm Γ (Ty.id (Tm.closedNot (Tm.closedNot P)) P) where
  V := fun p γ => ⟨⟨fun s _ =>
    ⟨fun x => Sieve.stable_of_closed em (P.V p γ).2 s _ x,
      fun x => (Sieve.neg_stable (Sieve.neg (P.V p γ).1)) s _
        fun t k n => n t (K.refl t) fun u k' y => y u (K.refl u)
          ((P.V p γ).1.2 _ _ _ (K.trans k' k) x)⟩⟩⟩
  R := fun _ => trivial

/-- The one-point preorder. -/
def BasePreorder.pt : BasePreorder.{u} where
  P := PUnit
  le := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ => trivial

/-- The closed proposition of the one-point preorder given by a proposition of the
metatheory. -/
def pointProp (φ : Prop) : Tm (unit (BasePreorder.pt.{u})) (Ty.omegaDense (unit BasePreorder.pt)) where
  V := fun _ _ => ⟨⟨fun _ _ => φ, fun _ _ _ _ x => x⟩, fun _ _ x => by
    obtain ⟨_, _, y⟩ := x ⟨⟩ trivial
    exact y⟩
  R := fun _ _ _ => Iff.rfl

/-- If every closed proposition over the one-point preorder satisfies double-negation
elimination as an identity of the model, the metatheory has double-negation elimination. -/
theorem dne_of_doubleNegElim
    (H : ∀ P : Tm (unit (BasePreorder.pt.{u})) (Ty.omegaDense (unit BasePreorder.pt)),
      Tm (unit BasePreorder.pt) (Ty.id (Tm.closedNot (Tm.closedNot P)) P))
    (φ : Prop) (nn : ¬ ¬ φ) : φ :=
  ((H (pointProp φ)).V ⟨⟩ ⟨⟩).down.down ⟨⟩ trivial |>.mp fun _ _ n =>
    nn fun y => n ⟨⟩ trivial y

/-! ## The stable propositions -/

/-- The stable sieves: the propositions of the ¬¬-sheaves with ¬¬-stable truth. -/
def Ty.omegaStable (Γ : Ctx K) : Ty Γ where
  V := fun p _ => {S : Sieve K p // S.Stable}
  R := fun r S T => (Ty.omega Γ).R r S.1 T.1
  R_refl := fun p γ S => (Ty.omega Γ).R_refl p γ S.1
  R_symm := fun e => (Ty.omega Γ).R_symm e
  R_trans := fun e e' => (Ty.omega Γ).R_trans e e'
  res := fun {_ _ h _ _} _ S => ⟨Sieve.res h S.1, fun q h' x => S.2 q (K.trans h' h) x⟩
  res_R := fun r S => (Ty.omega Γ).res_R r S.1
  R_func := fun e e' => (Ty.omega Γ).R_func e e'

/-- A family of stable sieves as a family of closed sieves. -/
def stableFam {p : K.P} {γ : Γ.V p} {C : Cover K p} (x : Fam (Ty.omegaStable Γ) γ C) :
    Fam (Ty.omegaDense Γ) γ C :=
  fun q h m γ' r => ⟨(x q h m γ' r).1, (x q h m γ' r).2.closed⟩

theorem glueSieve_stable {p : K.P} {γ : Γ.V p} {C : Cover K p} {x : Fam (Ty.omegaStable Γ) γ C}
    (c : Fam.Compat x) : (glueSieve (stableFam x)).Stable := by
  intro t ht N u hu m γu r
  refine (x u _ m γu r).2 u (K.refl u) fun s hs NT => ?_
  refine N s (K.trans hs hu) fun v kv Gv => ?_
  have mv : C.C v (K.trans (K.trans kv hs) (K.trans hu ht)) := C.mono u v _ (K.trans kv hs) m
  have Tv := Gv v (K.refl v) mv (Γ.res (K.trans kv hs) γu) (Γ.R_trans r (Γ.res_R _ γu))
  exact NT v kv ((c u v _ (K.trans kv hs) m mv γu _ r (Γ.res_R _ γu) v (K.refl v)).mpr Tv)

/-- The stable propositions form a sheaf. -/
def Ty.IsSheaf.omegaStable : (Ty.omegaStable Γ).IsSheaf where
  separated := by
    intro p γ S hS U W H
    have agree : ∀ q (h : K.le q p), S.1 q h → (U.1.1 q h ↔ W.1.1 q h) := fun q h m =>
      H q h m (Γ.res h γ) (Γ.res_R h γ) ((Ty.omegaStable Γ).res (Γ.res_R h γ) U)
        ((Ty.omegaStable Γ).res (Γ.res_R h γ) W) ((Ty.omegaStable Γ).res_R _ U)
        ((Ty.omegaStable Γ).res_R _ W) q (K.refl q)
    have dir : ∀ (U W : (Ty.omegaStable Γ).V p γ),
        (∀ q (h : K.le q p), S.1 q h → U.1.1 q h → W.1.1 q h) →
        ∀ s (h' : K.le s p), U.1.1 s h' → W.1.1 s h' := by
      intro U W ag s h' Us
      refine W.2.closed s h' fun v kv => ?_
      obtain ⟨w, kw, mw⟩ := hS v (K.trans kv h')
      exact ⟨w, kw, ag w _ mw (U.1.2 s w h' (K.trans kw kv) Us)⟩
    exact fun s h' => ⟨dir U W (fun q h m => (agree q h m).mp) s h',
      dir W U (fun q h m => (agree q h m).mpr) s h'⟩
  glue := fun _ _ _ x c => ⟨glueSieve (stableFam x), glueSieve_stable c⟩
  glue_amalg := fun p γ C x c =>
    Ty.IsSheaf.omegaClosed.glue_amalg p γ C (stableFam x) c

/-! ## The Boolean logic of the stable propositions -/

/-- Truth. -/
def Tm.stableTop : Tm Γ (Ty.omegaStable Γ) where
  V := fun _ _ => ⟨⟨fun _ _ => True, fun _ _ _ _ x => x⟩, fun _ _ _ => trivial⟩
  R := fun _ _ _ => Iff.rfl

/-- Negation of a stable proposition. -/
def Tm.stableNot (P : Tm Γ (Ty.omegaStable Γ)) : Tm Γ (Ty.omegaStable Γ) where
  V := fun p γ => ⟨Sieve.neg (P.V p γ).1, Sieve.neg_stable _⟩
  R := fun {_ _ h _ _} r => Sieve.neg_R (h := h) (P.R r)

/-- The union of two sieves. -/
def Sieve.or {p : K.P} (S T : Sieve K p) : Sieve K p :=
  ⟨fun q h => S.1 q h ∨ T.1 q h, fun _ _ _ h' x => x.elim (fun y => .inl (S.2 _ _ _ h' y))
    (fun y => .inr (T.2 _ _ _ h' y))⟩

/-- Disjunction of stable propositions: the double negation of the union. -/
def Tm.stableOr (P Q : Tm Γ (Ty.omegaStable Γ)) : Tm Γ (Ty.omegaStable Γ) where
  V := fun p γ => ⟨Sieve.neg (Sieve.neg (Sieve.or (P.V p γ).1 (Q.V p γ).1)), Sieve.neg_stable _⟩
  R := fun {_ _ h _ _} r => Sieve.neg_R (h := h) (Sieve.neg_R (h := h) fun s h' =>
    or_congr (P.R r s h') (Q.R r s h'))

/-- The disjunction is an upper bound. -/
theorem Tm.stableOr_inl (P Q : Tm Γ (Ty.omegaStable Γ)) {p : K.P} (γ : Γ.V p) {q : K.P}
    (h : K.le q p) (x : (P.V p γ).1.1 q h) : ((Tm.stableOr P Q).V p γ).1.1 q h :=
  fun s h' n => n s (K.refl s) (.inl ((P.V p γ).1.2 _ _ _ h' x))

theorem Tm.stableOr_inr (P Q : Tm Γ (Ty.omegaStable Γ)) {p : K.P} (γ : Γ.V p) {q : K.P}
    (h : K.le q p) (x : (Q.V p γ).1.1 q h) : ((Tm.stableOr P Q).V p γ).1.1 q h :=
  fun s h' n => n s (K.refl s) (.inr ((Q.V p γ).1.2 _ _ _ h' x))

/-- The disjunction is the least upper bound among stable propositions. -/
theorem Tm.stableOr_elim (P Q R : Tm Γ (Ty.omegaStable Γ)) {p : K.P} (γ : Γ.V p)
    (hP : ∀ q (h : K.le q p), (P.V p γ).1.1 q h → (R.V p γ).1.1 q h)
    (hQ : ∀ q (h : K.le q p), (Q.V p γ).1.1 q h → (R.V p γ).1.1 q h) {q : K.P}
    (h : K.le q p) (x : ((Tm.stableOr P Q).V p γ).1.1 q h) : (R.V p γ).1.1 q h :=
  (R.V p γ).2 q h fun s h' nR => x s h' fun t h'' y => nR t h''
    (y.elim (hP _ _) (hQ _ _))

/-- Double-negation elimination for stable propositions, as an identity of the model. -/
def Tm.stable_dne (P : Tm Γ (Ty.omegaStable Γ)) : Tm Γ (Ty.id (Tm.stableNot (Tm.stableNot P)) P) where
  V := fun p γ => ⟨⟨fun s _ =>
    ⟨fun x => (P.V p γ).2 s _ x,
      fun x t k n => n t (K.refl t) ((P.V p γ).1.2 _ _ _ k x)⟩⟩⟩
  R := fun _ => trivial

/-- Excluded middle for stable propositions, as an identity of the model: the disjunction of a
proposition and its negation is true. -/
def Tm.stable_em (P : Tm Γ (Ty.omegaStable Γ)) :
    Tm Γ (Ty.id (Tm.stableOr P (Tm.stableNot P)) Tm.stableTop) where
  V := fun _ _ => ⟨⟨fun _ _ =>
    ⟨fun _ => trivial, fun _ t _ n =>
      n t (K.refl t) (.inr fun u k' y => n u k' (.inl y))⟩⟩⟩
  R := fun _ => trivial

end Terms

end Sheaf
