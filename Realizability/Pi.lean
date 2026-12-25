/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.NaturalModel
import Cwf.Formers

/-!
# `Π`-types of assemblies

The `Π`-type of a family `B` over `T` depends on the level of `B`.

* At a positive level its elements are the tracked sections of `B`, and a realizer of a section is a
  value that tracks it (`arrowAssembly`). This is Kleene's realizability of implication and of the
  universal quantifier. `λ` is tracked by currying (`PCA.curry`), application by `PCA.applyPair`.
* At level `0` the family consists of propositions, and the `Π`-type is the proposition `∀ x, B x`
  (`nablaPi`). So the universe of propositions is impredicative.

An element of `nabla P p` is recovered from a proof that there is one (`nablaElem`), by `propext` and
without choice. The rules `β` and `η` are equalities.
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} {P : A.PCA}

/-! ## ∇ assemblies -/

theorem nabla_X {Y : Assembly.{u, w} P} (hY : IsNabla Y) : Y.X = ULift.{w} (PLift (Nonempty Y.X)) := by
  obtain ⟨p, rfl⟩ := hY
  show ULift (PLift p) = ULift (PLift (Nonempty (ULift (PLift p))))
  have : p = Nonempty (ULift.{w} (PLift p)) :=
    propext ⟨fun h => ⟨⟨⟨h⟩⟩⟩, fun ⟨⟨⟨h⟩⟩⟩ => h⟩
  rw [← this]

/-- An element of a ∇ assembly from its inhabitation (no choice: `propext` only). -/
def nablaElem {Y : Assembly.{u, w} P} (hY : IsNabla Y) (h : Nonempty Y.X) : Y.X :=
  cast (nabla_X hY).symm ⟨⟨h⟩⟩

theorem nabla_subsingleton {Y : Assembly.{u, w} P} (hY : IsNabla Y) (y y' : Y.X) : y = y' := by
  obtain ⟨p, rfl⟩ := hY
  rcases y with ⟨⟨_⟩⟩
  rcases y' with ⟨⟨_⟩⟩
  rfl

theorem nabla_R {Y : Assembly.{u, w} P} (hY : IsNabla Y) (y : Y.X) (a : A.V) (ha : P.D a) :
    Y.R y a := by
  obtain ⟨p, rfl⟩ := hY
  exact ha

/-! ## Kleene realizability and the ∇ product -/

/-- **The Kleene exponential** of a family: tracked sections, realised by their trackers. -/
def arrowAssembly (X : Assembly.{u, w} P) (Y : X.X → Assembly.{u, w} P) : Assembly.{u, w} P where
  X := {f : (x : X.X) → (Y x).X // Tracked X Y f}
  R f e := P.D e ∧ ∀ x a, X.R x a → ∃ b, A.app e a b ∧ (Y x).R (f.1 x) b
  total f := f.2
  val _ _ h := h.1

/-- The ∇ product of a family of ∇ propositions. -/
def nablaPi (X : Assembly.{u, w} P) (Y : X.X → Assembly.{u, w} P) : Assembly.{u, w} P :=
  nabla P (∀ x, Nonempty (Y x).X)

/-- The `Π` of a family, by the level of the codomain. -/
def piAssembly : Nat → (X : Assembly.{u, w} P) → (X.X → Assembly.{u, w} P) → Assembly.{u, w} P
  | 0, X, Y => nablaPi X Y
  | _ + 1, X, Y => arrowAssembly X Y

theorem piAssembly_nabla (ℓ : Nat) : (ℓ' : Nat) → (X : Assembly.{u, w} P) → (Y : X.X → Assembly.{u, w} P) →
    Level.imax ℓ ℓ' = 0 → IsNabla (piAssembly ℓ' X Y)
  | 0, _, _, _ => ⟨_, rfl⟩
  | n + 1, _, _, h => absurd h (Nat.ne_of_gt (Nat.lt_of_lt_of_le n.succ_pos (Nat.le_max_right ℓ (n + 1))))

/-- The `Π`-type former on families. -/
def piTy {ℓ ℓ' : Nat} {Γ : Assembly.{u, w} P} (T : Ty ℓ Γ) (B : Ty ℓ' (extAssembly Γ T)) :
    Ty (Level.imax ℓ ℓ') Γ :=
  ⟨fun γ => piAssembly ℓ' (T.1 γ) (fun x => B.1 ⟨γ, x⟩), fun h _ => piAssembly_nabla ℓ ℓ' _ _ h⟩

/-! ## Tracking `λ` and its inverse -/

/-- The fibre of a tracked section over `ext Γ X` at a point of `Γ` is tracked (by `curry`). -/
theorem tracked_fiber {Γ : Assembly.{u, w} P} {X : Γ.X → Assembly.{u, w} P}
    {Y : (sigAssembly Γ X).X → Assembly.{u, w} P} {s : (z : (sigAssembly Γ X).X) → (Y z).X}
    (h : Tracked (sigAssembly Γ X) Y s) (γ : Γ.X) : Tracked (X γ) (fun x => Y ⟨γ, x⟩) (fun x => s ⟨γ, x⟩) := by
  obtain ⟨r, hrD, hr⟩ := h
  obtain ⟨c, -, hc⟩ := P.curry hrD
  obtain ⟨d, hd⟩ := Γ.total γ
  obtain ⟨e, -, heD, he⟩ := hc (Γ.val γ d hd)
  refine ⟨e, heD, fun x a ha => ?_⟩
  obtain ⟨p, hp, -⟩ := P.pairOf_exists (Γ.val γ d hd) ((X γ).val x a ha)
  obtain ⟨b, hb, hb'⟩ := hr ⟨γ, x⟩ p ⟨d, a, hd, ha, hp⟩
  exact ⟨b, (he ((X γ).val x a ha)).mpr ⟨p, hp, hb⟩, hb'⟩

/-- **`λ` is tracked** (by `curry`). -/
theorem tracked_lam {Γ : Assembly.{u, w} P} {X : Γ.X → Assembly.{u, w} P}
    {Y : (sigAssembly Γ X).X → Assembly.{u, w} P} {s : (z : (sigAssembly Γ X).X) → (Y z).X}
    (h : Tracked (sigAssembly Γ X) Y s) :
    Tracked Γ (fun γ => arrowAssembly (X γ) (fun x => Y ⟨γ, x⟩))
      (fun γ => ⟨fun x => s ⟨γ, x⟩, tracked_fiber h γ⟩) := by
  obtain ⟨r, hrD, hr⟩ := h
  obtain ⟨c, hcD, hc⟩ := P.curry hrD
  refine ⟨c, hcD, fun γ d hd => ?_⟩
  obtain ⟨e, hce, heD, he⟩ := hc (Γ.val γ d hd)
  refine ⟨e, hce, heD, fun x a ha => ?_⟩
  obtain ⟨p, hp, -⟩ := P.pairOf_exists (Γ.val γ d hd) ((X γ).val x a ha)
  obtain ⟨b, hb, hb'⟩ := hr ⟨γ, x⟩ p ⟨d, a, hd, ha, hp⟩
  exact ⟨b, (he ((X γ).val x a ha)).mpr ⟨p, hp, hb⟩, hb'⟩

/-- **Application is tracked** (by `applyPair`). -/
theorem tracked_app {Γ : Assembly.{u, w} P} {X : Γ.X → Assembly.{u, w} P}
    {Y : (sigAssembly Γ X).X → Assembly.{u, w} P}
    {g : (γ : Γ.X) → (arrowAssembly (X γ) (fun x => Y ⟨γ, x⟩)).X}
    (h : Tracked Γ (fun γ => arrowAssembly (X γ) (fun x => Y ⟨γ, x⟩)) g) :
    Tracked (sigAssembly Γ X) Y (fun z => (g z.1).1 z.2) := by
  obtain ⟨r, hrD, hr⟩ := h
  obtain ⟨u, huD, hu⟩ := P.applyPair hrD
  refine ⟨u, huD, fun z p hp => ?_⟩
  obtain ⟨d, a, hd, ha, hda⟩ := hp
  have hdD := Γ.val _ _ hd
  have haD := (X z.1).val _ _ ha
  obtain ⟨e, he, -, he'⟩ := hr z.1 d hd
  obtain ⟨b, hb, hb'⟩ := he' z.2 a ha
  exact ⟨b, (hu (P.pairOf_D hdD haD hda)).mpr
    ⟨d, a, e, P.fst_pair hdD haD hda, P.snd_pair hdD haD hda, he, hb⟩, hb'⟩

/-! ## `λ` and its inverse, by the level of the codomain -/

/-- The sections of `λ b`. -/
def lamSection : (ℓ' : Nat) → {ℓ : Nat} → {Γ : Assembly.{u, w} P} → (T : Ty ℓ Γ) →
    (b : Tm ℓ' (extAssembly Γ T)) → (γ : Γ.X) → (piAssembly ℓ' (T.1 γ) (fun x => b.ty.1 ⟨γ, x⟩)).X
  | 0, _, _, _, b, γ => ⟨⟨fun x => ⟨b.sec ⟨γ, x⟩⟩⟩⟩
  | _ + 1, _, _, _, b, γ => ⟨fun x => b.sec ⟨γ, x⟩, tracked_fiber b.tracked γ⟩

theorem lamSection_tracked : (ℓ' : Nat) → {ℓ : Nat} → {Γ : Assembly.{u, w} P} → (T : Ty ℓ Γ) →
    (b : Tm ℓ' (extAssembly Γ T)) →
    Tracked Γ (fun γ => piAssembly ℓ' (T.1 γ) (fun x => b.ty.1 ⟨γ, x⟩)) (lamSection ℓ' T b)
  | 0, _, _, _, _ => Tracked.toNablaLike (fun _ _ _ h => h) _
  | _ + 1, _, _, _, b => tracked_lam b.tracked

/-- The sections of the inverse of `λ`. -/
def unlamSection : (ℓ' : Nat) → {ℓ : Nat} → {Γ : Assembly.{u, w} P} → (T : Ty ℓ Γ) →
    (B : Ty ℓ' (extAssembly Γ T)) → (g : (γ : Γ.X) → (piAssembly ℓ' (T.1 γ) (fun x => B.1 ⟨γ, x⟩)).X) →
    (z : (extAssembly Γ T).X) → (B.1 z).X
  | 0, _, _, _, B, g, z => nablaElem (B.2 rfl z) ((g z.1).down.down z.2)
  | _ + 1, _, _, _, _, g, z => (g z.1).1 z.2

theorem unlamSection_tracked : (ℓ' : Nat) → {ℓ : Nat} → {Γ : Assembly.{u, w} P} → (T : Ty ℓ Γ) →
    (B : Ty ℓ' (extAssembly Γ T)) → (g : (γ : Γ.X) → (piAssembly ℓ' (T.1 γ) (fun x => B.1 ⟨γ, x⟩)).X) →
    Tracked Γ (fun γ => piAssembly ℓ' (T.1 γ) (fun x => B.1 ⟨γ, x⟩)) g →
    Tracked (extAssembly Γ T) B.1 (unlamSection ℓ' T B g)
  | 0, _, _, _, B, _, _ =>
    Tracked.toNablaLike (fun z y a ha => nabla_R (B.2 rfl z) y a ha) _
  | _ + 1, _, _, _, _, _, h => tracked_app h

variable (P)

/-- **`Π`-types** in the natural model of assemblies. -/
def pi : (assemblyCwF P).PiF Level.imax where
  Pi T B := piTy T B
  subTy_Pi _ _ _ := rfl
  lam {_ ℓ' _} T b := ⟨piTy T b.ty, lamSection ℓ' T b, lamSection_tracked ℓ' T b⟩
  tp_lam _ _ := rfl
  subTm_lam {_ ℓ' _ _} σ T b := by
    refine Tm.ext' rfl fun δ => ?_
    cases ℓ' <;> rfl
  unlam {_ ℓ' _} T B f h := ⟨B, unlamSection ℓ' T B (fun γ => castCarrier h γ (f.sec γ)),
    unlamSection_tracked ℓ' T B _ (tracked_castCarrier h f.tracked)⟩
  tp_unlam _ _ _ _ := rfl
  unlam_lam {_ ℓ' _} T b h := by
    refine Tm.ext' rfl fun z => ?_
    cases ℓ' with
    | zero => exact heq_of_eq (nabla_subsingleton (b.ty.2 rfl z) _ _)
    | succ n => rfl
  lam_unlam {_ ℓ' _} T B f h := by
    obtain ⟨Tf, sf, tf⟩ := f
    cases h
    refine Tm.ext' rfl fun γ => ?_
    cases ℓ' with
    | zero => exact heq_of_eq (nabla_subsingleton ⟨_, rfl⟩ _ _)
    | succ n => rfl

end Realizability
