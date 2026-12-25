/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.Pi

/-!
# Propositions, and the subobject classifier

The types of level `0` of the realizability model satisfy proof irrelevance (`omega_prop_irrel`) and
propositional extensionality (`omega_prop_ext`).

They do not classify all subsingleton types when the algebra has two distinct values
(`omegaF_false`). In the category of assemblies they classify the `¬¬`-closed subobjects only (van
Oosten, *Realizability*, §1.5; Hyland, *The effective topos*, 1982, for the topos in which all
subobjects are classified).

The counterexample is a family over the assembly with elements `true` and `false` in which every value
realizes both. Its fibre at `true` has one element, realized by `c₀` only, and its fibre at `false` one
element, realized by `c₁` only. If a proposition classified this family, then one value would track the
map back to the family. Applied to a common realizer of both points it would return both `c₀` and `c₁`.
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} (P : A.PCA)

/-- **Proof irrelevance** for the types of level `0`. -/
theorem omega_prop_irrel {Γ : Assembly.{u, w} P} (s t : (assemblyCwF P).Tm 0 Γ)
    (h : (assemblyCwF P).tp s = (assemblyCwF P).tp t) : s = t := by
  obtain ⟨Ts, ss, ts⟩ := s
  obtain ⟨Tt, st, tt⟩ := t
  change Ts = Tt at h
  subst h
  exact Tm.ext' rfl fun γ => heq_of_eq (nabla_subsingleton (Ts.2 rfl γ) _ _)

theorem nabla_eq_of_iff {Y Z : Assembly.{u, w} P} (hY : IsNabla Y) (hZ : IsNabla Z)
    (f : Y.X → Z.X) (g : Z.X → Y.X) : Y = Z := by
  obtain ⟨p, rfl⟩ := hY
  obtain ⟨q, rfl⟩ := hZ
  have : p = q := propext ⟨fun h => (f ⟨⟨h⟩⟩).down.down, fun h => (g ⟨⟨h⟩⟩).down.down⟩
  subst this
  rfl

/-- **`propext`** for the types of level `0`. -/
theorem omega_prop_ext {Γ : Assembly.{u, w} P} (Pp Q : (assemblyCwF P).Ty 0 Γ)
    (f : (assemblyCwF P).Tm 0 ((assemblyCwF P).ext Γ Pp)) (g : (assemblyCwF P).Tm 0 ((assemblyCwF P).ext Γ Q))
    (hf : (assemblyCwF P).tp f = (assemblyCwF P).subTy ((assemblyCwF P).p Pp) Q)
    (hg : (assemblyCwF P).tp g = (assemblyCwF P).subTy ((assemblyCwF P).p Q) Pp) : Pp = Q := by
  apply Subtype.ext
  funext γ
  exact nabla_eq_of_iff P (Pp.2 rfl γ) (Q.2 rfl γ)
    (fun x => castCarrier hf ⟨γ, x⟩ (f.sec ⟨γ, x⟩)) (fun y => castCarrier hg ⟨γ, y⟩ (g.sec ⟨γ, y⟩))

/-! ## The counterexample to the classifier -/

/-- The ∇ assembly of `Bool`. -/
def nablaBool : Assembly.{u, w} P where
  X := ULift.{w} Bool
  R _ a := P.D a
  total _ := ⟨P.k, P.k_D⟩
  val _ _ h := h

/-- The one-point assembly realised by `c` only. -/
def onePoint (c : A.V) (hc : P.D c) : Assembly.{u, w} P where
  X := PUnit
  R _ a := a = c
  total _ := ⟨c, rfl⟩
  val _ _ h := h ▸ hc

/-- The family of one-point assemblies, realised by `c₀` at `true` and `c₁` at `false`. -/
def onePointFamily (c₀ c₁ : A.V) (h₀ : P.D c₀) (h₁ : P.D c₁) : (assemblyCwF P).Ty 1 (nablaBool P) :=
  ⟨fun b => if b.down then onePoint P c₀ h₀ else onePoint P c₁ h₁, fun h => absurd h Nat.one_ne_zero⟩

theorem onePointFamily_X (c₀ c₁ : A.V) (h₀ : P.D c₀) (h₁ : P.D c₁) (b : ULift.{w} Bool) :
    ((onePointFamily.{u, w} P c₀ c₁ h₀ h₁).1 b).X = PUnit := by
  cases b with | up b => cases b <;> rfl

theorem onePointFamily_R (c₀ c₁ : A.V) (h₀ : P.D c₀) (h₁ : P.D c₁) (b : Bool)
    (x : ((onePointFamily.{u, w} P c₀ c₁ h₀ h₁).1 ⟨b⟩).X) (a : A.V) :
    ((onePointFamily.{u, w} P c₀ c₁ h₀ h₁).1 ⟨b⟩).R x a ↔ a = if b then c₀ else c₁ := by
  cases b <;> exact Iff.rfl

theorem onePointFamily_sub (c₀ c₁ : A.V) (h₀ : P.D c₀) (h₁ : P.D c₁) :
    (assemblyCwF.{u, w} P).IsSubsingleton (onePointFamily.{u, w} P c₀ c₁ h₀ h₁) := by
  intro Δ σ s t hs ht
  refine Tm.ext' (hs.trans ht.symm) fun δ => ?_
  obtain ⟨Ts, ss, _⟩ := s
  obtain ⟨Tt, st, _⟩ := t
  change Ts = _ at hs
  change Tt = _ at ht
  subst hs ht
  apply heq_of_eq
  have e := onePointFamily_X P c₀ c₁ h₀ h₁ (σ.f δ)
  have : ∀ (X : Type w) (_ : X = PUnit) (x y : X), x = y := by
    intro X hX x y
    subst hX
    rfl
  exact this _ e _ _

theorem R_of_eq {ℓ : Nat} {Γ : Assembly.{u, w} P} {T T' : Ty ℓ Γ} (h : T = T') (γ : Γ.X)
    (x : (T.1 γ).X) (a : A.V) (hx : (T.1 γ).R x a) : ∃ x', (T'.1 γ).R x' a := by
  subst h
  exact ⟨x, hx⟩

/-- **The classifier of all subsingleton types fails** in the natural model of assemblies over a
PCA with two distinct values: no `OmegaF` has a total `NoContent` (`OmegaF.NoContentTotal`). -/
theorem omegaF_false (c₀ c₁ : A.V) (h₀ : P.D c₀) (h₁ : P.D c₁) (hne : c₀ ≠ c₁)
    (O : (assemblyCwF.{u, w} P).OmegaF) (hT : O.NoContentTotal) : False := by
  let S := onePointFamily.{u, w} P c₀ c₁ h₀ h₁
  have hS : (assemblyCwF.{u, w} P).IsSubsingleton S := onePointFamily_sub P c₀ c₁ h₀ h₁
  let Cl := O.classify S hS (hT S)
  -- the points of `ext Γ Cl` over `true` and `false`, from `classifyIn`
  have hpt : ∀ b : Bool, ((Cl.1 ⟨b⟩)).X := by
    intro b
    have x : (S.1 ⟨b⟩).X := cast (onePointFamily_X P c₀ c₁ h₀ h₁ ⟨b⟩).symm PUnit.unit
    exact castCarrier (O.tp_classifyIn S hS (hT S)) ⟨⟨b⟩, x⟩
      ((O.classifyIn S hS (hT S)).sec ⟨⟨b⟩, x⟩)
  -- one realizer of both points
  obtain ⟨p, hp, -⟩ := P.pairOf_exists P.k_D P.k_D
  have hreal : ∀ b : Bool, ((assemblyCwF P).ext (nablaBool P) Cl).R ⟨⟨b⟩, hpt b⟩ p := fun b =>
    ⟨P.k, P.k, P.k_D, nabla_R (Cl.2 rfl ⟨b⟩) _ _ P.k_D, hp⟩
  obtain ⟨r, -, hr⟩ := (O.classifyOut S hS (hT S)).tracked
  have hval : ∀ b : Bool, ∃ v, A.app r p v ∧ v = if b then c₀ else c₁ := by
    intro b
    obtain ⟨v, hv, hv'⟩ := hr ⟨⟨b⟩, hpt b⟩ p (hreal b)
    obtain ⟨x', hx'⟩ := R_of_eq P (O.tp_classifyOut S hS (hT S)) _ _ v hv'
    exact ⟨v, hv, (onePointFamily_R P c₀ c₁ h₀ h₁ b x' v).mp hx'⟩
  obtain ⟨v₀, hv₀, e₀⟩ := hval true
  obtain ⟨v₁, hv₁, e₁⟩ := hval false
  exact hne (by simpa [e₀, e₁] using P.det hv₀ hv₁)

end Realizability
