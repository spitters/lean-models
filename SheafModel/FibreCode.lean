/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.UniverseCode

/-!
# The fibre of a level as a code of the next level

The terms of a type `A` of a level form, below the stage of `A`, a presheaf of codes over the lifted stages: at a stage `q` the
code is a `Σ` over all terms at `q` with the equation that the type of the term is `A` as family. The relation of this code and
the equality of two such codes are relational, so related types have equal codes without `propext`.

* `liftDescentCode`: the resulting code with descent data over the context of a type of the level.
* `fiberIso`: its decoding is the fibre of the level.
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf
open Sheaf.Setoid (SmallSetoid CodedSetoid)
open Sheaf

variable {K : BasePreorder.{u}} {Ty₀ Tm₀ : SetoidPresheaf.{u, u} K} (tp₀ : SetoidPresheaf.Hom Tm₀ Ty₀)

/-! ## The fibre code at a stage -/

/-- The carrier of the fibre code at a stage: an element of `Tm₀`, its self-relation, and the
(propositional) identity. -/
abbrev FiberCarrier (q : K.P) : Type u :=
  (z : Tm₀.V q) × (_ : PLift (Tm₀.R (K.refl q) z z)) × PUnit.{u + 1}

/-- **The fibre of `tp₀` over `a`, at the stage `q`**: the `Σ`-code of the embedded elements with
the identity of their type and `a`. -/
def fiberCode (q : K.P) (a : Ty₀.V q) : Code (FiberCarrier (Tm₀ := Tm₀) q) :=
  .sigma (fun z => Tm₀.R (K.refl q) z z) (.embed (Tm₀.stageSetoid q))
    (fun z _ => .id (.embed (Ty₀.stageSetoid q)) (tp₀.map q z) a)

/-- **Fibre codes over related types are equal codes.** -/
theorem fiberCode_eq {q : K.P} {a a' : Ty₀.V q} (e : Ty₀.R (K.refl q) a a') :
    (fiberCode tp₀ q a).eq (fiberCode tp₀ q a') :=
  ⟨rfl, fun _ => ⟨fun d => ⟨rfl, d⟩, fun ⟨_, d⟩ => d⟩, fun _ => ⟨fun d => ⟨rfl, d⟩, fun ⟨_, d⟩ =>
      d⟩,
    fun _ _ _ _ r => r.elim fun _ r => ⟨rfl, ⟨rfl, tp₀.rel r⟩, ⟨rfl, e⟩⟩,
    fun x d => ⟨x, d, ⟨rfl, d⟩⟩, fun x d => ⟨x, d, ⟨rfl, d⟩⟩⟩

/-- The relation of fibre codes: the first components related, the type of the first one the
type of its code. -/
theorem fiberRel_fst {q : K.P} {a b : Ty₀.V q} {x y : FiberCarrier (Tm₀ := Tm₀) q}
    (r : (fiberCode tp₀ q a).rel (fiberCode tp₀ q b) x y) : Tm₀.R (K.refl q) x.1 y.1 :=
  r.1.elim fun _ r => r

theorem fiberRel_snd {q : K.P} {a b : Ty₀.V q} {x y : FiberCarrier (Tm₀ := Tm₀) q}
    (r : (fiberCode tp₀ q a).rel (fiberCode tp₀ q b) x y) : Ty₀.R (K.refl q) (tp₀.map q x.1) a :=
  r.2.elim fun _ r => r

theorem fiberRel_mk {q : K.P} {a b : Ty₀.V q} {x y : FiberCarrier (Tm₀ := Tm₀) q}
    (e₁ : Tm₀.R (K.refl q) x.1 y.1) (e₂ : Ty₀.R (K.refl q) (tp₀.map q x.1) a) :
    (fiberCode tp₀ q a).rel (fiberCode tp₀ q b) x y :=
  ⟨⟨rfl, e₁⟩, ⟨rfl, e₂⟩⟩

/-- The fibre code as a code of the universe. -/
def fiberCodedSetoid (q : K.P) (a : Ty₀.V q) : CodedSetoid.{u} :=
  ⟨FiberCarrier (Tm₀ := Tm₀) q, ⟨fiberCode tp₀ q a, fiberCode_eq tp₀ (Ty₀.R_refl q a)⟩⟩

/-- The type of a restricted element lies over the restricted type. -/
theorem tp_res_over {p q s : K.P} (h : K.le q p) (h' : K.le s q) (A : Ty₀.V p) (z : Tm₀.V q)
    (e : Ty₀.R (K.refl q) (tp₀.map q z) (Ty₀.res h A)) :
    Ty₀.R (K.refl s) (tp₀.map s (Tm₀.res h' z)) (Ty₀.res (K.trans h' h) A) :=
  SetoidPresheaf.R_func' Ty₀ e (tp₀.rel (Tm₀.res_R h' z)) (SetoidPresheaf.R_desc Ty₀ (Ty₀.res_R h A) (Ty₀.res_R _ A))

/-- The restriction of an element of a fibre carrier. -/
def fiberRes {q s : K.P} (h' : K.le s q) (x : FiberCarrier (Tm₀ := Tm₀) q) : FiberCarrier (Tm₀ := Tm₀) s :=
  ⟨Tm₀.res h' x.1, ⟨Tm₀.R_refl s _⟩, ⟨⟩⟩

/-- **The fibre over `A` as a presheaf of codes** below the stage of `A`, over the lifted
stages. -/
def liftCodePresheaf {p : (BasePreorder.lift K).P} (A : Ty₀.V p.down) : CodePresheaf (BasePreorder.lift K) p where
  c q h := fiberCodedSetoid tp₀ q.down (Ty₀.res h A)
  ρ _ _ _ h' x := fiberRes h' x
  ρ_rel _ _ h h' _ _ r :=
    fiberRel_mk tp₀ (SetoidPresheaf.R_func' Tm₀ (fiberRel_fst tp₀ r) (Tm₀.res_R h' _) (Tm₀.res_R h' _))
      (tp_res_over tp₀ h h' A _ (fiberRel_snd tp₀ r))
  ρ_refl q h _ r :=
    fiberRel_mk tp₀ (Tm₀.R_func (Tm₀.res_R (K.refl q.down) _) (Tm₀.R_refl q.down _))
      (tp_res_over tp₀ h (K.refl q.down) A _ (fiberRel_snd tp₀ r))
  ρ_trans _ _ _ h h' h'' _ r :=
    fiberRel_mk tp₀ (SetoidPresheaf.res_res Tm₀ h' h'' _)
      (tp_res_over tp₀ (K.trans h' h) h'' A _ (tp_res_over tp₀ h h' A _ (fiberRel_snd tp₀ r)))

/-! ## Over the context of a type -/

/-- The context of a type of the level, over the lifted stages. -/
abbrev ctxTy₀ (Ty₀ : SetoidPresheaf.{u, u} K) : Ctx (BasePreorder.lift K) := ext (unit (BasePreorder.lift K)) (tyOf Ty₀)

/-- **The fibre codes as a term of the presheaf universe over the context of a type.** -/
def liftCodeTm : Tm (ctxTy₀ Ty₀) (Ty.U (ctxTy₀ Ty₀)) where
  V q γ := liftCodePresheaf tp₀ (p := q) γ.2.down
  R {_ _ h _ _} r :=
    ⟨fun _ h' => fiberCode_eq tp₀ (Ty₀.R_func (Ty₀.res_R _ _) (Ty₀.R_trans r.snd (Ty₀.res_R h' _))),
      fun _ _ h' h'' _ _ e =>
        fiberRel_mk tp₀ (SetoidPresheaf.R_func' Tm₀ (fiberRel_fst tp₀ e) (Tm₀.res_R h'' _) (Tm₀.res_R h'' _))
          (tp_res_over tp₀ (K.trans h' h) h'' _ _ (fiberRel_snd tp₀ e))⟩

/-- **The fibre of `tp₀`** over the type of the context: the elements whose type is related to
it. -/
def fiberTy : Ty (ctxTy₀ Ty₀) where
  V q γ := ULift.{u + 1} {z : Tm₀.V q.down // Ty₀.R (K.refl q.down) (tp₀.map q.down z) γ.2.down}
  R {_ _ h _ _} _ x y := Tm₀.R h x.down.1 y.down.1
  R_refl _ _ x := Tm₀.R_refl _ x.down.1
  R_symm e := Tm₀.R_symm e
  R_trans e e' := Tm₀.R_trans e e'
  res {_ _ h _ _} r x :=
    ⟨⟨Tm₀.res h x.down.1, SetoidPresheaf.R_func' Ty₀ x.down.2 (tp₀.rel (Tm₀.res_R h _)) r.snd⟩⟩
  res_R {_ _ h _ _} _ x := Tm₀.res_R h x.down.1
  R_func e e' := Tm₀.R_func e e'

/-- **The decoding of the fibre codes is the fibre**, up to isomorphism. -/
def fiberIso : Ty.Iso (fiberTy tp₀) (ElCode (liftCodeTm tp₀)) where
  to _ _ x := ⟨⟨⟨x.down.1, ⟨Tm₀.R_refl _ _⟩, ⟨⟩⟩,
    fiberRel_mk tp₀ (Tm₀.R_refl _ _) (Ty₀.R_trans x.down.2 (Ty₀.res_R _ _))⟩⟩
  inv _ _ x := ⟨⟨x.down.1.1, Ty₀.R_trans (fiberRel_snd tp₀ x.down.2) (Ty₀.R_symm (Ty₀.res_R _ _))⟩⟩
  to_R {_ q h _ γ'} _ x _ e := fiberRel_mk tp₀ (b := Ty₀.res (K.refl q.down) γ'.2.down) (Tm₀.R_func
      (Tm₀.res_R h _) e)
    (SetoidPresheaf.R_func' Ty₀ x.down.2 (tp₀.rel (Tm₀.res_R h _)) (Ty₀.res_R h _))
  inv_R {_ q h _ γ'} _ _ _ e :=
    Tm₀.R_trans (Tm₀.res_R h _) (fiberRel_fst tp₀ (b := Ty₀.res (K.refl q.down) γ'.2.down) e)
  inv_to _ _ x := Tm₀.R_refl _ x.down.1
  to_inv q γ x := fiberRel_mk tp₀ (b := Ty₀.res (K.refl q.down) γ.2.down) (Tm₀.R_func (Tm₀.res_R _ _)
      (Tm₀.R_refl _ _))
    (tp_res_over tp₀ (K.refl q.down) (K.refl q.down) γ.2.down _ (fiberRel_snd tp₀ x.down.2))

section Sheaf

variable [Topology K]

/-- **The fibre is a sheaf** when the elements form a sheaf and the types are separated. -/
def fiberTy_sheaf (hTm : Tm₀.IsSheaf) (hTy : Ty₀.IsSheaf) : (fiberTy tp₀).IsSheaf where
  separated p γ S hS a b H := hTm.separated p.down (sieveDown S) hS a.down.1 b.down.1 (fun q h hq =>
    H ⟨q⟩ h hq _ ((ctxTy₀ Ty₀).res_R h γ) ((fiberTy tp₀).res ((ctxTy₀ Ty₀).res_R h γ) a)
      ((fiberTy tp₀).res ((ctxTy₀ Ty₀).res_R h γ) b) (Tm₀.res_R h _) (Tm₀.res_R h _))
  glue p γ C x hx :=
    have hc : SetoidPresheaf.CoverFamily.Compat (X := Tm₀) (C := Cover.down C) (fun q h m =>
        (x ⟨q⟩ h ⟨Wit.lift m.1, m.2⟩ _ ((ctxTy₀ Ty₀).res_R h γ)).down.1) :=
      fun q s h h' _ _ => hx ⟨q⟩ ⟨s⟩ h h' _ _ _ _ ((ctxTy₀ Ty₀).res_R h γ)
        (Ctx.res_edge (ctxTy₀ Ty₀) h h' (K.trans h' h) ((ctxTy₀ Ty₀).res_R h γ)
          ((ctxTy₀ Ty₀).res_R _ γ))
    ⟨⟨hTm.glue p.down (Cover.down C) _ hc,
      hTy.separated p.down (Cover.down C).sieve (Cover.down C).sieve_dense _ _ fun q h hq => hq.elim fun
          m =>
        have e₁ := hTm.glue_amalg p.down (Cover.down C) _ hc q h m
        have e₃ := (x ⟨q⟩ h ⟨Wit.lift m.1, m.2⟩ _ ((ctxTy₀ Ty₀).res_R h γ)).down.2
        Ty₀.R_trans (Ty₀.R_func (Ty₀.res_R h _) (Ty₀.R_trans (tp₀.rel e₁) e₃))
          (Ty₀.R_symm (Ty₀.R_func (Ty₀.res_R h _) ((ctxTy₀ Ty₀).res_R h γ).snd))⟩⟩
  glue_amalg p γ C x hx q h m γ' r := by
    have hc : SetoidPresheaf.CoverFamily.Compat (X := Tm₀) (C := Cover.down C) (fun q h m =>
        (x ⟨q⟩ h ⟨Wit.lift m.1, m.2⟩ _ ((ctxTy₀ Ty₀).res_R h γ)).down.1) :=
      fun q s h h' _ _ => hx ⟨q⟩ ⟨s⟩ h h' _ _ _ _ ((ctxTy₀ Ty₀).res_R h γ)
        (Ctx.res_edge (ctxTy₀ Ty₀) h h' (K.trans h' h) ((ctxTy₀ Ty₀).res_R h γ)
          ((ctxTy₀ Ty₀).res_R _ γ))
    have e := hTm.glue_amalg p.down (Cover.down C) _ hc q.down h
      ⟨Wit.down m.1, by show C.W q h (Wit.lift (Wit.down m.1)); rw [Wit.lift_down]; exact m.2⟩
    exact Tm₀.R_trans e (hx q q h ((BasePreorder.lift K).refl q) _ m _ γ' ((ctxTy₀ Ty₀).res_R h γ)
      ((ctxTy₀ Ty₀).R_func ((ctxTy₀ Ty₀).res_R h γ) r))

/-- **The fibre codes with their descent data**: a term of the universe of sheaves over the
context of a type. -/
noncomputable def liftDescentCode (hTm : Tm₀.IsSheaf) (hTy : Ty₀.IsSheaf) :
    Tm (ctxTy₀ Ty₀) (Ty.descentUniverse (ctxTy₀ Ty₀)) :=
  Tm.toDescentUniverse (liftCodeTm tp₀) (Ty.IsSheaf.ofIso (fiberIso tp₀) (fiberTy_sheaf tp₀ hTm hTy))

end Sheaf

end SheafModel
