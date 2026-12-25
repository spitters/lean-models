/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerConv

/-!
# The natural numbers of the step from `n` universes to `n + 1`

The code of the natural numbers has level `1`. For `1 ≤ n` it is a level of the model below, so the natural numbers
of the step are those of the model below `T`, through `ofCodeT`, `ofElT` and `toElT`:

* `NatStep.constFunC`: the function of the step into a constant family of a function of `T` into a constant family,
  for a domain whose code of `T` is equal to the domain of the function of `T`; `NatStep.elT_constFunC`: its value;
  `NatStep.constFunC_along`: functions that restrict to each other give functions that restrict to each other;
* `towerNat T P hn : NatFormer False (Tower.core T.C n)`;
* `towerNatInv T P hn I : NatInv (Tower.core T.C n) (towerNat T P hn)`, from an inversion `I` of the natural numbers
  of `T`.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf

namespace Tower

variable {K₁ : BasePreorder.{u + 1}} {n : Nat}

namespace NatStep

variable {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)

/-! ## Functions into a constant family -/

/-- The element of the restriction of a code `X` of `T` of an element of the restriction of a code of the step whose
code of `T` is equal to `X`. -/
noncomputable def argT {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    {X : (T.C.S p.down).U ℓ} (c : (T.C.S p.down).CodeEq (codeT P A hA) X) {q : (BasePreorder.lift K₁).P}
    (h : (BasePreorder.lift K₁).le q p) (x : ((core T.C n).S q).El ((core T.C n).resU h A)) :
    (T.C.S q.down).El (T.C.resU h X) :=
  (T.C.S q.down).cast (T.C.resU_congr h c) (elRes P A hA h x)

theorem argT_related {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    {X : (T.C.S p.down).U ℓ} (c : (T.C.S p.down).CodeEq (codeT P A hA) X) {q : (BasePreorder.lift K₁).P}
    (h : (BasePreorder.lift K₁).le q p) (x : ((core T.C n).S q).El ((core T.C n).resU h A)) :
    Related (T.C.S q.down) (argT P hA c h x) (elT P ((core T.C n).resU h A) hA x) :=
  Related.trans (Related.symm (Related.cast _ _)) (elRes_related P A hA h x)

/-- The value of the function of the step of a function of `T` into a constant family. -/
noncomputable def constF {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hY : ℓ' ≤ n) {X : (T.C.S p.down).U ℓ} {Y : (T.C.S p.down).U ℓ'}
    (c : (T.C.S p.down).CodeEq (codeT P A hA) X) (g : KripkeFunction T.C X (constFamily T.C X Y))
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (x : ((core T.C n).S q).El ((core T.C n).resU h A)) :
    ((core T.C n).S q).El ((core T.C n).resU h (ofCodeT Y hY)) :=
  ((core T.C n).S q).cast ((((core T.C n).S q).codeEq_equiv ℓ').symm (ofCodeT_res P h Y hY))
    (ofElT P hY (g.f h (argT P hA c h x)))

/-- The element of `T` of the value is the value of the function of `T` at every element related to the element of
`T` of the argument. -/
theorem elT_constF {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hY : ℓ' ≤ n) {X : (T.C.S p.down).U ℓ} {Y : (T.C.S p.down).U ℓ'}
    (c : (T.C.S p.down).CodeEq (codeT P A hA) X) (g : KripkeFunction T.C X (constFamily T.C X Y))
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (x : ((core T.C n).S q).El ((core T.C n).resU h A)) (y : (T.C.S q.down).El (T.C.resU h X))
    (r : Related (T.C.S q.down) (elT P ((core T.C n).resU h A) hA x) y) :
    Related (T.C.S q.down) (elT P ((core T.C n).resU h (ofCodeT Y hY)) hY (constF P hA hY c g h x)) (g.f h y) :=
  Related.trans
    ((elT_related_iff P hY _ _).mp (Related.symm (Related.cast (S := (core T.C n).S q)
      ((((core T.C n).S q).codeEq_equiv ℓ').symm (ofCodeT_res P h Y hY)) (ofElT P hY (g.f h (argT P hA c h x))))))
    (Related.trans (elT_ofElT P hY (g.f h (argT P hA c h x)))
      (fun_related g h (Related.trans (argT_related P hA c h x) r)))

/-- **The function of the step into a constant family of a function of `T` into a constant family.** -/
noncomputable def constFunC {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hY : ℓ' ≤ n) {X : (T.C.S p.down).U ℓ} {Y : (T.C.S p.down).U ℓ'}
    (c : (T.C.S p.down).CodeEq (codeT P A hA) X) (g : KripkeFunction T.C X (constFamily T.C X Y)) :
    KripkeFunction (core T.C n) A (constFamily (core T.C n) A (ofCodeT Y hY)) where
  f := fun {_} h x => constF P hA hY c g h x
  resp := fun {q} h {y y'} r => Related.hEqv ((elT_related_iff P hY _ _).mpr
    (Related.trans
      (elT_constF P hA hY c g h y (argT P hA c h y')
        (Related.trans ((elT_related_iff P hA y y').mp (Related.of_eqv (S := (core T.C n).S q) r))
          (Related.symm (argT_related P hA c h y'))))
      (Related.symm (elT_constF P hA hY c g h y' (argT P hA c h y') (Related.symm (argT_related P hA c h y')))))) _
  nat := fun {_ s} h h' y => Related.hEqv ((elT_related_iff P hY _ _).mpr
    (Related.trans (elT_res P h' hY (constF P hA hY c g h y))
      (Related.trans
        (T.C.resEl_related h' (elT_constF P hA hY c g h y (argT P hA c h y)
          (Related.symm (argT_related P hA c h y))))
        (Related.trans
          (fun_res_related g h h' (argT P hA c h y)
            (argT P hA c ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' y))
            (Related.trans (T.C.resEl_related h' (argT_related P hA c h y))
              (Related.trans (Related.symm (elT_res P h' hA y))
                (Related.trans
                  ((elT_related_iff P hA _ _).mp (Related.cast (S := (core T.C n).S s)
                    ((core T.C n).resU_trans h h' A) ((core T.C n).resEl h' y)))
                  (Related.symm (argT_related P hA c ((BasePreorder.lift K₁).trans h' h)
                    (resR (core T.C n) h h' y)))))))
          (Related.symm (elT_constF P hA hY c g ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' y)
            (argT P hA c ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' y))
            (Related.symm (argT_related P hA c ((BasePreorder.lift K₁).trans h' h)
              (resR (core T.C n) h h' y))))))))) _

/-- The element of `T` of the value of the function of the step. -/
theorem elT_constFunC {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hY : ℓ' ≤ n) {X : (T.C.S p.down).U ℓ} {Y : (T.C.S p.down).U ℓ'}
    (c : (T.C.S p.down).CodeEq (codeT P A hA) X) (g : KripkeFunction T.C X (constFamily T.C X Y))
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (x : ((core T.C n).S q).El ((core T.C n).resU h A)) (y : (T.C.S q.down).El (T.C.resU h X))
    (r : Related (T.C.S q.down) (elT P ((core T.C n).resU h A) hA x) y) :
    Related (T.C.S q.down)
      (elT P ((core T.C n).resU h (ofCodeT Y hY)) hY ((constFunC P hA hY c g).f h x)) (g.f h y) :=
  elT_constF P hA hY c g h x y r

/-- Functions of `T` that restrict to each other have functions of the step that restrict to each other. -/
theorem constFunC_along {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ ℓ' : Nat}
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ} (hA : ℓ ≤ n) (hY : ℓ' ≤ n)
    {X : (T.C.S p.down).U ℓ} {X₁ : (T.C.S q.down).U ℓ} {Y : (T.C.S p.down).U ℓ'} {Y₁ : (T.C.S q.down).U ℓ'}
    (c : (T.C.S p.down).CodeEq (codeT P A hA) X) (c₁ : (T.C.S q.down).CodeEq (codeT P A₁ hA) X₁)
    {g : KripkeFunction T.C X (constFamily T.C X Y)} {g₁ : KripkeFunction T.C X₁ (constFamily T.C X₁ Y₁)}
    (cg : FunctionAlong T.C hq g g₁) :
    FunctionAlong (core T.C n) hq (constFunC P hA hY c g) (constFunC P hA hY c₁ g₁) :=
  fun {_} h' y y₁ r => (elT_related_iff P hY _ _).mpr
    (Related.trans
      (elT_constF P hA hY c g ((BasePreorder.lift K₁).trans h' hq) y
        (argT P hA c ((BasePreorder.lift K₁).trans h' hq) y)
        (Related.symm (argT_related P hA c ((BasePreorder.lift K₁).trans h' hq) y)))
      (Related.trans
        (cg h' (argT P hA c ((BasePreorder.lift K₁).trans h' hq) y) (argT P hA c₁ h' y₁)
          (Related.trans (argT_related P hA c ((BasePreorder.lift K₁).trans h' hq) y)
            (Related.trans ((elT_related_iff P hA y y₁).mp r) (Related.symm (argT_related P hA c₁ h' y₁)))))
        (Related.symm (elT_constF P hA hY c₁ g₁ h' y₁ (argT P hA c₁ h' y₁)
          (Related.symm (argT_related P hA c₁ h' y₁))))))

/-- The element of `T` of an element of the step seen as an element of the restriction along the identity. -/
theorem elT_atR {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (x : ((core T.C n).S p).El A) {X : (T.C.S p.down).U ℓ} (y : (T.C.S p.down).El X)
    (r : Related (T.C.S p.down) (elT P A hA x) y) :
    Related (T.C.S p.down)
      (elT P ((core T.C n).resU ((BasePreorder.lift K₁).refl p) A) hA (atR (core T.C n) x)) (atR T.C y) :=
  Related.trans
    ((elT_related_iff P hA _ _).mp (Related.symm (Related.cast (S := (core T.C n).S p)
      ((((core T.C n).S p).codeEq_equiv ℓ).symm ((core T.C n).resU_refl A)) x)))
    (Related.trans r (Related.cast _ y))

/-- The elements of `T` of elements that restrict to each other restrict to each other. -/
theorem toElT_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    {X : (T.C.S p.down).U ℓ} {X₁ : (T.C.S q.down).U ℓ} (h₂ : ℓ ≤ n) (x : ((core T.C n).S p).El (ofCodeT X h₂))
    (x₁ : ((core T.C n).S q).El (ofCodeT X₁ h₂)) (r : ElAlong (core T.C n) h x x₁) :
    ElAlong T.C h (toElT P h₂ x) (toElT P h₂ x₁) :=
  Related.trans (T.C.resEl_related h (toElT_related P h₂ x))
    (Related.trans ((elAlong_iff P h h₂ x x₁).mp r) (Related.symm (toElT_related P h₂ x₁)))

end NatStep

/-! ## The natural numbers -/

/-- **The natural numbers of the step**, for `1 ≤ n`: those of the model below. -/
noncomputable def towerNat (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C) (hn : 1 ≤ n) :
    NatFormer False (Tower.core T.C n) where
  natC := fun p => ofCodeT (T.nat.natC p.down) hn
  zero := fun p => ofElT P hn (T.nat.zero p.down)
  succ := fun p => NatStep.constFunC P hn hn (codeT_ofCodeT P (T.nat.natC p.down) hn) (T.nat.succ p.down)
  nat_along := fun {p q} h => (((core T.C n).S q).codeEq_equiv 1).trans (ofCodeT_res P h (T.nat.natC p.down) hn)
    (ofCodeT_congr P hn (T.nat.nat_along h))
  zero_along := fun {p q} h => (elAlong_iff P h hn _ _).mpr
    (Related.trans (T.C.resEl_related h (elT_ofElT P hn (T.nat.zero p.down)))
      (Related.trans (T.nat.zero_along h) (Related.symm (elT_ofElT P hn (T.nat.zero q.down)))))
  succ_along := fun {p q} h => NatStep.constFunC_along P h hn hn (codeT_ofCodeT P (T.nat.natC p.down) hn)
    (codeT_ofCodeT P (T.nat.natC q.down) hn) (T.nat.succ_along h)
  num := fun p k => ofElT P hn (T.nat.num p.down k)
  num_zero := fun p => Related.eqv ((elT_related_iff P hn _ _).mpr
    (Related.trans (elT_ofElT P hn (T.nat.num p.down 0))
      (Related.trans (Related.of_eqv (T.nat.num_zero p.down))
        (Related.symm (elT_ofElT P hn (T.nat.zero p.down))))))
  num_succ := fun p k => (elT_related_iff P hn _ _).mpr
    (Related.trans (elT_ofElT P hn (T.nat.num p.down (k + 1)))
      (Related.trans (T.nat.num_succ p.down k)
        (Related.symm (NatStep.elT_constF P hn hn (codeT_ofCodeT P (T.nat.natC p.down) hn) (T.nat.succ p.down)
          ((BasePreorder.lift K₁).refl p) (atR (core T.C n) (ofElT P hn (T.nat.num p.down k)))
          (atR T.C (T.nat.num p.down k))
          (NatStep.elT_atR P hn (ofElT P hn (T.nat.num p.down k)) (T.nat.num p.down k)
            (elT_ofElT P hn (T.nat.num p.down k)))))))
  num_inj := fun p k k' e hg => T.nat.num_inj p.down k k'
    (Related.eqv (Related.trans (Related.symm (elT_ofElT P hn (T.nat.num p.down k)))
      (Related.trans ((elT_related_iff P hn _ _).mp (Related.of_eqv (S := (core T.C n).S p) e))
        (elT_ofElT P hn (T.nat.num p.down k'))))) hg

/-- **The number of an element of the natural numbers of the step**: that of its element of the model below. -/
noncomputable def towerNatInv (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C) (hn : 1 ≤ n)
    (I : NatInv T.C T.nat) : NatInv (Tower.core T.C n) (towerNat T P hn) where
  toNat := fun {p} x => I.toNat (toElT P hn (X := T.nat.natC p.down) x)
  spec := fun {p} x => Related.eqv ((elT_related_iff P hn _ _).mpr
    (Related.trans (Related.symm (toElT_related P hn (X := T.nat.natC p.down) x))
      (Related.trans (Related.of_eqv (I.spec (toElT P hn (X := T.nat.natC p.down) x)))
        (Related.symm (elT_ofElT P hn (T.nat.num p.down (I.toNat (toElT P hn (X := T.nat.natC p.down) x))))))))
  along := fun {p q} h x x₁ r => I.along h (toElT P hn (X := T.nat.natC p.down) x)
    (toElT P hn (X := T.nat.natC q.down) x₁)
    (NatStep.toElT_along P h hn (X := T.nat.natC p.down) (X₁ := T.nat.natC q.down) x x₁ r)

end Tower

end SheafModel
