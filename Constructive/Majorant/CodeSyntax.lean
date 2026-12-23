/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.Skeleton

/-!
# The bound of a set by a code reads the code through its syntax only

`Bd r n x` (`Constructive.Majorant.Bounds`) is defined on the internal majorant `n`: a class, a function or a
pair. At an arrow it quantifies over the majorants in `G`, which are the denotations of closed codes. So for `n`
the denotation of a closed code `c` the relation is a statement about codes:

* `Ev c x`: the set `x` is a member of the class that the closed code `c` of the shape `ty` denotes;
* `BdC r c x`: by recursion on the refined shape `r`, with `Ev` at the shape `ty`, a quantifier over closed codes
  and the code `app c c'` at an arrow, and the codes `fst c`, `snd c` at a product and a sum;
* `Bd_den`: `Bd r (den c) x ↔ BdC r c x`, **for every shape**;
* `P_iff_code`: `P r x ↔ J (∃ c, BdC r c x)`.

So the only semantic relation that `L` has to define is `Ev`, the evaluation of the
closed codes of the shape `ty`. No graph of the evaluation at a higher shape and no internal function space
enter the cut.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe v u

variable [Truth] {S : Type v} {B : Type u} (M : Base S B)

/-- **The evaluation at the shape `ty`**: `x` is a member of the class that the closed code `c` denotes. -/
def Ev (c : Sk B [] .ty) (x : S) : Prop := (c.den M DEnv.nil).P x

instance (c : Sk B [] .ty) (x : S) : Closed (Ev M c x) := (c.den M DEnv.nil).cl x

/-- **The closed code `c` bounds the set `x`**, by recursion on the refined shape. -/
def BdC : (r : RSh) → Sk B [] r.m → S → Prop
  | .small, _, _ => True
  | .ty, c, x => Ev M c x
  | .arr a b, c, f => ∀ c' : Sk B [] a.m, ∀ y, Dom M f y → BdC a c' y → BdC b (.app c c') (M.app f y)
  | .prod a b, c, x => BdC a (.fst c) (M.fst x) ∧ BdC b (.snd c) (M.snd x)
  | .sum a b, c, x => (∀ y, x = M.pr M.emp y → BdC a (.fst c) y) ∧ (∀ y, x = M.pr M.one y → BdC b (.snd c) y)
  | .quot a, c, x => J (∃ y, M.mem y x ∧ BdC a c y)

/-- **`Bd` at the denotation of a closed code is `BdC` at the code**, for every shape. -/
theorem Bd_den : ∀ (r : RSh) (c : Sk B [] r.m) (x : S), Bd M r (c.den M DEnv.nil) x ↔ BdC M r c x
  | .small, _, _ => Iff.rfl
  | .ty, _, _ => Iff.rfl
  | .arr a b, c, f => by
    constructor
    · intro h c' y hy hb
      exact (Bd_den b (.app c c') _).1 (h _ (G.closed M c') y hy ((Bd_den a c' y).2 hb))
    · intro h n hn y hy hb
      have hn : J (∃ s : Sk B [] a.m, n = s.den M DEnv.nil) := hn
      jobtain ⟨s, rfl⟩ := hn
      exact (Bd_den b (.app c s) _).2 (h s y hy ((Bd_den a s y).1 hb))
  | .prod a b, c, x => and_congr (Bd_den a (.fst c) _) (Bd_den b (.snd c) _)
  | .sum a b, c, x =>
    and_congr (forall_congr' fun y => imp_congr Iff.rfl (Bd_den a (.fst c) y))
      (forall_congr' fun y => imp_congr Iff.rfl (Bd_den b (.snd c) y))
  | .quot a, c, x => J_congr (exists_congr fun y => and_congr Iff.rfl (Bd_den a c y))

instance (r : RSh) (c : Sk B [] r.m) (x : S) : Closed (BdC M r c x) := Closed.of_iff (Bd_den M r c x).symm

/-- **The code form of `P`**: a set is a member at the shape `r` iff a closed code bounds it. -/
theorem P_iff_code (r : RSh) (x : S) : P M r x ↔ J (∃ c : Sk B [] r.m, BdC M r c x) := by
  constructor
  · intro h
    have h : J (∃ n, G M r.m n ∧ Bd M r n x) := h
    jobtain ⟨n, hn, hb⟩ := h
    have hn : J (∃ s : Sk B [] r.m, n = s.den M DEnv.nil) := hn
    jobtain ⟨s, rfl⟩ := hn
    exact ret ⟨s, (Bd_den M r s x).1 hb⟩
  · intro h
    show J (∃ n, G M r.m n ∧ Bd M r n x)
    jobtain ⟨c, hc⟩ := h
    exact ret ⟨_, G.closed M c, (Bd_den M r c x).2 hc⟩

/-- `P` at the shapes `ty`, `ty → ty` and `(ty → ty) → ty`, written out. -/
theorem P_ty_code (x : S) : P M .ty x ↔ J (∃ c : Sk B [] .ty, Ev M c x) := P_iff_code M .ty x

theorem P_arr_code (f : S) : P M (.arr .ty .ty) f ↔
    J (∃ c : Sk B [] (.arr .ty .ty), ∀ c' : Sk B [] .ty, ∀ y, Dom M f y → Ev M c' y →
      Ev M (.app c c') (M.app f y)) := P_iff_code M (.arr .ty .ty) f

theorem P_arr2_code (F : S) : P M (.arr (.arr .ty .ty) .ty) F ↔
    J (∃ c : Sk B [] (.arr (.arr .ty .ty) .ty), ∀ c' : Sk B [] (.arr .ty .ty), ∀ g, Dom M F g →
      (∀ e : Sk B [] .ty, ∀ y, Dom M g y → Ev M e y → Ev M (.app c' e) (M.app g y)) →
      Ev M (.app c c') (M.app F g)) := P_iff_code M (.arr (.arr .ty .ty) .ty) F

end Constructive
