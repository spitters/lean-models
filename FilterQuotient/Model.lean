/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.Universe
import FilterQuotient.Pi
import FilterQuotient.Sigma
import FilterQuotient.Omega
import FilterQuotient.Quotient
import FilterQuotient.Bool

/-!
# The filter quotient of a family of models

`filterModel M F : Model (filterCat C F)`, for a family of models `M i : Model (C i)` and a filter
`F` on the index type: the natural model `filterCwF` with every former of `Model`. The construction is
the filter quotient of Johnstone, *Sketches of an Elephant*, for natural models in the sense of Awodey
(MSCS 2018). It uses `propext` and `Quot.sound`, and not `Classical.choice`.
-/

namespace Cwf

universe uI u v w

namespace Model

open CwF

variable {I : Type uI} {C : I → Cat.{u, v}}

/-- **The filter quotient of a family of `Model`s.** -/
def filterModel (M : ∀ i, Model.{u, v, w} (C i)) (F : SetFilter I) :
    Model.{max uI u, max uI u v, max uI u w} (Cat.filterCat C F) where
  toCwF := filterCwF (fun i => (M i).toCwF) F
  univ := filterUniv fun i => (M i).univ
  omega := filterOmega fun i => (M i).omega
  pi := filterPi fun i => (M i).pi
  sig := filterSig fun i => (M i).sig
  id := filterId fun i => (M i).id
  empty := filterEmpty fun i => (M i).empty
  quot := filterQuot fun i => (M i).quot
  boolF := filterBool fun i => (M i).boolF

end Model

end Cwf
