# The constructible hierarchy

Let `o` be a well-order on a type `W`, whose elements are called stages. [`L o`](Names.lean) is the type
of constructible sets over these stages: names, that is a stage, a formula and a list of parameters of earlier stages,
modulo extensional equality. `L_w` is the set of the elements with a name of a stage below `w`.

* If `w'` is the successor of `w`, then `L_{w'}` is the definable power set of `L_w`:
  [`L.succEquivDef`](Definable.lean). If `w` is a limit, `L_w` is the union of the earlier stages:
  [`L.limit_eq_union`](Definable.lean).

Excluded middle (`em`) and unique choice (`uc`: a type with exactly one element has a given element) are hypotheses of the
theorems that need them. Condensation and the theorem on the order of a stage are also proved relative to a modality `J` on
propositions with excluded middle, [`Truth`](Modal/Truth.lean), for a universe with unique choice,
[`UnivC`](Universe.lean). Examples are `J P := P` and `J P := (P → A) → A`
([`Truth.classical`, `Truth.friedman`](Modal/Instances.lean)); the second needs no hypothesis.

* **Condensation.** If the stages are unbounded, every elementary substructure of a limit stage is isomorphic to a
  stage: [`L.condensation`](Condensation/Main.lean), from `em` and `uc`, and
  [`UnivC.condensation`](Condensation/Main.lean), relative to a modality. The lemma is
  [Gödel's][goedel]; see [Devlin][devlin], II.5, and [Jech][jech], Chapter 13.
* **The definable well-order.** The sets are ordered by their least names. If the stages are unbounded and `δ` is a nonzero
  limit of limit stages, the order of `L_δ`, as a set of pairs, is itself a constructible set:
  [`UnivC.exists_orderSet`](WellOrder/Universe/OverStage.lean). If the limit stages are unbounded, the
  order restricted to any set `x` is a constructible set: [`L.exists_wellOrder`](WellOrder/Canonical.lean),
  from `em` and `uc`; it is a well-order of `x`: [`L.isWellOrder_ltSetOn`](WellOrder/OfSet.lean).
  See [Devlin][devlin], II.3.
* **Reflection.** Suppose that the stages are unbounded, that every sequence of stages is bounded, and that collection holds
  for the lists of elements of a stage ([`L.Collects`](Reflection.lean)). Then every formula reflects to
  arbitrarily high stages, and separation and replacement hold in `L o` for every formula, from `em` and `uc`:
  [`L.reflection`, `L.separation`, `L.replacement`](Reflection.lean). This is the principle of
  [Lévy][levy] and Montague.
* **Power set and cardinals.** If the stages are unbounded and collection holds for the subclasses of a stage
  ([`L.CollectsPow`](Reflection.lean)), every set has a power set in `L o`:
  [`L.powerSet`](Reflection.lean), from `em`. If moreover `L.Collects` holds and the limit stages are
  unbounded, then `κ⁺ ≤ 2^κ`, by an injection in `L o`: [`L.cardSucc_le_power`](WellOrder/Canonical.lean),
  from `em` and `uc`.
* **Closed stages.** A stage `r` is closed ([`L.ClosedAt`](ClosedStage/Basic.lean)) if it is a nonzero limit of limits
  and collection and power sets for the sets below `r` stay below `r`. Suppose that the stages have no last element and
  that the order of the well-orders in `Type i` is embedded as an initial segment. Then there is a closed stage up to the end
  of the segment: [`L.stages_one`](ClosedStage/Chain.lean). Each further universe gives one more closed stage:
  [`L.stages_succ`](ClosedStage/Chain.lean). Both are from excluded middle and from unique choice in the universes
  concerned.
* **The order type of the well-orders.** Relative to a modality, no relation on a type in `Type i` is isomorphic to the
  order of the well-orders in `Type i`: [`burali_forti`](Modal/BuraliForti.lean).

All hypotheses on the stages hold for the ordinals of a universe, [`ordinalWO`](OrdinalStages.lean), whose
stages are small types. There the theorems hold without hypotheses, by the axiom of choice of Lean:
[`L.condensation_ordinal`, `L.reflection_ordinal`, `L.separation_ordinal`, `L.replacement_ordinal`,
`L.powerSet_ordinal`, `L.exists_wellOrder_ordinal`, `L.cardSucc_le_power_ordinal`](OrdinalStages.lean).

The constructible universe was formalized before by [Paulson][paulson] in Isabelle/ZF, inside set theory and with the
ordinals of ZF as stages.

[goedel]: https://doi.org/10.1515/9781400881635
[devlin]: https://doi.org/10.1017/9781316717219
[jech]: https://doi.org/10.1007/3-540-44761-X
[levy]: https://doi.org/10.2140/pjm.1960.10.223
[paulson]: https://doi.org/10.1112/S1461157000000449
