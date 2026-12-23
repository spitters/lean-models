# Sheaves of setoids, and a sheaf model of type theory

Let `K` be a preorder. A type is a setoid at every element of `K` (a *stage*), with a restriction relation between the setoids
of two stages. No theorem on this page uses an axiom: neither `propext`, nor `Quot.sound`, nor `Classical.choice`.

## Sheaves (`Sheaf`)

The presheaves of setoids on `K` form a [category with families](Presheaf.lean) in which the laws of substitution hold by
`rfl`; restriction is a relation, as in the work of [Pédrot][pedrot]. Let `j` be a [Lawvere–Tierney topology](Topology.lean)
([Mac Lane and Moerdijk][maclane]).

* Sheaves are closed under `Π`, `Σ` and identity types: [`IsSheaf.pi`, `IsSheaf.sigma`, `IsSheaf.id`](Basic.lean).
* Every type has a sheafification, [`IsSheaf.sheafify`](Sheafification.lean), with a dependent eliminator into sheaves:
  [`sheafInd`, `sheafInd_eta`, `sheafInd_unique`](Sheafification.lean). It is a modality in the sense of
  [Rijke, Shulman and Spitters][modalities].
* The closed sieves are a sheaf and classify the closed predicates:
  [`ClosedPred.ofChar_char`, `ClosedPred.char_ofChar`](Classifier.lean).
* There is a universe of sheaves that is itself a sheaf, [`IsSheaf.sheafUniverse`](Universe.lean): a compatible family
  of codes has an amalgamation, unique up to the equality of the universe ([`glueCode_amalg`, `glueCode_unique`](Universe.lean)).
  It has codes for `Σ`, for identity types and, over a small preorder, for `Π`, of codes that carry their sheaf structure:
  [`ElSheaf.sigmaIso`, `ElSheaf.idIso`, `ElSheaf.piIso`](Universe.lean). Such codes are used by
  [Coquand, Ruch and Sattler][sheafmodels]; the equality of codes is that of [observational type theory][ott].
* The sieves that are stable under double negation form a sheaf with classical logic:
  [`IsSheaf.omegaStable`, `stable_dne`, `stable_em`](Classical.lean). That *all* propositions of the sheaves for the dense
  topology have this property follows from excluded middle in Lean, [`doubleNegElim_of_em`](Classical.lean), and implies it,
  [`dne_of_doubleNegElim`](Classical.lean).

## A model with `propext` and double-negation elimination (`SheafModel`)

Let `F` be the following fragment of the type theory [`TypeTheory.Der`](../Constructive/TypeTheory/Syntax.lean),
[`Der.InFragment 5`](../SheafModel/Fragment.lean): sorts, `Π`-types into `Prop` with `β` and `η`, definitional proof irrelevance,
equality with its recursor, the natural numbers with their recursor, and binary sums and the unit type in `Type`. Let `A` be a
proposition of Lean. The topology [`Topology.friedman A`](../SheafModel/FriedmanTopology.lean) is `j_A(S) = (S ⇒ A) ⇒ A`; for
`A = False` it is double negation.

* The sheaves for `Topology.friedman A` form a model of `F`:
  [`friedmanFragmentModel`](../SheafModel/Transfer.lean). `Prop` is interpreted by the closed sieves, and the five levels above
  it by the small sheaves in five universes of Lean. Every level is an element of the next one, and every type of a level is a
  type of the next one: [`sheafTowerUniv`](../SheafModel/UniverseCode.lean), [`sheafTowerLift`](../SheafModel/Cumulativity.lean).
* A natural number of the model is locally a numeral, and an element of a sum is locally an injection. The recursors are
  defined on a cover and glued: [`localNatRec`, `localSumRec`](../SheafModel/Recursor.lean).
* The two sides of an equation derivable in `F` have equal values: [`soundness`](../SheafModel/Soundness.lean).
* The propositions of the model satisfy `((P → A) → A) → P`: [`friedmanFragmentModel_boolean`](../SheafModel/Transfer.lean).
  So `propext` and double-negation elimination have proofs in it: [`valid_propext_dne`](../SheafModel/ClassicalAxioms.lean).

Take for `A` the statement `∃ j, f k j = g k j`. An element of the interpretation of falsity is then a proof of this statement.
This gives a form of [Friedman's theorem][friedman] for `F`.

* If `F` derives `∀ x : ℕ, ∃ y : ℕ, a x y = b x y` from `propext` and double-negation elimination, and `a` and `b` compute `f`
  and `g` at all numerals in `F`, then for every `k` there is a `j` with `f k j = g k j`:
  [`pi02_of_propext_dne`](../SheafModel/ClassicalTransfer.lean). For one existential statement this is
  [`sigma01_of_propext_dne`](../SheafModel/ClassicalTransfer.lean).
* `F` does not derive `∀ P : Prop, P` from these axioms: [`consistent_propext_dne`](../SheafModel/ClassicalTransfer.lean).

[pedrot]: https://doi.org/10.1145/3373718.3394740
[maclane]: https://doi.org/10.1007/978-1-4612-0927-0
[modalities]: https://doi.org/10.23638/LMCS-16(1:2)2020
[sheafmodels]: https://doi.org/10.1017/S0960129521000359
[ott]: https://doi.org/10.1145/1292597.1292608
[friedman]: https://doi.org/10.1007/BFb0103100
