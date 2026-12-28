# §10.7.7 — protected forcing and an infinite simple periodic Kazhdan quotient

The main unconditional result is IU1077.Cap.Filling.simple_periodic in IU1077SimplePeriod.lean. Starting at any Reached stage and any finite set of seed words, it constructs a quotient preserving that set on which the images form an infinite simple ICC Kazhdan group. Every element has finite order. Every nonidentity element has odd prime order and its cyclic subgroup is self-normalizing. Each nontrivial finite subgroup has prime cardinality. The simple_seed specialization starts at the original Caprace seed, preserving any prescribed finite ball.

## Proof

A torsion element folds its double step. Four-point control in a common corridor bounds simultaneous displacement of torsion elements that take one distant torsion element to torsion. Conjugating into a fixed finite ball rules out infinite torsion subgroups at any Eligible stage. An infinite noncyclic subgroup therefore contains an infinite-order element and an element moving its axis.

The transverse words with one large projection have no proper root. Markers on powers of such a word have distinct axes. A commuting element preserves their set because only finitely many projections of a fixed segment are large, and a projection off those marks stays small. A stabilizer of the first mark that commutes with the word must be trivial. This proves primitive_coset for each coset of each infinite noncyclic subgroup at an Eligible stage.

For the original forcing equations, solve_normalized produces an actual protected one-letter quotient when a positive power of the letter belongs to the target and the letter normalizes an infinite noncyclic subgroup inside it. One primitive word per residue class is fixed before choosing the prime. This handles all finite-index cases. In the normal generation schedule every letter is first made periodic using the protected power stages. The kernel of the simple limit is constructed by assigning each surviving word a stage where its normal closure contains every letter. The fixed finite alphabet ensures the relations at such a stage can be witnessed in a finitely generated subgroup. The unchanged Reached relation and original seed tower predicates are used throughout.

## Scope

Normal generation alone does not give generation by every noncyclic subgroup. IU1077.ridge_alternative combines the results with the unchanged Thomas consumer. In the Kazhdan obstruction branch there is an explicit infinite-index two-generator one-letter obstruction at a listed eligible stage, and the simple limits would have proper infinite-index two-generator subgroups. The monster branch retains the mixed or higher spherical and disk obstructions and the long independent pair. The printed theorem and the two existence assertions remain open in this block.

The 28 new mathematical modules and one audit use the same pins as the parent, tower, and graded directories. The records cover 29 trust-zero compilations, 29 independent named kernel replays, 60 named theorem type and axiom reports and 140 expanded declaration checks. Run python3 verify-receipts.py here to validate the original records without Lean.
