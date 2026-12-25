# Cost models and proof map

## Inputs and output

The ground coordinates and sample indices are numbered. A sample supplies m indexed n-bit membership masks and m exact labels. A mask or vector is a table with indexed entries. Each block keeps original row indices, even when rows are identical. A list node can hold a handle to a stored mask. Coordinate order is fixed by `List.finRange n` in the two main statements. Both learners receive this order and the sample alone. Neither learner makes a value query outside the sample.

The output is a list of at most m · callsMax(n,m) weighted masks. Repeated and zero-weight terms are permitted. The sparse evaluator adds the weights of the masks meeting the query. `Bounded.sample_fit` represents this sum by a single nonnegative coverage vector on the entire cube. Coefficients indexed by all subsets, residual functions of the unknown target, real feasibility witnesses and clock laws occur only in the correctness arguments. Evaluation needs one intersection scan and at most one addition per atom, then rescaling. See `Sparse.scan_cost`, `Bounded.sparse_eq` and `Rational.prefix_bits`.

## Unit-cost exact arithmetic

The numerical primitives are ordered field operations and comparisons on exact labels, constants and generated rationals. A zero denominator is handled by the totalized field convention. Branches can check for zero first. The real model gives no rounding, floor, logarithm, random access to digits of an arbitrary real, real-to-rational conversion or optimization primitive. The logarithms and real powers in the *sample guarantee* need not be evaluated in training. The input includes the realized sample, of whatever length m is provided.

The indexed schedules charge table scans, scalar operations, conditional tests, masks and output as specified in the Lean files. Loop iteration and address selection use ordinary index control. Tables are materialized once and shared. The mathematical functions describing the state at a given iteration can be evaluated successively. For example, `blockTime` adds the cost at each prefix of one run. It does not rerun all prefixes. A finite sum denotes a traversal of its indicated index type. The largest tables are explicit polynomial products of vertex, row and distinct-scale indices. The only order used on original real labels is ordinary exact comparison.

The real trainer `Bounded.sparse` uses Lean's real field and order as the interpretation of the arithmetic oracle. It is a mathematical program in this model. The front end admits an arithmetic implementation with no dependence on the size of an original label. `Round.all_rows` and `Round.ceiling_spec` handle the rounded integers. `Bounded.rootScan_spec` and `Learner.root_eq` compute k using integer cubes. `Bounded.prepared_row` implements the dyadic scale by a bounded doubling loop. The rational inner computation is finite field arithmetic and comparisons. `Bounded.exact_real_time` bounds the schedule by `timeMax n m` for every sample, even if its labels are inconsistent.

## Bit-cost arithmetic

`Bounded.Rational.train` and `Bounded.Rational.predict` work on rationals. For a reduced fraction a/d with positive d the input length convention is 3 + floor(log₂ |a|) + floor(log₂ d), using zero for the logarithm of zero. One sign bit and at least one bit for each magnitude are included. The total b = `sampleBits` adds mn mask bits. The statement uses n and b and does not require a separate bound on the largest label or the smallest nonzero label.

`Coin.Small w x` bounds the numerator magnitude and positive denominator by 2ʷ. `Rational.registerWidth` reserves the initial lengths, counters, the bounds below and space for the control indices. Arithmetic and comparison use padded binary integer words, with two operand widths reserved for cross products. `Coin.tariff W = 64(W+2)³` is the bit charge per padded rational-register instruction. It applies also as a conservative charge for table and Boolean instructions. Numerator and denominator reduction is covered separately below.

The charge `Rational.bitWork` uses the real embedding of the input to describe the shared schedule. The rational execution has the same keys, group masks, rounded data, block calls and ordered outputs, by the cast lemmas in RationalTrain and `Rational.train_eq`. The embedding is used for accounting and comparison of answers. It is absent from the rational trainer. `Rational.predict_eq` proves agreement on every set. `Rational.sample_fit` even permits a real target that takes rational values only at the observed rows.

## Composition

| Phase | Checked facts |
| --- | --- |
| Grouping and scaling | `Round.process_width`, `Round.all_rows`, `Bounded.prep_le` |
| Normalized LP | `Norm.facets_iff`, `Norm.matrix_le`, `Norm.facets_bits`, `Norm.matrix_budget_prefix`, `Norm.matrix_row_prefix` |
| Inner projection and repair | `Descent.find_point`, `Descent.Bits.bit_bound`, `Norm.solver_cost`, `Norm.solver_outputs`, `Norm.compute_lp` |
| Finding a violating mask | `Norm.oracle_spec`, `OracleBits.oracle_widths`, `Coin.round_cost`, `OracleCost.separate_cost` |
| Outer projected deficits | `Project.round_charge`, `Bounded.block_query_bounds`, `Project.recover`, `Bounded.block_spec` |
| Entire actual sequence | `Bounded.stage_spec`, `Bounded.block_ok`, `Bounded.all_blocks`, `Bounded.work_le` |
| Extraction and evaluation | `Bounded.sparse_length`, `Rational.output_bits`, `Rational.prefix_bits`, `Rational.prediction_bits` |
| Total bounds | `Bounded.exact_real_time`, `Rational.encoded_time`, `Bounded.bit_time_length` |

The nested loops are bounded even on malformed numerical data. Correctness of their answer uses the consistency promise. Each round is charged for one possible separation, including the case of a skipped request. The bounds charge full dense scans where appropriate. In `Solution/Polynomial.lean`, `Poly3` is the inductive closure of constants and the three input projections under addition, multiplication and fixed natural powers. The certificates `polyCalls`, `polyTime` and `polyBit` typecheck against the actual budget expressions by definitional equality. Monotonicity and m ≤ b allow replacing m by b in the rational bound. These polynomials are very large.

The operational claims concern the stated indexed schedules and primitive prices. The project has no formal compiler from Lean into a Turing machine, no circuit-level verification of integer hardware and no performance guarantee for a direct run of Lean's general-purpose list or function representations. Loop fusion, materialized tables, sharing and indexed access are part of the cost conventions. The closed functions and the charged schedules are given separately, with correspondence and register bounds at the indicated stages.

## Binary integer refinement and query cost

The word model uses signed arithmetic, comparison and integer quotient with remainder. With operands of rational magnitude width b the integer work area allows W+2 magnitude bits with W = 2b, and a sign. A padded integer instruction costs (W+2)² bit units. This is the primitive price in this model. In particular the model does not give a unit-cost gcd instruction.

`Words.raw` forms cross products for addition and subtraction and the direct products for multiplication and division. `Words.raw_width` bounds their magnitudes. The pair for gcd is the absolute denominator and numerator. A Euclidean step replaces (a,b) by (b mod a,a) unless a is zero. `Words.half` proves the first coordinate at least halves after two steps. `Words.loop_eq` and `Words.loop_safe` give the gcd and every intermediate width after W+2 double steps. `Words.reduce_eq` proves the returned signed pair is the canonical rational code. Zero divisors return the totalized value zero. `Words.compare` checks both order relations by cross multiplication.

The schedule reserves 24 instructions for forming and finishing each fraction and 8 per double step. Its cost (24+8(W+2))(W+2)² is at most 64(W+2)³. `Rational.train_words` bounds the training schedule under this refinement. `Bounded.query_real` and `Rational.query_rat` verify the charged evaluation pass against the exact output functions. Including the final read and division, at most 3 + m · callsMax(n,m) · (5+4n) scalar operations are charged. `polyQuery` and `polyQueryBits` verify polynomial bounds, with the same register tariff on rational queries. The scale divisor is stored with the fit.
