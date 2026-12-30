# §4.10.2 — finite intervals and coded observers

This is a partial proof. No unconditional theorem of type IU4102.statement
is claimed. The target is the theorem labelled tf:adconditional in
invariants-and-universality/Source/transfinite.tex, lines 2218–2257,
with anchored placement at 645–704 and interval degrees immediately after.
Manuscript revision 6fcbf322f7427c66d562949b1380a8b2cf5c36c9.
Git blob fc454b516fbc30a9249f198e884834b05e649cd6.
Public Lean revision 02a67ff22c30004e8a6838eb4cc64137c2cba7cb.

## What is proved

All new declarations are in IU4102.Native. Each theorem refers to the
original membership structure V. In particular w is its internal omega.
No transfer from an external universe of reals or of strategies occurs.

* fixedDiagramExists retains one ladder, original code tower, word bank,
  physical parent graph and all four banks A, G, K and M. Its evaluator is
  on the entire RawAddressData space. uniformPlacement uses the existing
  paired run projection on those banks for an internally indexed family.
* actualOccurrenceRun and occurrenceReadback supply an unfolded logical
  input and an actual physical run at every height. They read the exact
  base roster and the raw limit digits and retain the marked records.
  This does not identify the kernel of that full run with the top input.
  The logical marks and higher transformed predecessor rows still need a
  faithful physical encoding at infinite length.
* FixedBank.goodPoint gives distinct evaluated entries at every rank on a
  single raw point. FixedDiagram.firstFreePair handles both directions of
  inclusion at an arbitrary starting rank. First differences are encoded by
  literal reals, masks with parent fanout, or paths in the fixed tree.
* FixedDiagram.finiteDirected uses internal induction on the length. The
  successor step places the union of the input rosters, obtains the child
  rows from the original evaluator, and puts the masks under every parent.
  liveSuccessorHit and FixedDiagram.raiseTest check preservation including
  corresponding parents in different pasts, and reflection at the new rank.
* FixedDiagram.finiteCoding gives a graph on each entire prefix class.
  Repetitions are allowed. Initial probes refer to one representative's
  dictionaries. ClassSpan advances all earlier aligned slots and the
  prefix code together. The masks and the earlier parent slot are tagged
  separately. The graph compares the whole restricted equivalence.
* actualFiniteGeometry in IU4102FiniteGeometry.lean proves both sharp bounds
  for every positive length d in w starting at any cut below any supported
  countable height. At positive a in w it constructs a model bijection
  between the actual diagram quotient and row Q a, its Presentation,
  PrefixGeometry and Attained. This includes diagonal attainment.
  FixedDiagram.finitePresentation also exposes the injection from row Q a.
  For arbitrary positive prefix endpoints the full prefix upper injection
  is available via FixedDiagram.prefixBound, including d = v.
* FixedDiagram.codedObserverCuts handles every MapList and given coded
  self-reduction. It constructs the internal graph of the least sufficient
  cuts and proves exactness equivalent to two first-difference color tests.
  Physical triangles connect strict inclusion to incomparability. The
  common rich point yields monotonicity even on rows with repetitions.
  FixedDiagram.pairCriterion proves an equivalence with IU4101.Simultaneous.
  It does not assert the existence of a homogenizing recoding.
* FixedDiagram.transferFromInfinite is conditional. Its conclusion uses
  boundsOnAnyLadder for the original tower quantifiers and every ordinal
  index set, arbitrary constraint set and subfamily in IU4102.statement.
  It preserves the optimizing and universal clauses of IU4102.bounds.

## Hypotheses for the infinite-height interface

For one and the same FixedDiagram at arbitrary positive countable height,
the three additional inputs in FixedDiagram.transferFromInfinite are

1. InfiniteUpper w a X R C E. For u in v, v at most a, tail u v d with
   d outside w and distinct from v, construct a RelativeCoding graph on
   each entire raw u-class into row C d. Its kernel must be meet R v.
2. InfiniteLower w a X R C E. For u in v, v at most a and tail u v d
   with d outside w, place all row C d codes in a common u-class with
   equivalence at v exactly rel E d. The (0,a) instance at infinite a is
   needed to obtain the full lower injection and the bijection.
3. IU4101.Simultaneous w X O R a. Produce the single internal Borel
   self-reduction for every well-ordered coded family of arbitrary maps.
   The agreement calculations above do not prove the AD category and
   recoding construction. PairRecoding is equivalent on this carrier and
   cannot be assumed as a solution.

The literal imported types, definitions and axiom reports are recorded
in logs/import.log with input Checks.lean. Earlier, less specialized
conditional assemblies are included because later proofs use them.

## Dependencies and checks

DEPENDENCIES.tsv gives the actual topological import order, original paths,
Git blobs, file sizes and source and object SHA-256 values. The 177 public
units are pinned to the revision given above. The native donor root is
original-native-donor-root. The two native audit-only roots were inspected
and are absent from the actual imported closure. The proofs from that root
were left in place. The source delta contains only the new units.
Nonpublic native units are required for a build. Their unmodified sources
are indexed under the donor root, with their original manifest hashes
in DONORS.tsv.

The extra pre-existing donor src/IU4102PlacementInFixedBank.lean was
present beside the seven frozen causal modules. Its nominal object was
verified independently with leanchecker --verbose IU4102PlacementInFixedBank
(exit 0, fixed-bank-kernel.log). Both imported projection heads passed
the fresh import and axioms check. There is no original strict exit record
for this extra unit in the frozen result tables. No donor was rebuilt.
No receipt from the new compilation is attributed to an older source.

RESULTS.tsv binds each new source to its exact strict command, object hash,
diagnostics, separately named kernel command, original exit statuses and
raw logs. CHECKS.json records the fresh import run and tool hashes.
The strict compiler used -j1 --trust=0 -DwarningAsError=true
-DautoImplicit=false -DrelaxedAutoImplicit=false. Each successful silent
strict run has a zero-byte log. The named kernel runs replayed only the
specified new module. No recursive fresh replay of frozen imports was run.
Lean 4.35.0, compiler eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
The only stock import is Init. Mathlib pin
56a005855ea17e0b0958f73ec801ae140b0a1679 is unused by this closure.

The checked build used LEAN_PATH=obj:original-native-donor-root/obj
in the verification directory. To reproduce against a prepared donor object
directory, set the second entry accordingly. In a clean extraction create
obj, then run strict_command and kernel_command from RESULTS.tsv in row order.
Run the CHECKS.json command from the same directory. The original recording
script receipt3.py expects the new flat sources in the working directory
and a fresh output directory as its second argument. Its first argument
was IU4102FiniteGeometry. Compiled objects are excluded from the source delta.
