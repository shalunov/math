# Local selection, §8.2.1, inv:l:select

[Original printed lemma and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L143-L177), label `inv:l:select`.

> For a total relation on two real variables there is a Borel selection on a conull set. There is also one on a comeager set.

## Checked result

```lean
import J821Final
open IU823FO IU821FO
universe u

#check (IU821FO.printed_local_selection_821.{u} :
  ∀ M : IU823FO.Model.{u}, AD M → ∀ R : M.obj, Typed M R → Total M R →
    MeasurePart M R ∧ CategoryPart M R)
```

The standalone measure declaration is in J821Paste and has the identical telescope with conclusion MeasurePart M R. Its name is IU821FO.printed_local_selection_measure_821. The category declaration with conclusion CategoryPart M R is IU821FO.printed_local_selection_category_821 in J821Category. The complete audit module J821Audit includes a literal type ascription expanding the relation, the two graph witnesses, their successful domains and the finite cardinal and density tests. The complete definitions are in J821Statement.

M is any supplied first-order structure satisfying IU823FO.Model, including structures with externally nonstandard omega. M has the public membership axioms and both formula schemes. There is no existence assertion. Typed restricts R to pairs of members of the internal power set of omega. Total quantifies over all those reals. The only further premise is the model's own AD. All indices, lengths, functions on plays and countable sequences used for the two codes are internal. Nothing is transferred from the transitive version.

For each selector a single internal graph defines a total function. One internal real simultaneously presents all its true-bit preimages as unions of intersections of open rows. This is a concrete Borel certificate of rank at most Σ³₀ per bit. Each category row is open and intersects every basic cylinder. The measure exception is the intersection of the open rows of E. At every internal level n the distinct canonical binary words hit by row j with witnesses of length at most n have count at most 2ⁿ/2ʲ. The actual injection condition Small is proved equivalent to this count test by small_iff, hit_count, level_count and copy_count. Thus each row has precisely the required finite dyadic upper bound. These are the local fair-coin null-cover and dense-open definitions. The proof makes no ambient probability, choice of external branches, arbitrary-set regularity or general existence-of-law assumption.

## Proof map

* J821Games constructs payoffs by Separation on actual pairs of internal play graphs. J821Cylinders constructs dense history requirements on both sides. The public IU823FO.Fusion construction realizes a common first coordinate against a first-player strategy for any chosen witness. J821FirstFit, J821Greedy and J821Category use the least compatible extending block and prove prefix stability through all internal lengths. The graph has zero default outside the dense intersection.
* J821Runs and J821Choice implement causal strategies and derive internal real choice from AD. J821Solovay through J821Batches count legal finite masks on the model's own levels. At round i the exponent is k+3(i+1). Counting the two bit histories costs a factor of 4^(i+1). Geometry bounds all possible bans. A small projection cover splits into an internal sequence of legal batches, contradicting the finite padded counterplay.
* The compact approximation uses near-minimal open covers indexed by full finite history. J821Open through J821Hulls show that shrinking such an envelope to histories with a correct next bit, legal reply and continuation costs only the assigned dyadic error. The union of the errors is small. J821Core retains a positive closed subset of the root projection envelope. J821Walk and J821Piece decode the least finite compatible reply and certify local constancy of each output bit there. This supplies continuous compact pieces without invoking a general AD regularity theorem or a global leftmost-branch measurability principle.
* J821Residual minimizes the cost of the open complements of successful pieces at each precision. A positive missed set would yield a positive closed subset by simultaneous finite truncation, then a further selector contradicting minimality. J821Paste merges the pieces by first success and codes all exceptional rows in a single real.
* J821Uniform through J821Sentence give one uniform parameter-free IU16410.Formula sentence per Lean universe. Uniform.gameFormula and Uniform.relationFormula put the formula quantifier before the model and assignment quantifiers. The bodies are interpreted independently of the mathematical implication. Each has only slot 0 available. Uniform.sentence_closed proves syntactic closure. Uniform.raw_games_iff checks the alternate literal strategy-graph interpretation with the public raw_ad_iff. Uniform.sentence_iff identifies the complete sentence with IU821FO.Printed. Uniform.sentence_holds verifies its truth for every supplied M and assignment. The formula is specified noncomputably by its verified construction. No serialized syntax tree is claimed.

## Immutable closure and checks

The original source-order.tsv is from shalunov/math c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32, invariants-and-universality/lean/preserved-codex/823/source-order.tsv, Git blob 9270c081e2de74ccde3efc75c7830d348cc6d91c. It includes CohenModel and IU823Sem. The first 25 data rows of receipt.tsv specify the exact reachable public source closure by repository path, Git blob and SHA-256. The 41 subsequent rows specify the complete new delta in dependency order. The full upstream index has three additional files outside this closure. J821Final uses 22 public and 34 new modules including itself. J821Paste uses 22 public and 33 new modules including itself. J821Sentence adds IU823Interpret, IU823Address and IU823Strategies to the public closure. The only other explicit import is stock Lean. No Mathlib, prior transitive objects or binary payload are needed in this handoff.

Lean 4.35.0 commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc on x86_64 Linux. The executable hashes are recorded in toolchain.txt. The checked workspace used a plain prefix with dep/ holding the public objects, out/ holding the new objects, and LEAN_PATH set to absolute out/ and dep/ in that order. LEAN_NUM_THREADS was 3. For each module m, the strict command ran from the corresponding source directory.

```sh
lean -j2 --trust=0 -DwarningAsError=true -DautoImplicit=false -o "../out/$m.olean" "$m.lean"
```

For the 25 public inputs the output prefix was ../dep/. Separate named stock kernel verification for each new object used the following command from the package root.

```sh
leanchecker --verbose "$m"
```

The [check](check) and [replay](replay) scripts are the original strict and named kernel selectors. env.sh in this delta is portable and expects the pinned tools on PATH. Raw logs, including empty success logs, are under logs/. new.sha256 and imports.sha256 bind original source, object and raw log bytes in the checking workspace. Object hashes are receipts only. The source-only package omits those objects. receipt.tsv binds the source and checks per module. J821Audit.log contains the actual checked heads and full axiom output. axioms.tsv extracts 573 named new declarations and four imported bridge checks. All use subsets of propext, Classical.choice, Quot.sound. SHA256SUMS checks the files present in the handoff.

The exact 25 public providers are already in the repository and are not duplicated. The older transitive-model package is unchanged. This release adds the distinct arbitrary-membership-model result. Original verification data are preserved; publication did not recompile.
