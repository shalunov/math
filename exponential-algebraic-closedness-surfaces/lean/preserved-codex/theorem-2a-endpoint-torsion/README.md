# Theorem 2A: algebraic endpoints and torsion tests (checked partial)

This checkpoint formalizes two steps in the [written proof of Theorem 2A](https://github.com/shalunov/math/blob/fc9ffa7eecc38de61b7738d628d51530b0ebc874/exponential-algebraic-closedness-surfaces/exponential-algebraic-closedness-surfaces.tex#L6908-L7027).

- [`EAC.Theorem2A.SampleFold.endpoint_reduction`](src/EACTightEndpointReduction2A.lean#L85) reduces the span-sampling obstruction with one or two samples, under the stated `SampleFold` hypotheses, to data with algebraic exponential endpoints.
- [`EAC.Theorem2A.separated_torsion_tests`](src/EACTightTorsionTests2A.lean#L17) forces the distinguished coefficient of a uniform finite relation to vanish, under the stated torsion-sampling and separation hypotheses. It does not prove separation for the full theorem.

This is **not a Lean proof of Theorem 2A or of its numerical hypothesis L3**. The rank-one, height, orbit and final assembly steps are outside this checkpoint.

## Verification and replay

The [source order](source-order.tsv) contains exactly the 26 production files needed by the two endpoints. The six direct non-stock [public providers](public-providers.tsv) match the tested public base and remain unchanged. The [named verification summary](verification/named-checks.tsv) binds the original successful fresh stock-kernel replays to the exact source and receipt hashes. The named results use only `propext`, `Classical.choice` and `Quot.sound`. The [checker](verification/Replay.lean) and [runner](verification/check.sh) are unchanged.

Set `checkpoint` to the absolute path of this directory. In a **separate checkout** of the [tested public base](https://github.com/shalunov/math/tree/fc9ffa7eecc38de61b7738d628d51530b0ebc874/exponential-algebraic-closedness-surfaces/lean), run the following from `exponential-algebraic-closedness-surfaces/lean` with Lean 4.35.0 and the pinned Mathlib cache (`56a005855ea17e0b0958f73ec801ae140b0a1679`):

```sh
lake build EACProjectSources
for file in "$checkpoint"/src/*.lean; do
  name=${file##*/}
  test ! -e "$name" || exit 1
  cp "$file" "$name"
done
unset LEAN_SRC_PATH
export LEAN_PATH="$(lake env | sed -n 's/^LEAN_PATH=//p')"
test -n "$LEAN_PATH"
while IFS="$(printf '\t')" read -r module _; do
  test "$module" = module && continue
  lean -j1 -o ".lake/build/lib/lean/$module.olean" "$module.lean" || exit 1
done < "$checkpoint/source-order.tsv"
```

Then run the six named milestone checks:

```sh
bash "$checkpoint/verification/check.sh" EACTightEndpointReduction2A EAC.Theorem2A.translated_data EAC.Theorem2A.SampleFold.endpoint_reduction
bash "$checkpoint/verification/check.sh" EACTightCyclotomic2A EAC.Theorem2A.coprime_progression EAC.Theorem2A.rational_power_relation
bash "$checkpoint/verification/check.sh" EACTightMann2A EAC.Theorem2A.vandermonde_groups EAC.Theorem2A.rational_torsion_group
bash "$checkpoint/verification/check.sh" EACTightTorsionSamples2A EAC.Theorem2A.rational_torsion_part EAC.Theorem2A.sampled_torsion_part
bash "$checkpoint/verification/check.sh" EACTightTorsionSpan2A EAC.Theorem2A.torsion_common_denominator EAC.Theorem2A.torsion_common_generators EAC.Theorem2A.torsion_test_coefficients
bash "$checkpoint/verification/check.sh" EACTightTorsionTests2A EAC.Theorem2A.separated_torsion_tests
```

The receipts record the original checks, not a fresh replay of the current default build. No build products are included. The repository’s [Apache 2.0 license](../../../../LICENSE) is unchanged.
