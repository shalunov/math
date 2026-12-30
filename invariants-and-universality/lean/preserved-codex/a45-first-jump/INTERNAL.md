> Historical internal interfaces at the earlier checkpoint. The complete final proof is now in [ADMain](FirstJump/ADMain.lean) and [ADClient](FirstJump/ADClient.lean); see [MODEL.md](MODEL.md) for the completed route.

# Internal coordination for the first jump

This is an interface note, not an additional axiom list. All module names below are existing files of this private checkpoint or the pinned public A.4.3. Use the Lean and Mathlib versions in ABI.md. Internal clients need only the monograph stock and RR objects. Keep the quantifiers over a possibly nonstandard model.

## Import pins and names

```lean
import FirstJump.InternalSpec
import FirstJump.AttainmentInternal
import FirstJump.SimulationInternal
import FirstJump.MassInternal
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
universe u
variable {M : Model.{u}} {F : Real M → M.obj}
```

The exact targets are FirstJump.Internal.ADTheorem and ADInterval. AD M and DC M are the hypotheses on the first-order ZF model. RR.Internal.DegreeMap F is Field F, existence of some local representative at each input, and invariance under equality of degrees. Model natural numbers are N M. Fn M are natural-valued functions. Witnesses must have the requisite Inside, Computes, D, RV, Num or Field evidence, as appropriate. A function in the metatheory alone does not supply such evidence.

## Transfer

Use FirstJump.Internal.LeftCE, TwoOpens and Tested in InternalSpec. Given TLe x f, MartinLof x m, LeftCE x m, TwoOpens x f m, MartinLof x z and LeftCE x z, supply FirstJump.Internal.BothPrograms x f z. The latter is the literal containment version. Its weakening BothPrograms.to_test is checked. BothPrograms only needs the very same two input oracles as TwoOpens. A dyadic name is an oracle-computable a with value hi(a s) divided by 2 raised to lo(a s). The lower and upper squeeze uses RR.Internal.Cubical.rank. Thin at every internal precision measures the exception. No premise about m belonging to W is available. All levels are zero-based with the full charge bound at S j. Native minima should furnish LeftCE x z for a random minimum, together with TLe (jump x) (join x z). See FirstJump.AttainmentInternal.Least and TreeOf for the recovered instance.

## Coding

The ordinary inputs are the selected weakly continuous rows of the majorants package. The native schedule must work for the same rows and supply the effective state, a fresh finite block law, the signed conditioning identity with the outer history held fixed and a summable drift bound uniform in the positive test level. The output family needs a model-coded v of type Real M → Real M → Real M with FirstJump.AttainmentInternal.CodeInModel v and ContinuousCode v, and one base b with
```lean
∀ x, TLe b x → ∀ R, degree (v x R) = degree (join x R)
```
Use one schedule before the cone base. Every finite vertex, including low ones, is used for estimates. Do not assume positivity on a prescribed zero-measure fiber.

## Estimates

Recover the family of relative open sublevel cuts for every strip, outer word, model level, finite selector and dyadic comparison. One common coded family should have FirstJump.RecoveryInternal.Defined G and OpenCuts G for G of type N M → Real M → Real M → Prop. The third argument is the competing tape. The exterior of the strip may be included in every open cut. All finite indices can be bundled with cp. The ordinary strip is Scalar.strip l for l at least three. The estimate must dominate the conditional selected average at the actual argument, after taking the coding limit. Use a single threshold level before the quantifier over all matching selector codes of all internal lengths. The level may depend on the strip, outer cylinder, x, w and z.

FirstJump.MassInternal.Above W k j m d means the normalized probability for level j exceeds m divided by 2^d, with the normalization factor 2^(k j). It uses the monograph charge W j n, unbounded over internal n. The actual numeric test for this fact is provided by threshold. The paired cut code is cp j (cp m d). FirstJump.MassInternal.effectively_closed proves the code for all the accepted cuts from these concrete probabilities. For example, testing S below the dyadic cutoff minus a fixed dyadic slack and O above the cutoff suffices. The slack can be chosen strictly between 2/100 and the separation gap. The written singleton with slack 1/10 needs the corresponding rational sublevel shift in the cut family. No estimates provider should assume any such upper estimate already established.

## Recovery boundary and assignment

FirstJump.AttainmentInternal.select_and_read consumes InModel, Compact, SwapRandomness, section minima, Small E for adjoining with the identity off AllOpen E, PredicateInModel P and existential witnesses for P. It returns a closed success core with a dyadic density guarantee. The indices for the representative are outputs of this step. FirstJump.SimulationInternal.nested_test and nested_exact handle the actual finite oracle transcripts. Recovery owns packing and normalizing the observed trials and deriving the matching and upper inequalities. The native modules for computing an isolated point and using the resulting jump reduction are SingletonInternal, CutsInternal and MassInternal. They do not alone supply the probability estimates.

The model proofs and the Borel-lift proofs are distinct. No reduction from the model's real type to ordinary Cantor space by taking an external sequence of bits is justified.
