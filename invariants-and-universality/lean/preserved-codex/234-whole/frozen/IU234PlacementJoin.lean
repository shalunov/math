import IU234Carry
import IU234Separation

/-! Remaining joins for the printed corollary. No embedding or block-limit
hypothesis remains. The rank obstruction and local providers are still
external inputs, so neither endpoint below is unconditional. -/
open Set Function Filter Topology
open InvariantsUniversality.PrimeExtension InvariantsUniversality.Resampling
open InvariantsUniversality.ThirdPower
noncomputable section
namespace IU234.Placement
universe u v

/-- Only the ideal side of the old density interface. -/
structure IdealInputs where
  I : BitIdeal ℕ
  membership : ∀ S, S ∈ I.sets ↔ densityZero S
  finite : I.ContainsFinite
  noExtension : NoProperExtension I .sigma 3

def IdealInputs.dock (d : IdealInputs) : DensityDock where
  I := d.I
  membership := d.membership
  finite := d.finite
  noExtension := d.noExtension
  embedding := embedding

/-- The existing countable product eraser and assembly use the explicit
first-free copy on the joint residual test. -/
theorem density_from_inputs (d : IdealInputs) (localD : Forwarded.{u} Ed) :
    Simultaneous.{u,v} Ed SigmaProduct :=
  from_forwarded (density_products d.dock) localD

/-- Literal remaining graph data. There is no reduction assumption. -/
structure GraphInputs where
  harmonicEquivalence : Equivalence E2
  harmonicRank : PrimeSigma 2 {p : Tape × Tape | E2 p.1 p.2}
  densityBorel : MeasurableSet {p : Tape × Tape | Ed p.1 p.2}
  met : ∀ k, MetricSpace (Word k)
  normalized : ∀ k x y, @dist _ (met k).toDist x y = hamming k x y
  polish : ∀ k, @PolishSpace (Word k) (met k).toUniformSpace.toTopologicalSpace
  borel : ∀ k, @BorelSpace (Word k) (met k).toUniformSpace.toTopologicalSpace _
  measurable : Measurable blocks

def GraphInputs.dock (g : GraphInputs) : GraphDock where
  harmonicEquivalence := g.harmonicEquivalence
  harmonicRank := g.harmonicRank
  densityBorel := g.densityBorel
  met := g.met
  normalized := g.normalized
  polish := g.polish
  borel := g.borel
  measurable := g.measurable
  dyadic := dyadic

/-- Conditional assembly only. These conclusions are the unchanged four
printed clauses, with the original weighted and product proofs imported. -/
theorem conditional_separation (d : IdealInputs) (g : GraphInputs)
    (localD : Forwarded.{u} Ed) (localW : ∀ w, Forwarded.{u} (Ew w)) :
    Simultaneous.{u,v} Ed SigmaProduct ∧
    (∀ w : Weights, Simultaneous.{u,v} (Ew w) VProduct) ∧
    Perp Ed (Ew harmonic) ∧ Perp (Ew harmonic) Ed :=
  printed_simultaneous_separation_2_3_4 d.dock g.dock localD localW

end IU234.Placement
