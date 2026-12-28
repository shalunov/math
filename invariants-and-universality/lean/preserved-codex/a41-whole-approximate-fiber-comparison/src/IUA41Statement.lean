import IUA41Encoding

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace IUA41


/-- Borel lifts of degree maps, on all representatives. -/
structure BorelLift (F : Cantor → Cantor) : Prop where
  measurable : Measurable F
  respects : ∀ x y, actualDegree x = actualDegree y →
    actualDegree (F x) = actualDegree (F y)

/-- Martin comparison, with no uniformity requirement on witnessing programs. -/
def MartinLe (F G : Cantor → Cantor) : Prop :=
  OnCone fun x => ActualTuringLe (F x) (G x)

/-- The witness condition over a target y, in degree. -/
def Over (F : Cantor → Cantor) (c y t : Cantor) :=
  ActualTuringLe c t ∧ actualDegree (F t) = actualDegree y

def fiber (F G : Cantor → Cantor) (c y : Cantor) : Set Degree :=
  {d | ∃ t, Over F c y t ∧ actualDegree (G t) = d}

/-- W_c(x) in the manuscript. -/
def W (F G : Cantor → Cantor) (c x : Cantor) : Set Degree := fiber F G c (F x)

def eligible (F : Cantor → Cantor) (c : Cantor) : Set (Cantor × Cantor) :=
  {p | ActualTuringLe c p.1 ∧ Over F c (F p.1) p.2}

/-- For a fixed base c. Only the values with x above c are constrained.
The Borel test is on the eligible-pair subspace. Indexing by the actual
quotient ensures that equivalent G-names are counted only once. -/
structure Approximate (F G : Cantor → Cantor) (c : Cantor)
    (p : ℕ → Cantor → Degree → ℝ) : Prop where
  prob : ∀ n x, ActualTuringLe c x → ProbabilityOn (W F G c x) (p n x)
  read : ∀ n, Measurable (fun w : eligible F c =>
    p n w.val.1 (actualDegree (G w.val.2)))
  agree : ∀ x x', ActualTuringLe c x → ActualTuringLe c x' →
    actualDegree (F x) = actualDegree (F x') →
    Tendsto (fun n => variation (p n x) (p n x')) atTop (𝓝 0)

/-- The probability sequence may depend on the base. -/
def CofinalFields (F G : Cantor → Cantor) : Prop :=
  ∀ b : Cantor, ∃ c : Cantor, ActualTuringLe b c ∧ ∃ p, Approximate F G c p

end IUA41
