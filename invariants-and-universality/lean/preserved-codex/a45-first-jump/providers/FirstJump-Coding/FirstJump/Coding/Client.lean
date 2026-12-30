import FirstJump.Coding

/-! Separate receiving client with ordinary pointwise input conditions and
the signed scalar difference of concrete representatives. -/
open MeasureTheory
open Filter (Tendsto atTop)
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions (ActualTuringLe actualDegree)
open scoped InnerProductSpace Topology
noncomputable section
namespace FirstJump.Coding.Client

theorem checked (H : ℕ → Tape → Lp ℝ 2 (fairHaar.prod fairHaar))
    (weak : ∀ n, 1 ≤ n → ∀ z : Lp ℝ 2 (fairHaar.prod fairHaar),
      Continuous (fun x => ⟪H n x, z⟫_ℝ))
    (unit : ∀ n, 1 ≤ n → ∀ x, ∀ᵐ p ∂fairHaar.prod fairHaar, 0 ≤ H n x p ∧ H n x p ≤ 1)
    (small : ∀ n, 1 ≤ n → ∀ x,
      (∫ p, H n x p ∂fairHaar.prod fairHaar) ≤ (1/2:ℝ)^n) :
    ∃ (S : Schedule) (b : Tape),
      (∀ d, Continuous (fun p : Tape × Tape => vd S d p.1 p.2) ∧
        (Set.range (fun p : Tape × Tape => vd S d p.1 p.2)).Finite) ∧
      Continuous (fun p : Tape × Tape => v S p.1 p.2) ∧
      (∀ x R, Tendsto (fun d => vd S d x R) atTop (𝓝 (v S x R))) ∧
      (∀ x, ActualTuringLe b x → ∀ R,
        actualDegree (v S x R) = actualDegree (join (x,R))) ∧
      (∀ x R, ActualTuringLe (join (x,R)) (v S x R)) ∧
      (∀ d n, 1 ≤ n →
        ∑ E ∈ states S d, (∫ p, |changeAt S d (fun a => H n a p) E|
          ∂fairHaar.prod fairHaar) ≤ (1/2:ℝ)^d) ∧
      (∀ d x r (W : Tape → ℝ), Reads (pos S d) W → ∀ F : Tape → ℝ,
        (∫ t, W t * (F (vd S (d+1) x (join (r,t))) - F (vd S d x (join (r,t)))) ∂fairHaar) =
          ∫ t, W t * changeAt S d F (current S d x (join (r,t))) ∂fairHaar) := by
  obtain ⟨S, b, good, fin, cont, conv, deg, _, _, signed⟩ :=
    coding (H := H) ⟨weak, unit, small⟩
  exact ⟨S, b, fin, cont, conv, deg, join_le_v S, good.changeAt_le, signed⟩

#print FirstJump.Coding.Bounds
#print FirstJump.Coding.Good
#print FirstJump.Coding.delta
#print FirstJump.Coding.changeAt
#check FirstJump.Coding.coding
#check FirstJump.Coding.Client.checked
#check FirstJump.Coding.conditioned_le
#check FirstJump.Coding.prefix_reads
#check FirstJump.Coding.uniform
#check FirstJump.Coding.degree
#check FirstJump.Coding.Good.summable
#print axioms FirstJump.Coding.coding
#print axioms FirstJump.Coding.Client.checked
#print axioms FirstJump.Coding.conditioned_le
#print axioms FirstJump.Coding.uniform

end FirstJump.Coding.Client
