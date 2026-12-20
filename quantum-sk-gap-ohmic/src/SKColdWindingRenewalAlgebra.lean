module
public import SKColdWindingConvolution

@[expose] public section
noncomputable section
open scoped ENNReal Classical
namespace SKCold.Winding

theorem physical_convolution_assoc (F G H : ℤ → ℝ≥0∞) :
    latticeConv (latticeConv F G) H=latticeConv F (latticeConv G H) := by
  funext z
  unfold latticeConv
  calc
    _ = ∑' y : ℤ,∑' x : ℤ, (F x*G (y-x))*H (z-y) :=
      tsum_congr fun _ => ENNReal.tsum_mul_right.symm
    _ = ∑' x : ℤ,∑' y : ℤ, (F x*G (y-x))*H (z-y) := ENNReal.tsum_comm
    _ = ∑' x : ℤ,∑' u : ℤ, F x*(G u*H (z-x-u)) := by
      apply tsum_congr
      intro x
      let e : ℤ ≃ ℤ := Equiv.addRight x
      calc
        _ = ∑' u : ℤ, (F x*G (e u-x))*H (z-e u) := (e.tsum_eq _).symm
        _ = _ := by
          apply tsum_congr
          intro u
          change (F x*G (u+x-x))*H (z-(u+x))=_
          rw [add_sub_cancel_right,show z-(u+x)=z-x-u by omega,mul_assoc]
    _ = _ := tsum_congr fun _ => ENNReal.tsum_mul_left

/-- Exact coefficient fusion of the source renewal derivative:
when m,n convolutions meet at a retarded bond there are m+n+1 powers.
The h factors are already included in each physical F and K. -/
theorem renewal_coefficient_fusion (F K : ℤ → ℝ≥0∞) (m n : ℕ) :
    let P := latticeConv K F
    latticeConv (latticeConv (convolutionSteps F P m) K) (convolutionSteps F P n) =
      convolutionSteps F P (m+n+1) := by
  let P := latticeConv K F
  change latticeConv (latticeConv (convolutionSteps F P m) K) (convolutionSteps F P n) =
    convolutionSteps F P (m+n+1)
  induction n with
  | zero =>
    simp only [convolutionSteps,physical_convolution_assoc]
    rfl
  | succ n ih =>
    change latticeConv (latticeConv (convolutionSteps F P m) K)
        (latticeConv (convolutionSteps F P n) P) =
      convolutionSteps F P (m+(n+1)+1)
    rw [←physical_convolution_assoc,ih]
    rw [show m+(n+1)+1=m+n+1+1 by omega]
    rfl

end SKCold.Winding
end
#print axioms SKCold.Winding.physical_convolution_assoc
#print axioms SKCold.Winding.renewal_coefficient_fusion
