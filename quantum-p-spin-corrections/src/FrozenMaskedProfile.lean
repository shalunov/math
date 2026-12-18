module

public import PhysicalMask
public import PhysicalProfile
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ}
def frozenMaskLeft (p : ℕ) (L α η : ℝ) (x : Spin n) (k : Profile n) :=
  frozenBlockMask p L α η k x (finalSpin (site k) x)
def frozenMaskRight (p : ℕ) (R α η : ℝ) (q : Profile n) (x : Spin n) (k : Profile n) :=
  frozenBlockMask p R α η (fun i => 2*q i-k i) (finalSpin (site k) x) x

theorem frozen_pair_reaches_start (q : Profile n) (k : LeftFeasible q) (x : Spin n) :
    finalSpin (site (fun i => 2*q i-k.val i)) (finalSpin (site k.val) x) = x := by
  rw [physical_close_pair]
  intro i
  have h := k.property i
  omega

/-- The fixed Nt closed count box really glues with the literal endpoint/active-site tests. -/
theorem frozen_closed_profile_glue (q : Profile n) (p : ℕ) (V : Spin n → ℝ) (x : Spin n)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (α η : ℝ) :
    (∫ w, selectedProfileReward q L R V x (frozenMaskLeft p L α η x)
       (frozenMaskRight p R α η q x) w ∂Latest.rect (Slots q) (L+R)) / symmetryFactor q =
      ∑ k : LeftFeasible q,
        ((∏ i, ((k.val i).factorial:ℝ))*(∏ i, ((2*q i-k.val i).factorial:ℝ)))⁻¹ *
        ((∫ u in frozenMaskLeft p L α η x k.val,
            Real.exp (work V (site k.val) x L u) ∂Latest.rect _ L) *
         (∫ v in frozenMaskRight p R α η q x k.val,
            Real.exp (work V (site (fun i => 2*q i-k.val i)) (finalSpin (site k.val) x) R v)
            ∂Latest.rect _ R)) :=
  full_closed_profile_glue q V x hL hR
    (fun k => frozenBlockMask_meas p L α η k x _)
    (fun k => frozenBlockMask_meas p R α η _ _ x)

#print axioms frozen_pair_reaches_start
#print axioms frozen_closed_profile_glue
end Paper3.PhysicalGlue

