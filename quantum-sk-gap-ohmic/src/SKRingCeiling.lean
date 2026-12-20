module
public import SKSelectedBath

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

def freeLogZ (n : ℕ) (Γ β : ℝ) (X : Kern) :=
  expoZ (freeLoops n Γ β) (localMark β X)

theorem free_push (hb : 0 < β) (Γ : ℝ) (X : Kern) (n : ℕ) :
    freeLogZ n Γ β X = ∫ x, Real.exp (railMark X x) ∂(freeLoops n Γ β).map (rail β) := by
  rw [integral_map (rail_m β).aemeasurable (railMark_m X n).exp.aestronglyMeasurable]
  simp_rw [railMark_eq hb.le]
  rfl

theorem free_log_prod (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) {m : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    freeLogZ (m+n) Γ β X = freeLogZ m Γ β X * freeLogZ n Γ β X := by
  have := free_prob hg hb m
  have := free_prob hg hb n
  rw [free_push hb,free_block_law hg hb,integral_map (stitch_m β).aemeasurable
    (railMark_m X (m+n)).exp.aestronglyMeasurable]
  simp_rw [mark_adds hb.le hm hn,Real.exp_add]
  exact integral_prod_mul (fun p : History m => Real.exp (localMark β X p))
    (fun p : History n => Real.exp (localMark β X p))

theorem free_log_power (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (hn : 0 < n) :
    freeLogZ n Γ β X = freeLogZ 1 Γ β X ^ n := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [free_log_prod hg hb X hn one_pos,ih,pow_succ]

theorem finite_ring_upper (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (hn : 0 < n) (t : ℝ) :
    correctedPressure n Γ β t X ≤ ringFree Γ β X := by
  let V := fun g : Sample n => Real.log (markedW Γ β t X g)
  have i : Integrable V (disorder n) := log_volume_int hg hb n t _ _
  have h : (fun g => Real.exp (V g)) = (markedW Γ β t X (n:=n)) := by
    funext g
    exact Real.exp_log (volume_pos hg hb ..)
  have u := exp_center_le i (by rw [h];exact volume_int hn hg hb ..)
  rw [h,corrected_average hn hg hb] at u
  change Real.exp (∫ g, V g ∂disorder n) ≤ freeLogZ n Γ β X at u
  rw [free_log_power hg hb X hn] at u
  have := free_prob hg hb 1
  have v : 0 < freeLogZ 1 Γ β X := expo_pos (local_tilt_tame β X 1)
  have a := (Real.le_log_iff_exp_le (pow_pos v n)).mpr u
  rw [Real.log_pow] at a
  change (∫ g, V g / n ∂disorder n) ≤ Real.log (freeLogZ 1 Γ β X)
  rw [integral_div,div_le_iff₀' (by positivity : (0:ℝ)<n)]
  exact a

theorem contact_ring_upper (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) :
    physicalF Γ β X ≤ ringFree Γ β X :=
  le_of_tendsto (physicalF_exact hg hb X)
    ((eventually_gt_atTop 0).mono fun _ hn => finite_ring_upper hg hb X hn 1)

-- REPORTS
end SK
end
end
#check SK.free_push
#print axioms SK.free_push
#check SK.free_log_prod
#print axioms SK.free_log_prod
#check SK.free_log_power
#print axioms SK.free_log_power
#check SK.finite_ring_upper
#print axioms SK.finite_ring_upper
#check SK.contact_ring_upper
#print axioms SK.contact_ring_upper
