module
public import SKPersistentTop

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {D K : Kern}

theorem ring_continuous (hg : 0 ≤ Γ) (hb : 0 < β) : Continuous (ringFree Γ β) := by
  have := free_prob hg hb 1
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
  apply log_expo_lip (local_tilt_tame ..) (local_tilt_tame ..)
  intro p
  simp only [localMark,Nat.cast_one,one_mul,← inner_sub_left]
  exact (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) (cross_unit ..))

theorem ring_deriv (hg : 0 ≤ Γ) (hb : 0 < β) (X J : Kern) :
    HasDerivAt (fun t : ℝ => ringFree Γ β (X+t • J))
      (expoE (freeLoops 1 Γ β) (localMark β X) (localMark β J)) 0 := by
  have := free_prob hg hb 1
  have a := fixed_window (local_tilt_tame β X 1)
  have b := fixed_window (local_tilt_tame β J 1)
  have e (t : ℝ) : localMark (n:=1) β (X+t • J) =
      fun p => localMark β X p + t*localMark β J p := by
    funext p
    simp [localMark,inner_add_left,real_inner_smul_left]
  have q : LocalCap (fun t => localMark (n:=1) β (X+t • J)) := by
    simp_rw [e]
    exact window_add a (window_mul (scalar_window continuous_id) b)
  have u := log_expo_diff (μ:=freeLoops 1 Γ β) q b (by
    intro t p
    simp_rw [e]
    exact ((hasDerivAt_id' t).mul_const _).const_add _ |>.congr_deriv (one_mul _)) 0
  simpa only [ringFree,zero_smul,add_zero] using u

theorem ring_at_contact (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) K)
    (v : ringFree Γ β (shiftedMark (β^2/4) K D) ≤ physicalF Γ β (shiftedMark (β^2/4) K D)) :
    ringFixed Γ β (shiftedMark (β^2/4) K D) D := by
  intro J
  obtain ⟨_,_,_,_,_,iffd,h,_⟩ := marked_pressure_contact hg hb K
  obtain ⟨z,rfl,l⟩ := (iffd D).mp d
  let x := shiftedMark (β^2/4) K z.val
  let f := fun t : ℝ => ringFree Γ β (x+t • J) - t * inner ℝ J z.val
  have m : IsLocalMin f 0 := by
    apply Eventually.of_forall
    intro t
    let Y := x+t • J
    have b : inner ℝ Y z.val - physicalF Γ β Y ≤ SKPressureContact.conj (physicalF Γ β) z :=
      le_csSup z.property (Set.mem_range_self Y)
    have q := contact_ring_upper hg hb Y
    have w := (h z l).2.2.1
    change f 0 ≤ f t
    simp only [f,zero_smul,add_zero,zero_mul,sub_zero]
    unfold Y at b q
    rw [inner_add_left,real_inner_smul_left] at b
    unfold x at *
    linarith
  have a := (ring_deriv hg hb x J).sub ((hasDerivAt_id' (0:ℝ)).mul_const (inner ℝ J z.val))
  rw [one_mul] at a
  exact sub_eq_zero.mp (m.hasDerivAt_eq_zero a)

-- REPORTS
end SK
end
end
#check SK.ring_continuous
#print axioms SK.ring_continuous
#check SK.ring_deriv
#print axioms SK.ring_deriv
#check SK.ring_at_contact
#print axioms SK.ring_at_contact
