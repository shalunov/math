module
public import SKRowPrevalence

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {D : Kern} {w : ℝ}

theorem unmarked_state (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (p : ringDeficit Γ β 0 D ≤ 0) :
    physicalF Γ β (ringField β 1 D) = ringFree Γ β (ringField β 1 D) ∧
      ringState Γ β 1 D := by
  have a := le_antisymm (contact_ring_upper hg hb _) (sub_nonpos.mp p)
  have v := ring_at_contact hg hb d a.ge
  rw [show shiftedMark (β^2/4) 0 D = ringField β 1 D by
    simp [shiftedMark,ringField,circleScale]] at a v
  exact ⟨a,v,(amp_one hg hb d).trans (congrArg (· - circleScale β 1 * ‖D‖^2) a)⟩

theorem nearby_deficit (hg : 0 ≤ Γ) (hb : 0 < β)
    {e : ℝ} (p : e < ringDeficit Γ β 0 D) :
    ∃ r : ℝ, 0 < r ∧ ∀ K Y : Kern, ‖K‖ < r → ‖Y-D‖ < r → e < ringDeficit Γ β K Y := by
  have h : Continuous (fun z : Kern × Kern => ringDeficit Γ β z.1 z.2) := by
    have u : Continuous (fun z : Kern × Kern => shiftedMark (β^2/4) z.1 z.2) := by
      unfold shiftedMark
      fun_prop
    exact ((ring_continuous hg hb).comp u).sub ((corrected_cont hg hb (physicalF_exact hg hb)).comp u)
  obtain ⟨r,b,t⟩ := Metric.mem_nhds_iff.mp (h.continuousAt (x:=(0,D)) (lt_mem_nhds p))
  refine ⟨r,b,fun K Y k y => @t (K,Y) ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq,dist_zero_right,dist_eq_norm]
  exact max_lt k y

theorem measured_contact (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (t : ∀ u : ℝ, 0 < u → ∀ r : ℝ, 0 < r → ∃ K Y : Kern, ‖K‖ < r ∧ ‖Y-D‖ < r ∧
      ∀ᶠ n in atTop, boxLaw.real
        (excludedBox Γ β γ (shiftedMark (β^2/4) K Y) n u) ≤ u) :
    physicalF Γ β (ringField β 1 D) = ringFree Γ β (ringField β 1 D) ∧
      ringState Γ β 1 D := by
  apply unmarked_state hg hb d
  by_contra! l
  let e := ringDeficit Γ β 0 D/4
  obtain ⟨u,b,a⟩ := prevalent_test hg hb h (show 0 < e by unfold e;positivity)
  obtain ⟨r,p,s⟩ := nearby_deficit hg hb (show 2*e < ringDeficit Γ β 0 D by unfold e;linarith)
  obtain ⟨K,Y,k,y,m⟩ := t u b r p
  obtain ⟨n,⟨_,q⟩,z⟩ := ((a _ (s K Y k y)).and_eventually m).exists
  exact q.not_ge z

-- REPORTS
end SK
end
end
#check SK.unmarked_state
#print axioms SK.unmarked_state
#check SK.nearby_deficit
#print axioms SK.nearby_deficit
#check SK.measured_contact
#print axioms SK.measured_contact
