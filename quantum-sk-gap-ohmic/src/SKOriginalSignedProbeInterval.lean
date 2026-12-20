module
public import SKProbeRemoval

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open SKPressureContact

variable {Γ β : ℝ}

/-- At any fixed actual mark, the left and right pressure slopes are
the ends of a single interval containing the Gibbs oscillator projections,
up to exponentially small probability outside any enlargement. Neither
uniqueness of the marked optimizer nor common probes are assumed. -/
theorem original_marked_signed_probe_interval (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) :
    let F := physicalF Γ β
    ∃ L U : ℝ → ℝ,
      (∀ w : ℝ,
        IsLeast ((fun Y : Kern => oscProbe β Y w) '' optimizerSet β F K) (L w) ∧
        IsGreatest ((fun Y : Kern => oscProbe β Y w) '' optimizerSet β F K) (U w) ∧
        HasDerivWithinAt (fun t : ℝ => envelope β F (K + t • probeMark hb w))
          (L w) (Iio 0) 0 ∧
        HasDerivWithinAt (fun t : ℝ => envelope β F (K + t • probeMark hb w))
          (U w) (Ioi 0) 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (δ C : ℝ) (B : ∀ n, Set (Sample n)),
        0 < δ ∧ 0 < C ∧ SmallEvent disorder B ∧
        ∀ᶠ n in atTop, ∀ g ∉ B n,
          (tiltedPathLaw Γ β K g).real
            {p | ∃ w : ℝ, oscProbe β (crossQ β p p) w ≤ L w-ε ∨
              U w+ε ≤ oscProbe β (crossQ β p p) w} ≤ C * Real.exp (-(n*δ)) := by
  let F := physicalF Γ β
  have h := physicalF_exact hg hb
  choose A a lo hl using fun w : ℝ => left_slope hg hb h K (probeMark hb w)
  choose D d hi hu using fun w : ℝ => right_slope hg hb h K (probeMark hb w)
  let L := fun w : ℝ => oscProbe β (A w) w
  let U := fun w : ℝ => oscProbe β (D w) w
  refine ⟨L,U,?_,?_⟩
  · intro w
    refine ⟨⟨⟨A w,a w,rfl⟩,?_⟩,⟨⟨D w,d w,rfl⟩,?_⟩,?_,?_⟩
    · rintro _ ⟨Y,y,rfl⟩
      simpa only [L,probe_pair] using lo w Y y
    · rintro _ ⟨Y,y,rfl⟩
      simpa only [U,probe_pair] using hi w Y y
    · simpa only [L,probe_pair] using hl w
    · simpa only [U,probe_pair] using hu w
  · intro ε he
    obtain ⟨δ,C,B,v,u,b,z⟩ := marked_tube hg hb h K ε he
    refine ⟨δ,C,B,v,u,b,?_⟩
    filter_upwards [z] with n hn g j
    have := tilted_prob hg hb K g
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hn g j)
    rintro p ⟨w,hw⟩ Y y
    have e : oscProbe β (crossQ β p p) w = oscProbe β (Qblock β p) w := by
      rw [← finite_probe hb,← probe_pair hb,real_inner_comm]
    rw [e] at hw
    have q := abs_le.mp (probe_change hb (Qblock β p) Y w)
    have l : L w ≤ oscProbe β Y w := by
      simpa only [L,probe_pair] using lo w Y y
    have r : oscProbe β Y w ≤ U w := by
      simpa only [U,probe_pair] using hi w Y y
    rcases hw with hw | hw
    · linarith [q.1]
    · linarith [q.2]


def markedProbeSecantLo (Γ : ℝ) (hb : 0 < β) (K : Kern) (w u : ℝ) :=
  (envelope β (physicalF Γ β) K -
    envelope β (physicalF Γ β) (K-u • probeMark hb w))/u

def markedProbeSecantHi (Γ : ℝ) (hb : 0 < β) (K : Kern) (w u : ℝ) :=
  (envelope β (physicalF Γ β) (K+u • probeMark hb w) -
    envelope β (physicalF Γ β) K)/u

/-- No directional derivative or phase uniqueness is needed to
enclose a true optimizer with fixed-step signed pressure secants. -/
theorem optimizer_between_marked_probe_secants (hg : 0 ≤ Γ) (hb : 0 < β)
    {K Y : Kern} (y : Y ∈ optimizerSet β (physicalF Γ β) K)
    (w : ℝ) {u : ℝ} (hu : 0 < u) :
    markedProbeSecantLo Γ hb K w u ≤ oscProbe β Y w ∧
      oscProbe β Y w ≤ markedProbeSecantHi Γ hb K w u := by
  let J := probeMark hb w
  have h := physicalF_exact hg hb
  have l := contact_compare hg hb h y (K-u • J)
  have r := contact_compare hg hb h y (K+u • J)
  rw [show K-(K-u • J)=u • J by abel,real_inner_smul_right] at l
  rw [show K-(K+u • J)=-(u • J) by abel,inner_neg_right,real_inner_smul_right] at r
  change envelope β (physicalF Γ β) K -
    envelope β (physicalF Γ β) (K-u • probeMark hb w)
      ≤ u*inner ℝ Y (probeMark hb w) at l
  change envelope β (physicalF Γ β) K -
    envelope β (physicalF Γ β) (K+u • probeMark hb w)
      ≤ -(u*inner ℝ Y (probeMark hb w)) at r
  rw [probe_pair hb] at l r
  unfold markedProbeSecantLo markedProbeSecantHi
  exact ⟨(div_le_iff₀ hu).2 (by simpa only [mul_comm] using l),
    (le_div_iff₀ hu).2 (by linarith)⟩

/-- The finite-volume, normalized marked Gibbs law obeys a common
signed-secant bracket uniformly over frequencies. Step sizes may depend
arbitrarily on the frequency. The secants use genuine limits at both
signs, not derivatives of an annealed or continuum surrogate. -/
theorem original_marked_signed_secant_tails (hg : 0 ≤ Γ) (hb : 0 < β)
    (K : Kern) (u : ℝ → ℝ) (hu : ∀ w, 0 < u w) {ε : ℝ} (he : 0 < ε) :
    (∀ (w t : ℝ), Tendsto (fun n => physicalPressure n Γ β (K+t • probeMark hb w)) atTop
      (𝓝 (envelope β (physicalF Γ β) (K+t • probeMark hb w)))) ∧
    ∃ (δ C : ℝ) (B : ∀ n, Set (Sample n)), 0 < δ ∧ 0 < C ∧ SmallEvent disorder B ∧
      ∀ᶠ n in atTop, ∀ g ∉ B n, (tiltedPathLaw Γ β K g).real
        {p | ∃ w : ℝ, oscProbe β (crossQ β p p) w ≤ markedProbeSecantLo Γ hb K w (u w)-ε ∨
          markedProbeSecantHi Γ hb K w (u w)+ε ≤ oscProbe β (crossQ β p p) w}
        ≤ C * Real.exp (-(n*δ)) := by
  have h := physicalF_exact hg hb
  refine ⟨fun _ _ => marked_pressure_limit hg hb h _,?_⟩
  obtain ⟨δ,C,B,v,b,q,z⟩ := marked_tube hg hb h K ε he
  refine ⟨δ,C,B,v,b,q,?_⟩
  filter_upwards [z] with n hn g j
  have := tilted_prob hg hb K g
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hn g j)
  rintro p ⟨w,hw⟩ Y y
  have e : oscProbe β (crossQ β p p) w = oscProbe β (Qblock β p) w := by
    rw [← finite_probe hb,← probe_pair hb,real_inner_comm]
  rw [e] at hw
  have q := abs_le.mp (probe_change hb (Qblock β p) Y w)
  obtain ⟨l,r⟩ := optimizer_between_marked_probe_secants hg hb y w (hu w)
  rcases hw with hw | hw
  · linarith [q.1]
  · linarith [q.2]

end SK
end
end
#print axioms SK.original_marked_signed_probe_interval
#print axioms SK.optimizer_between_marked_probe_secants
#print axioms SK.original_marked_signed_secant_tails
