module
public import SKLeftFloor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem left_pair (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    {M : ℝ} (s : ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ Y ∈ ampCenters Γ β t, ‖Y-D‖ ≤ M*|t-1|)
    (u : UpperProbes hg hb D) :
    Tendsto (pairMoment Γ β 1) atTop (𝓝 0) ∧
    Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖D‖^2)) := by
  have m := moment_sandwich u (left_moment_floor hg hb d l s)
  refine ⟨tendsto_order.mpr ⟨fun a ha =>
    Eventually.of_forall fun n => ha.trans_le (pair_nonnegative ..),fun b hb' => ?_⟩,m⟩
  filter_upwards [left_difference hg hb d l s (‖D‖^2-b/2) (by linarith),
    m.eventually (gt_mem_nhds (show ‖D‖^2 < ‖D‖^2+b/2 by linarith))] with n x y
  linarith

theorem left_physical (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    {M : ℝ} (s : ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ Y ∈ ampCenters Γ β t, ‖Y-D‖ ≤ M*|t-1|)
    (p : ProbeContacts hb (physicalF Γ β) D) :
    Tendsto (pairMoment Γ β 1) atTop (𝓝 0) ∧
    Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖D‖^2)) ∧

    PhysicalCenter hg hb D ∧ Tendsto (meanSquareBlock Γ β D) atTop (𝓝 0) ∧
    ∃ c ν, FixedLag hg hb c ∧ NormalLag β c ∧
      (fun y : ℝ × ℝ => c |β*y.1-β*y.2|) =ᵐ[clock2] D ∧ SpectralLimit β c ν ∧
      c 0 = 1 ∧ c β = 1 ∧ (∀ t ∈ Icc 0 β, c (β-t) = c t) ∧
      (∀ t ∈ Icc 0 β, (c t : ℂ) = ∫ x, Micro.kms β t x ∂(ν : Measure ℝ)) ∧
      (Integrable (fun x => x^2) (ν : Measure ℝ) ∧ (∫ x, x^2 ∂(ν : Measure ℝ)) ≤ 4*Γ^2) ∧
      (∀ t ∈ Icc 0 β, Tendsto (fun n => ∫ g : Sample n, (∫ p, (Q p 0 t-c t)^2
        ∂gibbsLoops (energy g) Γ β) ∂disorder n) atTop (𝓝 0)) ∧
      ∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ pos : ∀ k, 0 < N k,
        (∀ t ∈ Icc 0 β, NearReal (fun k => bondLaw (N k))
          (fun k J => thermalLag β (bondSpectrum (pos k) Γ β J) t) (c t)) ∧
        WeakInProb (fun k => bondLaw (N k)) (fun k => bondSpectrum (pos k) Γ β) ν ∧
        Tendsto (fun k => meanSpectrum (pos k) Γ hb) atTop (𝓝 ν) := by
  have f := physicalF_exact hg hb
  have u := probe_passage hg hb (probe_suppression hg (contact_secants hg f p))
  have a := left_pair hg hb d l s u
  exact ⟨a.1,a.2,pressure_to_response hg f p (left_moment_floor hg hb d l s)⟩

theorem cap_inequality (hg : 0 ≤ Γ) (hb : 0 < β)
    (U : ∀ w : ℝ, 0 < w → ∀ Y, PhysicalCap Γ hb (physicalF Γ β) w Y →
      oscProbe β Y w ≤ oscProbe β D w) : SecantUpper Γ hb D := by
  intro w hw δ hd
  have h := physicalF_exact hg hb
  obtain ⟨X,a⟩ := probe_cap_exists hg hb h w
  have k := U w hw X a
  obtain ⟨u,Y,_,l,e⟩ := a.2.2.2
  have q : Tendsto (fun j => inner ℝ (Y j) (probeMark hb w)) atTop
      (𝓝 (inner ℝ X (probeMark hb w))) := l.inner tendsto_const_nhds
  rw [probe_pair] at q
  obtain ⟨j,hj⟩ := (q.eventually (gt_mem_nhds (k.trans_lt (lt_add_of_pos_right _ hd)))).exists
  obtain ⟨p,z,_⟩ := e j
  have b := contact_compare hg hb h z 0
  rw [sub_zero,real_inner_smul_right] at b
  have t := (marked_pressure_limit hg hb h (u j • probeMark hb w)).sub
    (marked_pressure_limit hg hb h 0)
  exact ⟨u j,p,(t.eventually (gt_mem_nhds
    (b.trans_lt (mul_lt_mul_of_pos_left hj p)))).mono fun _ v => v.le⟩

theorem left_cap_physical (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    {M : ℝ} (s : ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ Y ∈ ampCenters Γ β t, ‖Y-D‖ ≤ M*|t-1|)
    (U : ∀ w : ℝ, 0 < w → ∀ Y, PhysicalCap Γ hb (physicalF Γ β) w Y →
      oscProbe β Y w ≤ oscProbe β D w) :
    Tendsto (pairMoment Γ β 1) atTop (𝓝 0) ∧
    Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖D‖^2)) ∧

    PhysicalCenter hg hb D ∧ Tendsto (meanSquareBlock Γ β D) atTop (𝓝 0) ∧
    ∃ c ν, FixedLag hg hb c ∧ NormalLag β c ∧
      (fun y : ℝ × ℝ => c |β*y.1-β*y.2|) =ᵐ[clock2] D ∧ SpectralLimit β c ν ∧
      c 0 = 1 ∧ c β = 1 ∧ (∀ t ∈ Icc 0 β, c (β-t) = c t) ∧
      (∀ t ∈ Icc 0 β, (c t : ℂ) = ∫ x, Micro.kms β t x ∂(ν : Measure ℝ)) ∧
      (Integrable (fun x => x^2) (ν : Measure ℝ) ∧ (∫ x, x^2 ∂(ν : Measure ℝ)) ≤ 4*Γ^2) ∧
      (∀ t ∈ Icc 0 β, Tendsto (fun n => ∫ g : Sample n, (∫ p, (Q p 0 t-c t)^2
        ∂gibbsLoops (energy g) Γ β) ∂disorder n) atTop (𝓝 0)) ∧
      ∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ pos : ∀ k, 0 < N k,
        (∀ t ∈ Icc 0 β, NearReal (fun k => bondLaw (N k))
          (fun k J => thermalLag β (bondSpectrum (pos k) Γ β J) t) (c t)) ∧
        WeakInProb (fun k => bondLaw (N k)) (fun k => bondSpectrum (pos k) Γ β) ν ∧
        Tendsto (fun k => meanSpectrum (pos k) Γ hb) atTop (𝓝 ν) := by
  have q := cap_inequality hg hb U
  have a := left_pair hg hb d l s (probe_passage hg hb (probe_suppression hg q))
  have c := pressure_selects hg q a.2
  exact ⟨a.1,a.2,c,strong_center c,unmarked_response hg q a.2⟩

-- REPORTS
end SK
end
end
#check SK.left_pair
#print axioms SK.left_pair
#check SK.left_physical
#print axioms SK.left_physical
#check SK.cap_inequality
#print axioms SK.cap_inequality
#check SK.left_cap_physical
#print axioms SK.left_cap_physical
