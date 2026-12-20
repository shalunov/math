module
public import SKR102OrderedGraphPlug
public import SKR102ActualOrderedContinuation
public import SKCurrentOrderedNormalized
public import SKActualQuadraticResponse

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

section
open RandomCurrent

theorem r102_finite_R_zero_eq_G (Γ β : ℝ) (J : Kern) {k : ℕ} (E : R102Backbone k) (x z : Fin (k+1)) :
    r102FiniteR Γ β 0 J E x z = r102FiniteG Γ J E x z := by
  have e : r102IsingBias β 0 k = fun _ => 0 := by funext i; simp [r102IsingBias]
  unfold r102FiniteR r102FiniteG biasedConnected
  rw [e,r102_ising_magnetization_zero (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ J E) x,
    zero_mul,sub_zero]

variable {Γ β χ t : ℝ} {J L D : Kern}

/-- Exact application of any verified normalized ordered-current theorem
to the real pin graph. Nonnegative couplings and genuine ordering come
from the continuum mark a.e.; the common free backbone is unchanged. -/
theorem r102_actual_ordered_finite (hg : 0 < Γ) (hb : 0 < β)
    (hL : ∀ᵐ u ∂clock2, 0 ≤ L u) (hJL : ∀ᵐ u ∂clock2, L u ≤ J u)
    (current : R102NormalizedOrderedCurrent) :
    R102FiniteComparator Γ β 0 J L := by
  have hJ : ∀ᵐ u ∂clock2, 0 ≤ J u := by
    filter_upwards [hL,hJL] with u a b
    exact a.trans b
  apply r102_comparator_of_graph_bound hg hb le_rfl hJ hL
  intro k u l hs
  dsimp only
  intro x z
  let E := r102BackboneEdges β k u u l
  let s := r102IsingLeft E
  let r := r102IsingRight E
  let Ll := r102IsingCoupling Γ L E
  let Jj := r102IsingCoupling Γ J E
  have hu : u ∈ r102GridPinSet k := r102_sort_grid_mem k (by rw [hs]; exact List.mem_cons_self)
  have hl : ∀ b ∈ l, b ∈ r102GridPinSet k := fun b hm => r102_sort_grid_mem k
    (by rw [hs]; exact List.mem_cons_of_mem u hm)
  have ho : (u::l).Pairwise (· < ·) := by rw [← hs]; exact r102_sorted_grid_strict k
  have hp := r102_backbone_duration_pos hb k hu hu hl ho
  have nl : ∀ e, 0 ≤ Ll e := r102_actual_ising_coupling_nonneg hg hL E hp
  have nj : ∀ e, 0 ≤ Jj e := r102_actual_ising_coupling_nonneg hg hJ E hp
  let Δ : R102BondLabels E → ℝ := fun e => Jj e-Ll e
  have hd (e : R102BondLabels E) : 0 ≤ Δ e := sub_nonneg.mpr (r102_ising_coupling_mono hJL E e)
  have eq : Ll+Δ=Jj := by funext e; change Ll e+(Jj e-Ll e)=Jj e; ring
  have g (x z : Fin (k+1)) : r102FiniteG Γ L E x z = currentMoment s r Ll (pairSource x z) :=
    r102_weighted_zero_eq_current s r nl x z
  have f (x z : Fin (k+1)) : r102FiniteR Γ β 0 J E x z = currentMoment s r Jj (pairSource x z) := by
    rw [r102_finite_R_zero_eq_G]
    exact r102_weighted_zero_eq_current s r nj x z
  have b := current s r Ll Δ nl hd x z
  rw [eq] at b
  change r102FiniteR Γ β 0 J E x z-r102FiniteG Γ L E x z ≤
    ∑ e : R102BondLabels E, max 0 (Δ e) *
      (r102FiniteG Γ L E x (s e)*r102FiniteR Γ β 0 J E (r e) z +
       r102FiniteG Γ L E x (r e)*r102FiniteR Γ β 0 J E (s e) z)
  simpa only [← g,← f,max_eq_right (hd _)] using b

theorem r102_realized_ordered_marks {c k : ℝ → ℝ} {Y : Kern}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (nonneg : ∀ x, 0 ≤ k x) (order : ∀ x, k x ≤ c x)
    (hD : r102CircleDyad β c =ᵐ[clock2] D) (hY : r102CircleDyad β k =ᵐ[clock2] Y) :
    (∀ᵐ u ∂clock2, 0 ≤ ringField β t Y u) ∧
      (∀ᵐ u ∂clock2, ringField β t Y u ≤ ringField β 1 D u) := by
  rw [← r102_mark_field_identification,← r102_mark_field_identification_one]
  let S : Kern := (t^2) • Y
  have ht : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 2
  have hC : 0 ≤ β^2/2 := by positivity
  have eq : ∀ᵐ u ∂clock2, r102OrdinaryMark β S u =
      (β^2/2)*(t^2*r102CircleDyad β k u) ∧ r102OrdinaryMark β D u=(β^2/2)*r102CircleDyad β c u := by
    filter_upwards [hD,hY,Lp.coeFn_smul (t^2) Y,Lp.coeFn_smul (β^2/2) S,
      Lp.coeFn_smul (β^2/2) D] with u a b s c d
    change S u = t^2*Y u at s
    change r102OrdinaryMark β S u = (β^2/2)*S u at c
    change r102OrdinaryMark β D u = (β^2/2)*D u at d
    exact ⟨by rw [c,s,← b],by rw [d,← a]⟩
  refine ⟨eq.mono (fun u h => ?_),eq.mono (fun u h => ?_)⟩
  · rw [h.1]
    exact mul_nonneg hC (mul_nonneg (sq_nonneg _) (nonneg _))
  · rw [h.1,h.2]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (nonneg _) ht).trans (order _)) hC

/-- No separate current-comparison recovery is requested here. The only
model-specific ordered continuation input is the genuine nearby optimizer
and its true, ordered periodic ring identification. -/
def R102LeftActualRingGeometry (Γ β : ℝ) (c : ℝ → ℝ) : Prop :=
  ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ (Y : Kern) (k : ℝ → ℝ),
    Y ∈ ampCenters Γ β t ∧ Measurable k ∧ Function.Periodic k β ∧ Function.Even k ∧
      (∀ x, 0 ≤ k x) ∧ (∀ x, k x ≤ c x) ∧ (r102CircleDyad β k =ᵐ[clock2] Y) ∧
      (∀ y : ℝ × ℝ, y.1 ∈ Icc (0:ℝ) 1 → y.2 ∈ Icc (0:ℝ) 1 →
        r102RingCov Γ β (ringField β t Y) y = r102CircleDyad β k y)

theorem r102_actual_left_modulus_of_ordered_current (hg : 0 < Γ) (hb : 0 < β)
    (hχ0 : 0 ≤ χ) (hχ : χ < 1) {c : ℝ → ℝ} (hc : Measurable c)
    (pc : Function.Periodic c β) (ec : Function.Even c)
    (cap : ∀ x, c x ≤ 1) (mass : (∫ v in 0..β, c v) ≤ χ)
    (hD : r102CircleDyad β c =ᵐ[clock2] D)
    (base : ∀ y : ℝ × ℝ, y.1 ∈ Icc (0:ℝ) 1 → y.2 ∈ Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β 1 D) y = r102CircleDyad β c y)
    (current : R102NormalizedOrderedCurrent)
    (realized : R102LeftActualRingGeometry Γ β c) :
    ActualLeftFieldQuadratic Γ β D := by
  apply r102_left_quadratic_of_actual_ring hg hb hχ0 hχ hc pc ec cap mass hD base
  have p : ∀ᶠ s in 𝓝[<] (1:ℝ), 0 < s := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  refine (realized.and_eventually (p.and eventually_mem_nhdsWithin)).mono ?_
  rintro s ⟨⟨Y,k,hY,hk,pk,ek,hn,ho,e,H⟩,hs,hs1⟩
  change s<1 at hs1
  have a := r102_realized_ordered_marks hs.le hs1.le hn ho hD e
  exact ⟨Y,k,hY,hk,pk,ek,hn,ho,e,H,r102_actual_ordered_finite hg hb a.1 a.2 current⟩

end

theorem r102_exact_ordered_current : R102NormalizedOrderedCurrent :=
  fun s r L D hL hD x z => RandomCurrent.ordered_original_zerofield_comparison s r (L:=L) (D:=D) hL hD x z

variable {Γ β χ : ℝ} {D : Kern}

/-- Full-β original marked-response left-field modulus: the pin mesh,
positive labeled ordered current comparison, continuum comparison,
clock normalization and the secant rate are verified. The only extra
model-specific input is genuine smaller-amplitude ordered ring selection. -/
theorem r102_actual_left_modulus_of_realized_ordered_branch (hg : 0 < Γ) (hb : 0 < β)
    (hχ0 : 0 ≤ χ) (hχ : χ < 1) {c : ℝ → ℝ} (hc : Measurable c)
    (pc : Function.Periodic c β) (ec : Function.Even c)
    (cap : ∀ x, c x ≤ 1) (mass : (∫ v in 0..β, c v) ≤ χ)
    (hD : r102CircleDyad β c =ᵐ[clock2] D)
    (base : ∀ y : ℝ × ℝ, y.1 ∈ Icc (0:ℝ) 1 → y.2 ∈ Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β 1 D) y = r102CircleDyad β c y)
    (realized : R102LeftActualRingGeometry Γ β c) :
    ActualLeftFieldQuadratic Γ β D :=
  r102_actual_left_modulus_of_ordered_current hg hb hχ0 hχ hc pc ec cap mass hD base
    r102_exact_ordered_current realized

/-- Original thermodynamic-first fixed-beta local law, once the genuine
ordered ring optimizers, a tested base contact, and direct directional probe
dominance are available. The finite current and left-modulus proof is no
longer an extra premise. -/
theorem r102_original_fixed_beta_law_of_ordered_ring_selection
    (hg : 0 < Γ) (hb : 0 < β) {γ : ℝ} (hγ : γ ∈ Ioo (1/4:ℝ) (1/2))
    (hχ0 : 0 ≤ χ) (hχ : χ < 1) {c : ℝ → ℝ} (hc : Measurable c)
    (pc : Function.Periodic c β) (ec : Function.Even c)
    (cap : ∀ x, c x ≤ 1) (mass : (∫ v in 0..β, c v) ≤ χ)
    (hD : r102CircleDyad β c =ᵐ[clock2] D)
    (base : ∀ y : ℝ × ℝ, y.1 ∈ Icc (0:ℝ) 1 → y.2 ∈ Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β 1 D) y = r102CircleDyad β c y)
    (realized : R102LeftActualRingGeometry Γ β c)
    (tested : ∃ w : ℝ, 0 < w ∧ PhysicalCap Γ hb (physicalF Γ β) w D ∧
      (matchedRowTest Γ β γ D ∨ harmonicRowTest Γ γ hb w D))
    (probes : ActualProbeCapDominance Γ hb D) :
    ringState Γ β 1 D ∧ ExactFixedBetaPhysicalLaw hg.le hb D :=
  original_physical_of_one_tested_base_cap hg.le hb hγ tested
    (r102_actual_left_modulus_of_realized_ordered_branch hg hb hχ0 hχ hc pc ec cap mass hD base realized)
    probes

end SK
end
end
#print axioms SK.r102_exact_ordered_current
#print axioms SK.r102_actual_left_modulus_of_realized_ordered_branch
#print axioms SK.r102_original_fixed_beta_law_of_ordered_ring_selection
