module
public import SKR102RingZeroBias
public import SKR102OrderedLeftRecovery

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t χ : ℝ} {D Y : Kern}

theorem r102_int_fract_Icc (x : ℝ) : Int.fract x ∈ Icc (0:ℝ) 1 :=
  ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩

theorem r102_circle_fract_left {c : ℝ → ℝ} (hc : Function.Periodic c β) (x y : ℝ) :
    r102CircleDyad β c (Int.fract x,y) = r102CircleDyad β c (x,y) := by
  unfold r102CircleDyad Int.fract
  rw [show β*(x-↑⌊x⌋-y)=β*(x-y)-(⌊x⌋:ℝ)*β by ring,hc.sub_int_mul_eq ⌊x⌋]

theorem r102_circle_fract_right {c : ℝ → ℝ} (hc : Function.Periodic c β) (x y : ℝ) :
    r102CircleDyad β c (x,Int.fract y) = r102CircleDyad β c (x,y) := by
  unfold r102CircleDyad Int.fract
  rw [show β*(x-(y-↑⌊y⌋))=β*(x-y)-((-⌊y⌋:ℤ):ℝ)*β by push_cast; ring,
    hc.sub_int_mul_eq (-⌊y⌋)]

theorem r102_ordered_compare_extend {c k : ℝ → ℝ}
    (pc : Function.Periodic c β) (pk : Function.Periodic k β)
    (h : ∀ x z, x ∈ Icc (0:ℝ) 1 → z ∈ Icc (0:ℝ) 1 →
      r102CircleDyad β c (x,z)-r102CircleDyad β k (x,z) ≤
        β^2*∫ v, r102CircleDyad β k (x,v.1)*
          (r102CircleDyad β c v-t^2*r102CircleDyad β k v)*
          r102CircleDyad β c (v.2,z) ∂clock2) :
    R102OrderedCircleComparison β t c k := by
  intro y
  have h0 := h (Int.fract y.1) (Int.fract y.2) (r102_int_fract_Icc _) (r102_int_fract_Icc _)
  simp_rw [r102_circle_fract_left pc,r102_circle_fract_left pk,
    r102_circle_fract_right pc,r102_circle_fract_right pk] at h0
  exact h0

theorem r102_mark_field_identification (β t : ℝ) (Y : Kern) :
    r102OrdinaryMark β ((t^2) • Y) = ringField β t Y := by
  unfold r102OrdinaryMark ringField circleScale
  rw [smul_smul]
  congr 1
  ring

theorem r102_mark_field_identification_one (β : ℝ) (Y : Kern) :
    r102OrdinaryMark β Y = ringField β 1 Y := by
  simpa only [one_pow,one_smul] using r102_mark_field_identification β 1 Y

/-- Exact R102 ordered comparison obtained from genuine fixed-circle
current transfer and identification of both candidate ring covariances. -/
theorem r102_ordered_compare_of_actual_ring (hg : 0 < Γ) (hb : 0 < β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {c k : ℝ → ℝ} (pc : Function.Periodic c β) (pk : Function.Periodic k β)
    (ec : Function.Even c) (ek : Function.Even k) (nonneg : ∀ x, 0 ≤ k x)
    (ord : ∀ x, k x ≤ c x)
    (hD : r102CircleDyad β c =ᵐ[clock2] D) (hY : r102CircleDyad β k =ᵐ[clock2] Y)
    (base : ∀ y : ℝ × ℝ, y.1 ∈ Icc (0:ℝ) 1 → y.2 ∈ Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β 1 D) y = r102CircleDyad β c y)
    (nextRing : ∀ y : ℝ × ℝ, y.1 ∈ Icc (0:ℝ) 1 → y.2 ∈ Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β t Y) y = r102CircleDyad β k y)
    (hFin : R102FiniteComparator Γ β 0 (ringField β 1 D) (ringField β t Y)) :
    R102OrderedCircleComparison β t c k := by
  rw [← r102_mark_field_identification_one] at base hFin
  rw [← r102_mark_field_identification] at nextRing hFin
  let S : Kern := (t^2) • Y
  let W : (ℝ × ℝ) → ℝ := fun u => r102CircleDyad β c u-t^2*r102CircleDyad β k u
  have hw (u : ℝ × ℝ) : 0 ≤ W u := by
    have ht : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 2
    have a := mul_le_of_le_one_left (nonneg (β*(u.1-u.2))) ht
    exact sub_nonneg.mpr (a.trans (ord _))
  have diff : (fun u => max 0 (D u-S u)) =ᵐ[clock2] W := by
    filter_upwards [hD,hY,Lp.coeFn_smul (t^2) Y] with u a b s
    change S u = t^2*Y u at s
    rw [s,← a,← b,show r102CircleDyad β c u-t^2*r102CircleDyad β k u=W u from rfl,
      max_eq_right (hw u)]
  have e (u : ℝ × ℝ) : W u.swap=W u := by
    unfold W r102CircleDyad
    dsimp only [Prod.swap]
    rw [show β*(u.2-u.1)=-(β*(u.1-u.2)) by ring,ec _,ek _]
  have ds := (Measure.measurePreserving_swap (μ:=clock) (ν:=clock)).quasiMeasurePreserving.ae_eq_comp diff
  have sy : ∀ᵐ u ∂clock2, max 0 (D u-S u) = max 0 (D u.swap-S u.swap) := by
    filter_upwards [diff,ds] with u a d
    change max 0 (D u.swap-S u.swap)=W u.swap at d
    rw [a,d,e]
  apply r102_ordered_compare_extend pc pk
  intro x z hx hz
  have q := r102_ordinary_mixed_closed_circle hg hb 0 D S hFin sy hx hz
  rw [r102_ring_zero_bias_connected hg hb _ hx hz,base _ hx hz,nextRing _ hx hz] at q
  refine q.trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_clock,diff] with v hv hd
  change max 0 (D v-S v)=W v at hd
  rw [r102_ring_zero_bias_connected hg hb _ hv.2 hz,nextRing _ hx hv.1,base _ hv.2 hz,hd]

/-- Genuine smaller-amplitude optimizer recovery now needs only the
actual ring identifications; the displayed R102 ordered comparison is
derived, not a separate assumption. Still no claim that ordinary SK
actually satisfies the recovery premise. -/
def R102LeftActualRingRealization (Γ β : ℝ) (D : Kern) (c : ℝ → ℝ) : Prop :=
  ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ (Y : Kern) (k : ℝ → ℝ),
    Y ∈ ampCenters Γ β t ∧ Measurable k ∧ Function.Periodic k β ∧ Function.Even k ∧
      (∀ x, 0 ≤ k x) ∧ (∀ x, k x ≤ c x) ∧ (r102CircleDyad β k =ᵐ[clock2] Y) ∧
      (∀ y : ℝ × ℝ, y.1 ∈ Icc (0:ℝ) 1 → y.2 ∈ Icc (0:ℝ) 1 →
        r102RingCov Γ β (ringField β t Y) y = r102CircleDyad β k y) ∧
      R102FiniteComparator Γ β 0 (ringField β 1 D) (ringField β t Y)

theorem r102_left_quadratic_of_actual_ring (hg : 0 < Γ) (hb : 0 < β)
    (hχ0 : 0 ≤ χ) (hχ : χ < 1) {c : ℝ → ℝ} (hc : Measurable c)
    (pc : Function.Periodic c β) (ec : Function.Even c)
    (cap : ∀ x, c x ≤ 1) (mass : (∫ v in 0..β, c v) ≤ χ)
    (hD : r102CircleDyad β c =ᵐ[clock2] D)
    (base : ∀ y : ℝ × ℝ, y.1 ∈ Icc (0:ℝ) 1 → y.2 ∈ Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β 1 D) y = r102CircleDyad β c y)
    (realized : R102LeftActualRingRealization Γ β D c) :
    ActualLeftFieldQuadratic Γ β D := by
  apply actual_left_field_quadratic_of_r102_recovery hb hχ0 hχ hc pc cap mass hD
  have p : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  refine (realized.and_eventually (p.and eventually_mem_nhdsWithin)).mono ?_
  rintro t ⟨⟨Y,k,hY,hk,pk,ek,hn,ho,eq,H,hF⟩,h0,h1⟩
  change t<1 at h1
  exact ⟨Y,k,hY,hk,hn,ho,
    r102_ordered_compare_of_actual_ring hg hb h0.le h1.le pc pk ec ek hn ho hD eq base H hF,eq⟩

end SK
end
end
#print axioms SK.r102_int_fract_Icc
#print axioms SK.r102_circle_fract_left
#print axioms SK.r102_circle_fract_right
#print axioms SK.r102_ordered_compare_extend
#print axioms SK.r102_mark_field_identification
#print axioms SK.r102_mark_field_identification_one
#print axioms SK.r102_ordered_compare_of_actual_ring
#print axioms SK.r102_left_quadratic_of_actual_ring
