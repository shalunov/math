module
public import SKContactTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}
variable {z : GridSpace β} {f : ℝ × ℝ → ℝ} {K : Kern}

variable {F : Kern → ℝ}

theorem tube_ball (hg : 0 ≤ Γ) (hz : GridGood Γ hb z) {D : Kern}
    (rep : unitProfile Γ hb z =ᵐ[clock2] D)
    {m : ℕ} {r : ℝ} (hr : 0 < r) (hm : 8*(Γ*widthD β m)<r)
    (hn : 0 < n) (p : History n) (h : valid β 0 p.count p.tape)
    (e : observeGrid β p ∈ tubeGrid hb z m r)
    (c : p ∉ excessive β m n (Γ*widthD β m+r)) : p ∈ onNet β r {D} n := by
  refine ⟨D,Finset.mem_singleton_self _,?_⟩
  let U := D-Qblock β p
  have i := (Lp.memLp U).integrable_mul (Lp.memLp U)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply]
  refine (integral_mono_ae i (integrable_const ((9*r)^2)) ?_).trans_eq (by simp)
  filter_upwards [ae_clock,rep,(cross_mem β p p).coeFn_toLp,Lp.coeFn_sub D (Qblock β p)]
    with y hy a b u
  change U y * U y ≤ _
  change U y = D y-Qblock β p y at u
  rw [u,Qblock,Rblock,b,← a,← sq,← sq_abs,abs_sub_comm]
  have g := tube_uniform hg hz hn p h e c (clock_duration hb hy.1) (clock_duration hb hy.2)
  exact pow_le_pow_left₀ (abs_nonneg _) (g.trans (by linarith)) 2

theorem along_zero (hg : 0 ≤ Γ) (hb : 0 < β) (l : Tendsto (fun j => gridLaw hg hb (N j)) atTop (𝓝 μ))
    (s : Set (GridSpace β)) (ho : IsOpen s)
    (ht : Tendsto (fun j => (annealed (N j) Γ β).real (observeGrid β ⁻¹' s)) atTop (𝓝 0)) :
    (μ : Measure _) s = 0 := by
  have a : Tendsto (fun j => (gridLaw hg hb (N j) : Measure _) s) atTop (𝓝 0) := by
    have t := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at t
    refine t.congr' (Eventually.of_forall fun k => ?_)
    have := annealed_prob hg hb.le (N k)
    dsimp only
    rw [grid_push hg hb _ ho.measurableSet]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  exact nonpos_iff_eq_zero.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto l ho).trans_eq a.liminf_eq)

def deficit (Γ β : ℝ) (D : Kern) (n : ℕ) :=
  physicalPressure n Γ β 0 - contactValue β (correctedPressure n Γ β 1) 0 D

theorem realized_touch (hN : Tendsto N atTop atTop)
    (l : Tendsto (fun j => gridLaw hg hb (N j)) atTop (𝓝 μ)) :
    ∀ᵐ z ∂(μ : Measure _), ∃ D : Kern, unitProfile Γ hb z =ᵐ[clock2] D ∧
      Tendsto (fun j => deficit Γ β D (N j)) atTop (𝓝 0) := by
  have hl : GridLimit hg hb μ := ⟨N,hN,l⟩
  filter_upwards [grid_good hl,supported_grid μ] with z hz hs
  let D := (profile_mem hg hz).toLp _
  have rep : unitProfile Γ hb z =ᵐ[clock2] D := (profile_mem hg hz).coeFn_toLp.symm
  refine ⟨D,rep,tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩⟩
  · filter_upwards [hN.eventually (eventually_gt_atTop 0)] with j hj
    exact hx.trans_le (sub_nonneg.mpr (physical_contact_lower hj hg hb 0 D))
  by_contra v
  have u : ∃ᶠ j in atTop, ¬ deficit Γ β D (N j) < x := not_eventually.mp v
  obtain ⟨φ,hφ,a⟩ := extraction_of_frequently_atTop u
  have ht := hN.comp hφ.tendsto_atTop
  have c : Continuous (fun r : ℝ => β^2/4*(9*r)^2) := by fun_prop
  have t := (c.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))).tendsto
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0)] at t
  obtain ⟨r,hr,he⟩ := (Eventually.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin)
    (t.eventually (gt_mem_nhds (by positivity : 0 < x/5)))).exists
  have g := cost_decay hg hb ht D (by positivity : 0 < x/5) he.le
    (Eventually.of_forall (fun j => (by linarith : 4*(x/5)<x).trans_le (not_lt.mp (a j))))
  have q := ((widthD_limit β).const_mul Γ).const_mul 8
  rw [mul_zero,mul_zero] at q
  obtain ⟨m,hm⟩ := (q.eventually (gt_mem_nhds hr)).exists
  have w : z ∈ tubeGrid hb z m r := Set.mem_iInter₂.mpr fun i j => by
    simp only [Set.mem_ofPred_eq,sub_self,abs_zero];exact hr
  apply hs _ (tubeGrid_open hb z m r) w
  apply along_zero hg hb (l.comp hφ.tendsto_atTop) _ (tubeGrid_open hb z m r)
  have b := ((excessive_small hg hb m hr).comp ht).add g
  rw [zero_add] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hn
  let k := N (φ j)
  have := annealed_prob hg hb.le k
  refine le_trans ?_ (measureReal_union_le (excessive β m k (Γ*widthD β m+r)) (onNet β r {D} k))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [annealed_valid hg hb k] with p hp
  intro f
  exact or_iff_not_imp_left.mpr fun j' => tube_ball hg hz rep hr hm hn p hp f j'


theorem grid_contact (h : CorrectedLimit Γ β F) (l : GridLimit hg hb μ) :
    ∀ᵐ z ∂(μ : Measure _), ∃ D : Kern, unitProfile Γ hb z =ᵐ[clock2] D ∧
      contactValue β F 0 D = envelope β F 0 ∧
      HasFDerivAt F (InnerProductSpace.toDual ℝ Kern D) (shiftedMark (β^2/4) 0 D) := by
  obtain ⟨N,hN,u⟩ := l.subsequence
  filter_upwards [realized_touch hN u] with z hz
  obtain ⟨D,p,q⟩ := hz
  have a := ((marked_pressure_limit hg hb h 0).sub (pass_contact h 0 D)).comp hN
  have e := (sub_eq_zero.mp (tendsto_nhds_unique a q)).symm
  exact ⟨D,p,e,contact_derivative hg hb h e⟩

theorem zero_attained (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) :
    ∃ D : Kern, IsGreatest (Set.range (contactValue β F 0)) (contactValue β F 0 D) ∧
      HasFDerivAt F (InnerProductSpace.toDual ℝ Kern D) (shiftedMark (β^2/4) 0 D) := by
  obtain ⟨ρ,l,_⟩ := grid_compact hg hb id tendsto_id
  obtain ⟨_,D,_,e,d⟩ := (grid_contact h l).exists
  refine ⟨D,⟨⟨D,rfl⟩,?_⟩,d⟩
  rintro _ ⟨Y,rfl⟩
  rw [e]
  exact le_ciSup (contact_bdd hg hb h 0) Y

theorem physical_contact_law (hg : 0 ≤ Γ) (hb : 0 < β)
    (hN : Tendsto N atTop atTop) (pos : ∀ k, 0 < N k) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (GridSpace β)) (f : GridSpace β → SpectrumP)
      (hf : Measurable (fun z => (f z : Measure ℝ))),
      StrictMono φ ∧ Tendsto (fun k => gridLaw hg hb (N (φ k))) atTop (𝓝 μ) ∧
      (∀ᵐ z ∂(μ : Measure _), FoldedLaw β (profile Γ hb z) (f z : Measure ℝ) ∧
        ∃ D : Kern, unitProfile Γ hb z =ᵐ[clock2] D ∧
          Tendsto (fun j => deficit Γ β D (N (φ j))) atTop (𝓝 0)) ∧
      SpectralLimit β (meanProfile Γ hb μ) (mixture (μ : Measure _) f hf.aemeasurable) ∧
      Tendsto (fun k => meanSpectrum (pos (φ k)) Γ hb) atTop
        (𝓝 (mixture (μ : Measure _) f hf.aemeasurable)) ∧
      wardMass (mixture (μ : Measure _) f hf.aemeasurable) ≤ ENNReal.ofReal (4*Γ^2) := by
  obtain ⟨φ,ρ,f,hf,p,l,a,b,d⟩ := physical_subsequence hg hb hN pos
  exact ⟨φ,ρ,f,hf,p,l,a.and (realized_touch (hN.comp p.tendsto_atTop) l),b,d,
    mean_ward_limit (N := N ∘ φ) (fun k => pos (φ k)) d⟩

-- REPORTS
end SK
end
end
#check SK.tube_ball
#print axioms SK.tube_ball
#check SK.along_zero
#print axioms SK.along_zero
#check SK.realized_touch
#print axioms SK.realized_touch
#check SK.grid_contact
#print axioms SK.grid_contact
#check SK.zero_attained
#print axioms SK.zero_attained
#check SK.physical_contact_law
#print axioms SK.physical_contact_law
