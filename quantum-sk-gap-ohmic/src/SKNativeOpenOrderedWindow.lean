module
public import SKNativeOpenOrderedCells

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked SKCold.Current
open scoped ENNReal Classical
namespace SKCold

def orderedWindowPair (μ : Measure PathP) (T : ℝ) (K : ColdIterBath) (s t : ℝ) : ℝ :=
  freeResponse μ T K.val (fun y=>signP y s*signP y t)

theorem orderedWindowPair_swap (μ : Measure PathP) (T : ℝ) (K : ColdIterBath) (s t : ℝ) :
    orderedWindowPair μ T K s t=orderedWindowPair μ T K t s := by
  unfold orderedWindowPair
  simp only [mul_comm]

theorem orderedWindowPair_left_meas {μ : Measure PathP} [IsProbabilityMeasure μ]
    (T : ℝ) (K : ColdIterBath) (s : ℝ) :
    Measurable (orderedWindowPair μ T K s) :=
  freePairResponse_meas (μ:=μ) T s K.property.1

theorem orderedWindowPair_right_meas {μ : Measure PathP} [IsProbabilityMeasure μ]
    (T : ℝ) (K : ColdIterBath) (t : ℝ) :
    Measurable (fun s=>orderedWindowPair μ T K s t) := by
  simp_rw [orderedWindowPair_swap μ T K _ t]
  exact orderedWindowPair_left_meas T K t

theorem orderedWindowPair_abs_le_one {μ : Measure PathP} [IsProbabilityMeasure μ]
    (T : ℝ) (K : ColdIterBath) (s t : ℝ) : |orderedWindowPair μ T K s t|≤1 :=
  freePairResponse_abs_le_one T s t K.property.1 K.property.2

theorem orderedWindowPair_nonneg {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ T s t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ColdIterBath)
    (hK : ∀ u,0≤K.val u) (hs : s∈Icc (-T) T) (ht : t∈Icc (-T) T) :
    0≤orderedWindowPair μ T K s t :=
  physicalFreeWindow_pair_nonneg μ prior hΓ hs ht K.property.1 zero_le_one K.property.2 hK

def nativeWindowBilinear (T : ℝ) (D A B : ℝ→ℝ) : ℝ :=
  (∫ q : ℝ×ℝ,D (q.1-q.2)*(A q.1*B q.2) ∂((freeTime T).prod (freeTime T)))/2

private theorem bilinearWindow_ae_mem (T : ℝ) :
    ∀ᵐ q : ℝ×ℝ ∂((freeTime T).prod (freeTime T)),q.1∈Icc (-T) T ∧ q.2∈Icc (-T) T := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=-T) (b:=T))] with u hu
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=-T) (b:=T))] with v hv
  exact ⟨hu,hv⟩

theorem nativeWindowBilinear_limit (T : ℝ) {D : ℝ→ℝ} {L : ℝ}
    (hD : Measurable D) (hDb : ∀ u,|D u|≤L)
    {a b : ℕ→ℝ→ℝ} {A B : ℝ→ℝ}
    (hA : ∀ n,Measurable (a n)) (hB : ∀ n,Measurable (b n))
    (ha : ∀ n u,|a n u|≤1) (hb : ∀ n u,|b n u|≤1)
    (hAL : ∀ u∈Icc (-T) T,Tendsto (fun n=>a n u) atTop (𝓝 (A u)))
    (hBL : ∀ u∈Icc (-T) T,Tendsto (fun n=>b n u) atTop (𝓝 (B u))) :
    Tendsto (fun n=>nativeWindowBilinear T D (a n) (b n)) atTop (𝓝 (nativeWindowBilinear T D A B)) := by
  unfold nativeWindowBilinear
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence (bound:=fun _=>L)
    (fun n=>((hD.comp (measurable_fst.sub measurable_snd)).mul
      (((hA n).comp measurable_fst).mul ((hB n).comp measurable_snd))).aestronglyMeasurable)
    (integrable_const _) (fun n=>Eventually.of_forall fun q=>?_) ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg (D (q.1-q.2)))
      (mul_le_one₀ (ha n q.1) (abs_nonneg (b n q.2)) (hb n q.2))).trans (hDb (q.1-q.2))
  · filter_upwards [bilinearWindow_ae_mem T] with q hq
    exact tendsto_const_nhds.mul ((hAL q.1 hq.1).mul (hBL q.2 hq.2))

theorem nativeAlias_open_left_meas {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (T : ℝ) (K : ColdIterBath) (m : ℕ) (s : ℝ) :
    Measurable (aliasGibbsPair μ β T K.val m s) := by
  change Measurable (fun t=>aliasGibbsPair μ β T K.val m s t)
  simp_rw [nativeOpenCellPair_repr prior hΓ hβ T K m]
  exact (Measurable.of_discrete (f:=nativeOpenCellPair Γ β T K m (circleCellTag β m s))).comp
    (circleCellTag_meas β m)

theorem nativeAlias_open_right_meas {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (T : ℝ) (K : ColdIterBath) (m : ℕ) (t : ℝ) :
    Measurable (fun s=>aliasGibbsPair μ β T K.val m s t) := by
  simp_rw [nativeOpenCellPair_repr prior hΓ hβ T K m]
  exact (Measurable.of_discrete (f:=fun i=>nativeOpenCellPair Γ β T K m i (circleCellTag β m t))).comp
    (circleCellTag_meas β m)

theorem nativeAlias_open_cap {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (T : ℝ) (K : ColdIterBath) (m : ℕ) (s t : ℝ) :
    |aliasGibbsPair μ β T K.val m s t|≤1 := by
  rw [nativeOpenCellPair_repr prior hΓ hβ T K m]
  exact nativeGraphPair_abs_le_one _ _ _ _ _

/-- Exact original bounded-window old×new continuum inequality. The two
terms contain the two physical half-strength source orientations, so the
claim is valid for non-even baths as well. -/
theorem physical_ordered_window_current {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ T s t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    (hs : s∈Icc (-T) T) (ht : t∈Icc (-T) T)
    (K J : ColdIterBath) (hn : ∀ x,0≤K.val x) (hKJ : ∀ x,K.val x≤J.val x) :
    let D := fun t=>J.val t-K.val t
    let A := orderedWindowPair μ T K s
    let B := fun u=>orderedWindowPair μ T J u t
    orderedWindowPair μ T J s t-orderedWindowPair μ T K s t≤
      nativeWindowBilinear T D A B+nativeWindowBilinear T D B A := by
  intro D A B
  let β := 2*(T+1)
  have hβ : 0<β := by dsimp [β]; linarith [hs.1,hs.2]
  have hT : T<β/2 := by dsimp [β]; linarith
  let a (m : ℕ) := aliasGibbsPair μ β T K.val m s
  let b (m : ℕ) := fun u=>aliasGibbsPair μ β T J.val m u t
  have hD : Measurable D := J.property.1.sub K.property.1
  have hDb (u : ℝ) : |D u|≤2 := (abs_sub _ _).trans (by linarith [K.property.2 u,J.property.2 u])
  have haMe := nativeAlias_open_left_meas prior hΓ hβ T K
  have hbMe := nativeAlias_open_right_meas prior hΓ hβ T J
  have haC (m : ℕ) (u : ℝ) : |a m u|≤1 := nativeAlias_open_cap prior hΓ hβ T K m s u
  have hbC (m : ℕ) (u : ℝ) : |b m u|≤1 := nativeAlias_open_cap prior hΓ hβ T J m u t
  have ha (u : ℝ) (hu : u∈Icc (-T) T) : Tendsto (fun m=>a m u) atTop (𝓝 (A u)) :=
    aliasGibbsPair_open_limit (μ:=μ) hβ hT hs hu K.property.1 K.property.2
  have hb (u : ℝ) (hu : u∈Icc (-T) T) : Tendsto (fun m=>b m u) atTop (𝓝 (B u)) :=
    aliasGibbsPair_open_limit (μ:=μ) hβ hT hu ht J.property.1 J.property.2
  have hL := (hb s hs).sub (ha t ht)
  have ha' (m : ℕ) := haMe m s
  have hb' (m : ℕ) := hbMe m t
  have hR := (nativeWindowBilinear_limit T hD hDb ha' hb' haC hbC ha hb).add
    (nativeWindowBilinear_limit T hD hDb hb' ha' hbC haC hb ha)
  apply le_of_tendsto_of_tendsto' hL hR
  intro m
  have h := nativeOpenCellPair_ordered_integral (T:=T) hΓ hβ K J hn hKJ m
    (circleCellTag β m s) (circleCellTag β m t)
  simp only [a,b,nativeOpenCellPair_repr prior hΓ hβ T,nativeWindowBilinear]
  exact h

end SKCold
end
#print axioms SKCold.nativeWindowBilinear_limit
#print axioms SKCold.physical_ordered_window_current
