module
public import WeightedGraphMeasure15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal CompactlySupported
namespace EAC.ResultI.Weighted15

/-- Uniform eventual smallness at some fixed width follows from joint diagonal
vanishing; one may then choose compactly supported tests independently of the
smoothing index. -/
theorem tube_eventual_small (q:ℕ→ℕ→ℝ≥0∞)
    (van:∀m:ℕ→ℕ,Tendsto m atTop atTop→Tendsto (fun j=>q (m j) j) atTop (𝓝 0))
    (η:ℝ≥0∞) (pos:0<η):∃j,∀i≥j,q i j<η:=by
  by_contra! bad
  choose m ge bad using bad
  have lim:=van m (tendsto_atTop_mono (fun j=>ge j) tendsto_id)
  have h:∀ᶠ j in atTop,q (m j) j<η:=lim.eventually (gt_mem_nhds pos)
  obtain ⟨j,hj⟩:=h.exists
  exact (not_lt_of_ge (bad j)) hj

variable {X:Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Every compact piece of the exceptional locus receives zero mass in
the common actual Radon limit. Does not assume cut-nullness in the limit. -/
theorem vague_zero_compact (U:Ultrafilter ℕ) (late:(U:Filter ℕ)≤atTop) (μ:ℕ→Measure X)
    [∀i,IsFiniteMeasureOnCompacts (μ i)] (ν:Measure X) [IsFiniteMeasureOnCompacts ν]
    (lim:∀f:C_c(X,ℝ),Tendsto (fun i=>∫x,f x ∂μ i) U (𝓝 (∫x,f x ∂ν)))
    (F:X→ℝ) (cont:Continuous F)
    (van:∀K:Set X,IsCompact K→∀m:ℕ→ℕ,Tendsto m atTop atTop→
      Tendsto (fun j=>μ (m j) (K∩{x|F x≤1/((j:ℝ)+1)})) atTop (𝓝 0))
    (Z:Set X) (kc:IsCompact Z) (cut:∀x∈Z,F x≤0):ν Z=0:=by
  obtain ⟨K,kK,_,Zi,_⟩:=exists_compact_closed_between kc isOpen_univ (subset_univ Z)
  let width:=fun j:ℕ=>1/((j:ℝ)+1)
  let T:=fun j=>K∩{x|F x≤width j}
  have tc (j):IsCompact (T j):=kK.inter_right (isClosed_le cont continuous_const)
  by_contra nz
  have vr:0<ν.real Z:=ENNReal.toReal_pos nz (kc.measure_lt_top.ne)
  let η:=ν.real Z/2
  have ep:0<η:=half_pos vr
  obtain ⟨j,small⟩:=tube_eventual_small (fun i j=>μ i (T j)) (van K kK) (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr ep)
  let O:=interior K∩{x|F x<width j}
  have oo:IsOpen O:=isOpen_interior.inter (isOpen_lt cont continuous_const)
  have zo:Z⊆O:=fun x hx=>⟨Zi hx,(cut x hx).trans_lt (by dsimp [width];positivity)⟩
  have ot:O⊆T j:=fun x hx=>⟨interior_subset hx.1,(show F x<width j from hx.2).le⟩
  obtain ⟨g,one,ts,sub,unit⟩:=exists_continuousMap_one_of_isCompact_subset_isOpen kc oo zo
  let g':C_c(X,ℝ):=⟨g,hasCompactSupport_def.mpr ts⟩
  have low:ν.real Z≤∫x,g' x ∂ν:=by
    rw [←integral_indicator_one kc.measurableSet]
    apply integral_mono ((continuousOn_const.integrableOn_compact kc).integrable_indicator kc.measurableSet) g'.integrable
    intro x;by_cases hz:x∈Z
    · rw [indicator_of_mem hz];change (1:ℝ)≤g x;rw [one hz];rfl
    · simp [hz,(unit x).1,g']
  have bound (i:ℕ) (hij : j ≤ i):(∫x,g' x ∂μ i)≤η:=by
    have le:(∫x,g' x ∂μ i)≤(μ i).real (T j):=by
      rw [←integral_indicator_one (tc j).measurableSet]
      apply integral_mono g'.integrable ((continuousOn_const.integrableOn_compact (tc j)).integrable_indicator (tc j).measurableSet)
      intro x;by_cases inT:x∈T j
      · rw [indicator_of_mem inT];change g x≤(1:ℝ);exact (unit x).2
      · have zero:g x=0:=image_eq_zero_of_notMem_tsupport fun hx=>inT (ot (sub hx))
        simp [inT,g',zero]
    apply le.trans
    change (μ i (T j)).toReal≤η
    simpa only [ENNReal.toReal_ofReal ep.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (small i hij).le
  have upper:(∫x,g' x ∂ν)≤η:=le_of_tendsto (lim g') (late ((eventually_ge_atTop j).mono (fun i hi=>bound i hi)))
  dsimp [η] at upper;linarith
end EAC.ResultI.Weighted15
end
