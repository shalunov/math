module
public import SKCloneSameEnsembleHandoff
public import SKCloneBridgeStepWeights

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {α : Measure ↥Band} [IsProbabilityMeasure α] {β s q : ℝ}

private theorem clone_bridge_weighted_mass_from_late_step
    (A w : ℕ→ℝ) (n d : ℕ) (hd : d≤n) (hA : Monotone A) (hA1 : A n≤1)
    (hw : Monotone w) (hw0 : ∀ i,0≤w i) (hw1 : w d≤1) :
    w d*(1-A d)≤(1-A n)+∑ i∈range n,(A (i+1)-A i)*w i := by
  have htel : (∑ i∈Ico d n,(A (i+1)-A i))=A n-A d := by
    rw [Finset.sum_Ico_eq_sub _ hd,Finset.sum_range_sub,Finset.sum_range_sub]
    ring
  have hTail : w d*(1-A d)≤(1-A n)+∑ i∈Ico d n,(A (i+1)-A i)*w i := by
    calc
      w d*(1-A d) = w d*(1-A n)+w d*(∑ i∈Ico d n,(A (i+1)-A i)) := by rw [htel]; ring
      _ ≤ (1-A n)+∑ i∈Ico d n,(A (i+1)-A i)*w i := by
        rw [Finset.mul_sum]
        apply add_le_add (mul_le_of_le_one_left (sub_nonneg.mpr hA1) hw1)
        exact sum_le_sum (fun i hi=>by
          rw [mul_comm (w d)]
          exact mul_le_mul_of_nonneg_left (hw (mem_Ico.mp hi).1)
            (sub_nonneg.mpr (hA (Nat.le_succ i))))
  apply hTail.trans (add_le_add_right _ _)
  apply sum_le_sum_of_subset_of_nonneg (fun i hi=>mem_range.mpr (mem_Ico.mp hi).2)
  exact fun i _ _=>mul_nonneg (sub_nonneg.mpr (hA (Nat.le_succ i))) (hw0 i)

theorem clone_physical_bridge_slab_monotone (α : Measure ↥Band) [IsProbabilityMeasure α]
    (k : ℕ) : Monotone (slabMass α k) := by
  intro i j hij
  simp only [slabMass,Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z hz=>
    hz.trans_le (level_mono k (Nat.succ_le_succ hij)))

/-- The variance comes from the actual ordinary-time grid between the
selected split and selected support top, including q=1. -/
theorem clone_original_bridge_grid_variance_limit (hs : s∈Icc (0:ℝ) 1)
    (hq : q∈Icc (0:ℝ) 1) (hsq : s<q) :
    Tendsto (fun k=>((clockIndex k q-clockIndex k s:ℕ):ℝ)*(width β k)^2)
      atTop (𝓝 (β^2*(q-s))) := by
  have e (k : ℕ) := (clone_original_floor_mesh_closed hs hq hsq.le k).1
  have e' (k : ℕ) :
      ((clockIndex k q-clockIndex k s:ℕ):ℝ)*(width β k)^2 =
      β^2*(level k (clockIndex k q)-level k (clockIndex k s)) := by
    rw [Nat.cast_sub (e k),clone_original_unit_grid_width_variance β k 0]
    unfold level
    rw [Nat.cast_zero,Nat.cast_one]
    ring
  simp_rw [e']
  exact (((tracks_floor (r:=fun _=>q) (fun _=>hq) tendsto_const_nhds).2).sub
    ((tracks_floor (r:=fun _=>s) (fun _=>hs) tendsto_const_nhds).2)).const_mul (β^2)

def clonePhysicalBridgeGridSlope (α : Measure ↥Band) (s q : ℝ) (k : ℕ) :=
  let a := clockIndex k s
  let b := clockIndex k q
  let n := b-a-1
  let A := fun i=>slabMass α k (a+i)
  (1-A n)+∑ i∈range n,(A (i+1)-A i)*((i:ℝ)+1)/((n:ℝ)+1)

/-- A genuine top atom or genuine support near the top both give ONE
strict, uniform positive bridge slope on the literal meshes. At the
terminal cell the coefficient is exactly 1−A(n), not a right limit. -/
theorem clone_original_bridge_grid_uniform_positive (hs : s∈Icc (0:ℝ) 1)
    {z : ↥Band} (hZ : z∈α.support) (hq : z.val∈Icc (0:ℝ) 1) (hGap : s<z.val) :
    ∃ ε>0,∀ᶠ k in atTop, clockIndex k s<clockIndex k z.val ∧
      ε≤clonePhysicalBridgeGridSlope α s z.val k := by
  let q := z.val
  let c := (2*s+q)/3
  let t := (s+2*q)/3
  have hsc : s<c := by dsimp [c]; linarith only [hGap]
  have hct : c<t := by dsimp [c,t]; linarith only [hGap]
  have htq : t<q := by dsimp [t]; linarith only [hGap]
  have hc : c∈Icc (0:ℝ) 1 := ⟨hs.1.trans hsc.le,(hct.le.trans htq.le).trans hq.2⟩
  let E : Set ↥Band := {v | t<v.val}
  have hE : IsOpen E := isOpen_lt continuous_const continuous_subtype_val
  have hEpos : 0<α E := (Measure.mem_support_iff_forall z).mp hZ E (hE.mem_nhds htq)
  let m := α.real E
  have hm : 0<m := ENNReal.toReal_pos hEpos.ne' (measure_ne_top _ _)
  let δ := (c-s)/2
  have hδ : 0<δ := half_pos (sub_pos.mpr hsc)
  refine ⟨δ*m,mul_pos hδ hm,?_⟩
  let a := fun k=>clockIndex k s
  let b := fun k=>clockIndex k q
  let h := fun k=>clockIndex k c
  have hA := (tracks_floor (r:=fun _=>s) (fun _=>hs) tendsto_const_nhds).2
  have hB := (tracks_floor (r:=fun _=>q) (fun _=>hq) tendsto_const_nhds).2
  have hC := (tracks_floor (r:=fun _=>c) (fun _=>hc) tendsto_const_nhds).2
  have hh (k : ℕ) : level k (h k+1)=level k (h k)+1/((k:ℝ)+1) := by
    unfold level
    rw [Nat.cast_succ,add_div]
  have hR : Tendsto (fun k=>level k (h k+1)) atTop (𝓝 c) := by
    simp_rw [hh]
    simpa only [add_zero] using hC.add tendsto_one_div_add_atTop_nhds_zero_nat
  have eD := (hC.sub hA).eventually (lt_mem_nhds (show δ<c-s from half_lt_self (sub_pos.mpr hsc)))
  have eB := (hB.sub hC).eventually (lt_mem_nhds (sub_pos.mpr (hct.trans htq)))
  have eR := hR.eventually (gt_mem_nhds hct)
  filter_upwards [eD,eB,eR] with k hk hkB hkR
  have ll : a k≤h k := (clone_original_floor_mesh_closed hs hc hsc.le k).1
  have hhB : h k<b k := by
    by_contra! hn
    have ee := level_mono k hn
    linarith only [ee,hkB]
  have hbcap : b k≤k+1 := (left_index k hq).1
  let n := b k-a k-1
  let d := h k-a k
  let A := fun i=>slabMass α k (a k+i)
  let w := fun i : ℕ=>((i:ℝ)+1)/((n:ℝ)+1)
  have hDn : d≤n := by unfold d n; omega
  have hMon : Monotone A := fun i j hij=>clone_physical_bridge_slab_monotone α k (Nat.add_le_add_left hij _)
  have hWa : Monotone w := fun i j hij=>div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hij) (by positivity)
  have hW0 (i : ℕ) : 0≤w i := by unfold w; positivity
  have hW1 : w d≤1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ hDn)
  have hn : n+1≤k+1 := by unfold n; omega
  have hv : δ≤w d := by
    calc
      δ ≤ level k (h k)-level k (a k) := hk.le
      _ = (d:ℝ)/((k:ℝ)+1) := by unfold level d; rw [Nat.cast_sub ll,sub_div]
      _ ≤ (d:ℝ)/((n:ℝ)+1) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (by exact_mod_cast hn)
      _ ≤ w d := div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hMass : m≤1-A d := by
    have u : a k+d=h k := by unfold d; omega
    change α.real E≤1-slabMass α k (a k+d)
    rw [u,slabMass]
    have he : MeasurableSet {v : ↥Band | v.val<level k (h k+1)} :=
      measurableSet_lt measurable_subtype_coe measurable_const
    rw [← probReal_compl_eq_one_sub he]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
      (fun v hv=>not_lt.mpr (hkR.le.trans hv.le)))
  refine ⟨ll.trans_lt hhB,?_⟩
  have h1 := clone_bridge_weighted_mass_from_late_step A w n d hDn hMon (slab_unit (α:=α) k (a k+n)).2
    hWa hW0 hW1
  have h2 := mul_le_mul hv hMass hm.le (hW0 d)
  have h3 := h2.trans h1
  change δ*m≤(1-A n)+∑ i∈range n,(A (i+1)-A i)*((i:ℝ)+1)/((n:ℝ)+1)
  simpa only [w,mul_div_assoc] using h3

end SK
end
end
#print axioms SK.clone_physical_bridge_slab_monotone
#print axioms SK.clone_original_bridge_grid_variance_limit
#print axioms SK.clone_original_bridge_grid_uniform_positive
