module

public import SKOriginalCountingMixtureLaw
public import SKOriginalExactCircleMatching
public import SKOriginalPoissonFiniteCut

@[expose] public section


-- SOURCE SEGMENT SKOriginalClockSpinOnActualCells


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

/-- Genuine open cell in the physical calendar. Endpoints have zero
Lebesgue mass; the right-hand value is specified separately by PathP. -/
def actualOpenClockCell {n : ℕ} (d : Fin (n+1)→ℝ) (i : Fin (n+1)) : Set ℝ :=
  Ioo (ringCellStart d i) (ringCellStart d i+d i)

private theorem physicalClockJumpCount_of_cell_index {n : ℕ} (d : Fin n→ℝ) (t : ℝ)
    (i : Fin (n+1)) (h : ∀ j : Fin n, d j≤t ↔ j.val < i.val) :
    physicalClockJumpCount d t=i.val := by
  unfold physicalClockJumpCount
  simp_rw [h]
  rw [Finset.sum_fin_eq_sum_range]
  have hi : i.val≤n := Nat.lt_succ_iff.mp i.isLt
  calc
    _ = ∑ j∈Finset.range n, if j < i.val then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [Finset.mem_range.mp hj]
    _ = ∑ j∈(Finset.range n).filter (fun j=>j < i.val),(1:ℕ) := by
      rw [Finset.sum_filter]
    _ = _ := by
      have hF : (Finset.range n).filter (fun j=>j < i.val)=Finset.range i.val := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_range]
        omega
      rw [hF]
      simp

/-- The original right-continuous path's spin is exactly the spin
used in the Hamiltonian's interval kernel, on every genuine open cell. -/
theorem physicalAbsoluteClockPath_on_actual_cell {n : ℕ} {β : ℝ} {d : Fin n→ℝ}
    (hd : d∈strictAbsoluteCalendar n β) (s : Bool) (i : Fin (n+1)) {t : ℝ}
    (ht : t∈actualOpenClockCell (absoluteCalendarGaps n β d) i) :
    Marked.bitP (physicalAbsoluteClockPath s d) t=spinAfter s i := by
  let g := absoluteCalendarGaps n β d
  have hm := ((strictAbsoluteCalendar_iff n β d).mp hd).2.monotone
  have hleft (j : Fin (n+1)) (hL : ringCellStart g j<t) (k : Fin n)
      (hk : k.val < j.val) : d k<t := by
    revert hL hk
    refine Fin.cases (motive:=fun j=>ringCellStart g j<t→k.val < j.val→d k<t)
      (fun _ hh=>False.elim ?_) (fun l hL hk=>?_) j
    · have h : k.val<0 := hh
      omega
    · have h : d l<t := by
        rwa [show ringCellStart g l.succ=d l from absoluteCalendarGaps_start_at_jump n β d l] at hL
      exact (hm (show k≤l from Nat.lt_succ_iff.mp hk)).trans_lt h
  have hright (j : Fin (n+1)) (hR : t<ringCellStart g j+g j) (k : Fin n)
      (hk : j.val≤k.val) : t<d k := by
    revert hR hk
    refine Fin.lastCases (motive:=fun j=>t<ringCellStart g j+g j→j.val≤k.val→t<d k)
      (fun _ hh=>False.elim ?_) (fun l hR hk=>?_) j
    · have h : n≤k.val := hh
      exact Nat.not_le_of_lt k.isLt h
    · rw [←ringCellStart_succ_eq_next,
        show ringCellStart g l.succ=d l from absoluteCalendarGaps_start_at_jump n β d l] at hR
      exact hR.trans_le (hm (show l≤k from hk))
  have hcount : physicalClockJumpCount d t=i.val := by
    apply physicalClockJumpCount_of_cell_index
    intro j
    constructor
    · intro h
      by_contra hj
      exact (not_lt_of_ge h) (hright i ht.2 j (le_of_not_gt hj))
    · exact fun hj=>(hleft i ht.1 j hj).le
  rw [physicalAbsoluteClockPath_bit,physicalClockSpinAt,hcount]

#print axioms physicalAbsoluteClockPath_on_actual_cell

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKActualClockCellMeasurePartition


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

/-- Partition the finite physical time window itself, not a discrete
mesh. Adjacent cells have just one shared endpoint; the real Lebesgue
clock gives it exactly zero mass. -/
theorem actualClockCell_measure_partition_Ioc {n : ℕ} (d : Fin (n+1)→ℝ)
    (hd : ∀ i,0≤d i) :
    (volume : Measure ℝ).restrict (Ioc 0 (∑ i,d i)) =
      ∑ i,(volume : Measure ℝ).restrict (Ioc (ringCellStart d i) (ringCellStart d i+d i)) := by
  induction n with
  | zero =>
    have hzero : ringCellStart d 0=0 := (actualRootedPeriodicClock d 0).start
    simp [hzero]
  | succ n hn =>
    let u : Fin (n+1)→ℝ := Fin.init d
    let t := d (Fin.last (n+1))
    let b := ∑ i,u i
    have hu (i : Fin (n+1)) : 0≤u i := hd i.castSucc
    have ht : 0≤t := hd (Fin.last (n+1))
    have hb : 0≤b := Finset.sum_nonneg (fun i _=>hu i)
    have htotal : (∑ i,d i)=b+t := Fin.sum_univ_castSucc d
    have hu' : @Fin.snoc (n+1) (fun _=>ℝ) u t=d := Fin.snoc_init_self (q:=d)
    have hprefix (i : Fin (n+1)) : ringCellStart d i.castSucc=ringCellStart u i := by
      conv_lhs => rw [←hu']
      exact ringCellStart_snoc_prefix u t i
    have hlast : ringCellStart d (Fin.last (n+1))=b := by
      rw [←hu']
      exact ringCellStart_snoc_last u t
    have hdis : Disjoint (Ioc (0:ℝ) b) (Ioc b (b+t)) := by
      rw [Set.disjoint_left]
      exact fun x hx hy=>not_lt_of_ge hx.2 hy.1
    have hU : (Ioc (0:ℝ) b)∪(Ioc b (b+t))=Ioc 0 (b+t) :=
      Set.Ioc_union_Ioc_eq_Ioc hb (le_add_of_nonneg_right ht)
    rw [htotal,←hU,Measure.restrict_union hdis measurableSet_Ioc,Fin.sum_univ_castSucc]
    rw [hn u hu,hlast]
    simp_rw [hprefix]
    rfl

theorem actualClockCell_measure_partition {n : ℕ} (d : Fin (n+1)→ℝ) (hd : ∀ i,0≤d i) :
    (volume : Measure ℝ).restrict (Icc 0 (∑ i,d i)) =
      ∑ i,(volume : Measure ℝ).restrict (actualOpenClockCell d i) := by
  rw [←restrict_Ioc_eq_restrict_Icc,actualClockCell_measure_partition_Ioc d hd]
  simp only [actualOpenClockCell,restrict_Ioo_eq_restrict_Ioc]

#print axioms actualClockCell_measure_partition

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalContinuousClockAction


noncomputable section
open Set Filter MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

/-- The same continuous ½-pair action as the marked manuscript's bare
interior interaction, on the physically uncentered clock [0,β]. -/
def originalUncenteredSpinAction (β : ℝ) (K : ℝ→ℝ) (y : Marked.PathP) : ℝ :=
  (∫ w,Marked.signP y w.1*K (w.2-w.1)*Marked.signP y w.2
    ∂((volume.restrict (Icc 0 β)).prod (volume.restrict (Icc 0 β))))/2

theorem physical_spin_sign_product_eq_source (s q : Bool) :
    physicalSpinSign s*physicalSpinSign q=Marked.sg s*Marked.sg q := by
  cases s <;> cases q <;> norm_num [physicalSpinSign,Marked.sg]

private theorem original_pair_bound_integrable {K : ℝ→ℝ} (hK : Measurable K)
    {B : ℝ} (hB : ∀ t,|K t|≤B) (y : Marked.PathP) {ρ ν : Measure ℝ}
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] :
    Integrable (fun w : ℝ×ℝ => Marked.signP y w.1*K (w.2-w.1)*Marked.signP y w.2) (ρ.prod ν) := by
  have hM : Measurable (fun w : ℝ×ℝ => Marked.signP y w.1*K (w.2-w.1)*Marked.signP y w.2) :=
    (((Marked.signMeasP y).comp measurable_fst).mul (hK.comp (measurable_snd.sub measurable_fst))).mul
      ((Marked.signMeasP y).comp measurable_snd)
  apply (integrable_const B).mono' hM.aestronglyMeasurable
  exact ae_of_all _ fun w=>by simpa only [Real.norm_eq_abs,abs_mul,Marked.signUnitP,one_mul,mul_one] using hB (w.2-w.1)

private theorem original_kernel_bound_integrable {K : ℝ→ℝ} (hK : Measurable K)
    {B : ℝ} (hB : ∀ t,|K t|≤B) {ρ ν : Measure ℝ}
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] :
    Integrable (fun w : ℝ×ℝ => K (w.2-w.1)) (ρ.prod ν) := by
  apply (integrable_const B).mono'
    ((hK.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable)
  exact ae_of_all _ fun w=>by
    change ‖K (w.2-w.1)‖≤B
    rw [Real.norm_eq_abs]
    exact hB _

private theorem interval_pair_translate (K : ℝ→ℝ) (a b t r : ℝ) :
    (∫ x in a..a+t,∫ y in b..b+r,K (y-x)) =
      ∫ u in 0..t,∫ v in 0..r,K (b+v-(a+u)) := by
  calc
    _ = ∫ u in 0..t,∫ y in b..b+r,K (y-(a+u)) := by
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left (f:=fun x=>∫ y in b..b+r,K (y-x))
          (a:=0) (b:=t) a).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u _
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left (f:=fun y=>K (y-(a+u)))
          (a:=0) (b:=r) b).symm

private theorem original_pair_cell_kernel_integral {n : ℕ} (d : Fin (n+1)→ℝ)
    (hd : ∀ i,0<d i) {K : ℝ→ℝ} (hK : Measurable K)
    {B : ℝ} (hB : ∀ t,|K t|≤B) (i j : Fin (n+1)) :
    (∫ w, K (w.2-w.1) ∂((volume.restrict (actualOpenClockCell d i)).prod
      (volume.restrict (actualOpenClockCell d j))))=commonRingCellBlock K d i j := by
  let a := ringCellStart d i
  let b := ringCellStart d j
  let ν (v : Fin (n+1)) := (volume : Measure ℝ).restrict (actualOpenClockCell d v)
  let (v : Fin (n+1)) : IsFiniteMeasure (ν v) := by
    apply isFiniteMeasure_restrict.mpr
    rw [actualOpenClockCell,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  change (∫ w,K (w.2-w.1) ∂(ν i).prod (ν j))=_
  rw [integral_prod _ (original_kernel_bound_integrable hK hB)]
  change (∫ x in Ioo a (a+d i),∫ y in Ioo b (b+d j),K (y-x))=_
  simp_rw [restrict_Ioo_eq_restrict_Ioc]
  have hai : a≤a+d i := le_add_of_nonneg_right (hd i).le
  have hbj : b≤b+d j := le_add_of_nonneg_right (hd j).le
  simp_rw [←intervalIntegral.integral_of_le hai,←intervalIntegral.integral_of_le hbj]
  rw [interval_pair_translate]
  by_cases h : i=j
  · subst j
    rw [commonRingCellBlock,if_pos rfl]
    have he (u v : ℝ) : b+v-(a+u)=v-u := by change a+v-(a+u)=v-u; ring
    simp_rw [he]
  · rw [commonRingCellBlock,if_neg h]

/-- No discretization is needed here: the actual finite collection of
physical cell blocks exactly sums to the same continuously integrated
spin–bath action on the genuinely constructed path. -/
theorem original_calendar_action_eq_continuous {n : ℕ} {β : ℝ}
    (g : Fin (n+1)→ℝ) (hP : ∀ i,0<g i) (hg : (∑ i,g i)=β)
    (p : Fin (n+1)→Bool) (y : Marked.PathP)
    (hy : ∀ i u,u∈actualOpenClockCell g i → Marked.bitP y u=p i)
    {K : ℝ→ℝ} (hK : Measurable K) {B : ℝ} (hB : ∀ t,|K t|≤B) :
    commonPhysicalSpinCalendarAction K g p=originalUncenteredSpinAction β K y := by
  let M (i : Fin (n+1)) := (volume : Measure ℝ).restrict (actualOpenClockCell g i)
  let F (w : ℝ×ℝ) := Marked.signP y w.1*K (w.2-w.1)*Marked.signP y w.2
  let (i : Fin (n+1)) : IsFiniteMeasure (M i) := by
    apply isFiniteMeasure_restrict.mpr
    rw [actualOpenClockCell,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hM : (volume : Measure ℝ).restrict (Icc 0 β)=∑ i,M i := by
    rw [←hg]
    exact actualClockCell_measure_partition g (fun i=>(hP i).le)
  have hPair (i j : Fin (n+1)) :
      (∫ w,F w ∂(M i).prod (M j)) =
        physicalSpinSign (p i)*physicalSpinSign (p j)*
          commonRingCellBlock K g i j := by
    have hm : MeasurableSet (actualOpenClockCell g i ×ˢ actualOpenClockCell g j) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    have he : ∀ᵐ w ∂(M i).prod (M j),
        w.1∈actualOpenClockCell g i ∧ w.2∈actualOpenClockCell g j :=
      (Measure.ae_prod_mem_iff_ae_ae_mem hm).mpr (by
        filter_upwards [ae_restrict_mem (μ:=volume)
          (measurableSet_Ioo (a:=ringCellStart g i) (b:=ringCellStart g i+g i))] with u hu
        filter_upwards [ae_restrict_mem (μ:=volume)
          (measurableSet_Ioo (a:=ringCellStart g j) (b:=ringCellStart g j+g j))] with v hv
        exact ⟨hu,hv⟩)
    have hE : F =ᵐ[(M i).prod (M j)]
        (fun w=> (physicalSpinSign (p i)*physicalSpinSign (p j))*K (w.2-w.1)) := by
      filter_upwards [he] with w hw
      have hi := hy i w.1 hw.1
      have hj := hy j w.2 hw.2
      unfold F
      change Marked.sg (Marked.bitP y w.1)*K (w.2-w.1)*Marked.sg (Marked.bitP y w.2)=_
      rw [hi,hj,physical_spin_sign_product_eq_source]
      ring
    rw [integral_congr_ae hE,integral_const_mul,original_pair_cell_kernel_integral g hP hK hB i j]
  change (∑ i,∑ j,physicalSpinSign (p i)*physicalSpinSign (p j)*
    commonRingCellBlock K g i j)/2 = (∫ w,F w ∂((volume.restrict (Icc 0 β)).prod
      (volume.restrict (Icc 0 β))))/2
  rw [hM,←Measure.sum_fintype M,Measure.prod_sum,Measure.sum_fintype]
  rw [integral_finsetSum_measure (fun (w : Fin (n+1)×Fin (n+1)) _=>
    original_pair_bound_integrable hK hB y)]
  congr 1
  rw [←Fintype.sum_prod_type']
  apply Finset.sum_congr rfl
  intro w _
  exact (hPair w.1 w.2).symm

/-- The absolute flip calendar is one instance of the preceding
physical partition theorem. Extra non-flip readout cuts are also
valid instances when their spins agree on the smaller cells. -/
theorem original_absolute_clock_action_eq_continuous {n : ℕ} {β : ℝ} (hβ : 0<β)
    {d : Fin n→ℝ} (hd : d∈strictAbsoluteCalendar n β) (s : Bool)
    {K : ℝ→ℝ} (hK : Measurable K) {B : ℝ} (hB : ∀ t,|K t|≤B) :
    commonPhysicalSpinCalendarAction K (absoluteCalendarGaps n β d) (fun i=>spinAfter s i) =
      originalUncenteredSpinAction β K (physicalAbsoluteClockPath s d) :=
  original_calendar_action_eq_continuous _ (absoluteCalendarGaps_pos n hβ hd)
    (absoluteCalendarGaps_total n β d) _ _
    (fun i _ hu=>physicalAbsoluteClockPath_on_actual_cell hd s i hu) hK hB

#print axioms original_calendar_action_eq_continuous
#print axioms original_absolute_clock_action_eq_continuous

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalGluedClockCellStarts


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

/-- Joining two chronological slabs preserves all left starts, before
the retained measurement mark. -/
theorem actual_twoSlab_ring_start_left (d e : ℕ→ℝ) (n m : ℕ) (i : Fin (n+1)) :
    ringCellStart (fun j : Fin (n+1+m+1)=>twoSlabLengths d e n j) (i.castAdd (m+1)) =
      ringCellStart (fun j : Fin (n+1)=>d j) i := by
  rw [ringCellStart_prefix,ringCellStart_prefix]
  change (∑ k∈range i.val,if h:k<n+1+m+1 then twoSlabLengths d e n k else 0) =
    ∑ k∈range i.val,if h:k<n+1 then d k else 0
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k<n+1 := (Finset.mem_range.mp hk).trans i.isLt
  have hkm : k<n+1+m+1 := by omega
  rw [dif_pos hkm,dif_pos hk',twoSlabLengths,if_pos (Nat.lt_succ_iff.mp hk')]

/-- The measurement mark introduces no elapsed-time reset: all right
cell starts carry the whole left slab's elapsed time. -/
theorem actual_twoSlab_ring_start_right (d e : ℕ→ℝ) (n m : ℕ) (i : Fin (m+1)) :
    ringCellStart (fun j : Fin (n+1+m+1)=>twoSlabLengths d e n j) (i.natAdd (n+1)) =
      orderedClockSum d n+ringCellStart (fun j : Fin (m+1)=>e j) i := by
  rw [ringCellStart_prefix,ringCellStart_prefix]
  unfold orderedClockSum
  change (∑ k∈range (n+1+i.val),if h:k<n+1+m+1 then twoSlabLengths d e n k else 0) =
    (∑ k∈range (n+1),d k) + ∑ k∈range i.val,if h:k<m+1 then e k else 0
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : k<n+1 := Finset.mem_range.mp hk
    have hkm : k<n+1+m+1 := by omega
    rw [dif_pos hkm,twoSlabLengths,if_pos (Nat.lt_succ_iff.mp hk')]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : k<m+1 := (Finset.mem_range.mp hk).trans i.isLt
    have hkm : n+1+k<n+1+m+1 := by omega
    have hnk : ¬n+1+k≤n := by omega
    rw [dif_pos hkm,dif_pos hk',twoSlabLengths,if_neg hnk,show n+1+k-(n+1)=k by omega]

#print axioms actual_twoSlab_ring_start_left
#print axioms actual_twoSlab_ring_start_right

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalJoinedClockPathAction


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

private theorem ringCell_end_le_total {n : ℕ} (d : Fin (n+1)→ℝ)
    (hd : ∀i,0≤d i) (j : Fin (n+1)) :
    ringCellStart d j+d j≤∑ i,d i := by
  let R := actualRootedPeriodicClock d 0
  by_cases h : finRotate (n+1) j=0
  · exact (R.seam j h).le
  · have hc := (actualRootedTime_mem_clock d hd 0 (finRotate (n+1) j)).2
    have he := R.ordinary j h
    change ringCellStart d (finRotate (n+1) j)=ringCellStart d j+d j at he
    change ringCellStart d (finRotate (n+1) j)≤_ at hc
    rwa [he] at hc

def extendRealCalendar {n : ℕ} (d : Fin (n+1)→ℝ) (i : ℕ) : ℝ :=
  if h : i<n+1 then d ⟨i,h⟩ else 0

theorem extendRealCalendar_on {n : ℕ} (d : Fin (n+1)→ℝ) (i : Fin (n+1)) :
    extendRealCalendar d i=d i := by
  unfold extendRealCalendar
  rw [dif_pos i.isLt]

theorem extendRealCalendar_total {n : ℕ} (d : Fin (n+1)→ℝ) :
    orderedClockSum (extendRealCalendar d) n=∑ i,d i := by
  rw [Finset.sum_fin_eq_sum_range]
  rfl

/-- The persistent spin through the artificial two-observable junction
is exactly the same real path, distinguished from a bath or state reset.
The two genuine absolute calendars can thus be integrated as one
continuous action even with a retained measurement cut. -/
theorem original_joined_spin_path_action_exact {p q : ℕ} {τ r : ℝ}
    (hτ : 0<τ) (hr : 0<r) {x : Fin p→ℝ} {y : Fin q→ℝ}
    (hx : x∈strictAbsoluteCalendar p τ) (hy : y∈strictAbsoluteCalendar q r)
    (s : Bool) {K : ℝ→ℝ} (hK : Measurable K) {B : ℝ} (hB : ∀t,|K t|≤B) :
    let d := absoluteCalendarGaps p τ x
    let e := absoluteCalendarGaps q r y
    let dt (i : Fin (p+1+q+1)) := twoSlabLengths (extendRealCalendar d) (extendRealCalendar e) p i
    let st (i : Fin (p+1+q+1)) := twoSlabLengths (spinAfter s) (spinAfter (spinAfter s p)) p i
    commonPhysicalSpinCalendarAction K dt st =
      originalUncenteredSpinAction (τ+r) K
        (physicalAbsoluteClockPath s (joinedPhysicalCutClock p q τ (x,y))) := by
  intro d e dt st
  have hd := absoluteCalendarGaps_pos p hτ hx
  have he := absoluteCalendarGaps_pos q hr hy
  have hxl (k : Fin p) : x k<τ := (((strictAbsoluteCalendar_iff p τ x).mp hx).1 k).2
  have hyr (k : Fin q) : 0<y k := (((strictAbsoluteCalendar_iff q r y).mp hy).1 k).1
  have hTotL : (∑ i,d i)=τ := absoluteCalendarGaps_total p τ x
  have hTotR : (∑ i,e i)=r := absoluteCalendarGaps_total q r y
  have hLeft (i : Fin (p+1)) : dt (i.castAdd (q+1))=d i := by
    simp only [dt,twoSlabLengths,Fin.val_castAdd,if_pos (Nat.lt_succ_iff.mp i.isLt)]
    exact extendRealCalendar_on d i
  have hRight (i : Fin (q+1)) : dt (i.natAdd (p+1))=e i := by
    have hn : ¬p+1+i.val≤p := by omega
    simp only [dt,twoSlabLengths,Fin.val_natAdd,if_neg hn,
      show p+1+i.val-(p+1)=i.val by omega]
    exact extendRealCalendar_on e i
  have hSL (i : Fin (p+1)) : st (i.castAdd (q+1))=spinAfter s i := by
    simp only [st,twoSlabLengths,Fin.val_castAdd,if_pos (Nat.lt_succ_iff.mp i.isLt)]
  have hSR (i : Fin (q+1)) : st (i.natAdd (p+1))=spinAfter (spinAfter s p) i := by
    have hn : ¬p+1+i.val≤p := by omega
    simp only [st,twoSlabLengths,Fin.val_natAdd,if_neg hn,
      show p+1+i.val-(p+1)=i.val by omega]
  have hstartL (i : Fin (p+1)) :
      ringCellStart dt (i.castAdd (q+1))=ringCellStart d i := by
    unfold dt
    rw [actual_twoSlab_ring_start_left]
    simp_rw [extendRealCalendar_on]
  have hstartR (i : Fin (q+1)) :
      ringCellStart dt (i.natAdd (p+1))=τ+ringCellStart e i := by
    unfold dt
    rw [actual_twoSlab_ring_start_right,extendRealCalendar_total,hTotL]
    simp_rw [extendRealCalendar_on]
  have hdt (i : Fin (p+1+q+1)) : 0<dt i := by
    refine Fin.addCases (m:=p+1) (n:=q+1) (motive:=fun i=>0<dt i) (fun j=>?_) (fun j=>?_) i
    · rw [hLeft]; exact hd _
    · rw [hRight]; exact he _
  have hs : (∑ i,dt i)=τ+r := by
    have hh : (∑ i : Fin (p+1+q+1),twoSlabLengths (extendRealCalendar d) (extendRealCalendar e) p i) =
        orderedClockSum (twoSlabLengths (extendRealCalendar d) (extendRealCalendar e) p) (p+1+q) := by
      rw [Finset.sum_fin_eq_sum_range]
      unfold orderedClockSum
      apply Finset.sum_congr rfl
      intro j hj
      rw [dif_pos (Finset.mem_range.mp hj)]
    change (∑ i : Fin (p+1+q+1),twoSlabLengths (extendRealCalendar d) (extendRealCalendar e) p i)=_
    rw [hh,twoSlab_clockSum,extendRealCalendar_total,extendRealCalendar_total,hTotL,hTotR]
  apply original_calendar_action_eq_continuous dt hdt hs st _ _ hK hB
  intro i u
  refine Fin.addCases (m:=p+1) (n:=q+1) (motive:=fun i=>u∈actualOpenClockCell dt i →
    Marked.bitP (physicalAbsoluteClockPath s (joinedPhysicalCutClock p q τ (x,y))) u=st i)
    (fun j hu=>?_) (fun j hu=>?_) i
  · have hU : u∈actualOpenClockCell d j := by
      simpa only [actualOpenClockCell,hstartL,hLeft] using hu
    have hle : u≤τ := hU.2.le.trans ((ringCell_end_le_total d (fun i=>(hd i).le) j).trans_eq hTotL)
    rw [hSL,physicalAbsoluteClockPath_bit,physicalClockSpinAt_join_before hle (x,y) hyr s]
    exact physicalAbsoluteClockPath_on_actual_cell hx s j hU
  · have hU : u-τ∈actualOpenClockCell e j := by
      simp only [actualOpenClockCell,hstartR,hRight] at hu
      exact ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    have hStart : 0≤ringCellStart e j :=
      (actualRootedTime_mem_clock e (fun i=>(he i).le) 0 j).1
    have hle : τ≤u := by linarith only [hU.1,hStart]
    rw [hSR,physicalAbsoluteClockPath_bit,physicalClockSpinAt_join_after hle (x,y) hxl s]
    exact physicalAbsoluteClockPath_on_actual_cell hy (spinAfter s p) j hU

#print axioms original_joined_spin_path_action_exact

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalContinuousCalendarActionContinuity


noncomputable section
open Set Filter MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

theorem ringCellStart_continuous {n : ℕ} (i : Fin (n+1)) :
    Continuous (fun d : Fin (n+1)→ℝ => ringCellStart d i) := by
  simp_rw [ringCellStart_prefix]
  change Continuous (fun d : Fin (n+1)→ℝ =>
    ∑ k∈range i.val,if h:k<n+1 then d ⟨k,h⟩ else 0)
  apply continuous_finsetSum
  intro k _
  by_cases hk : k<n+1
  · simpa only [dif_pos hk] using
      (continuous_apply (⟨k,hk⟩ : Fin (n+1)) : Continuous (fun d : Fin (n+1)→ℝ => d ⟨k,hk⟩))
  · simpa only [dif_neg hk] using (continuous_const : Continuous (fun _ : Fin (n+1)→ℝ => (0:ℝ)))

theorem commonRingCellBlock_continuous {n : ℕ} {K : ℝ→ℝ} (hK : Continuous K)
    (i j : Fin (n+1)) :
    Continuous (fun d : Fin (n+1)→ℝ => commonRingCellBlock K d i j) := by
  let D := Fin (n+1)→ℝ
  let p : D×ℝ→D := Prod.fst
  have hp : Continuous p := continuous_fst
  by_cases h : i=j
  · simp_rw [commonRingCellBlock,if_pos h]
    let G (w : D×ℝ) (u : ℝ) := K (u-w.2)
    have hg : Continuous (Function.uncurry G) :=
      hK.comp (continuous_snd.sub continuous_fst.snd)
    have hInner : Continuous (fun w : D×ℝ => ∫ u in 0..w.1 i,G w u) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg ((continuous_apply i).comp hp)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hInner (continuous_apply i)
  · simp_rw [commonRingCellBlock,if_neg h]
    let G (w : D×ℝ) (v : ℝ) := K (ringCellStart w.1 j+v-(ringCellStart w.1 i+w.2))
    have hg : Continuous (Function.uncurry G) :=
      hK.comp ((((ringCellStart_continuous j).comp (hp.comp continuous_fst)).add continuous_snd).sub
        (((ringCellStart_continuous i).comp (hp.comp continuous_fst)).add continuous_fst.snd))
    have hInner : Continuous (fun w : D×ℝ => ∫ v in 0..w.1 j,G w v) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg ((continuous_apply j).comp hp)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hInner (continuous_apply i)

/-- The exact finite winding action, with the total physical period
held fixed in K, has a continuous extension in the ordered gaps. This
allows the true positive-face Dyson equality to use the checked
absolute simplex without any assumption about degenerate boundaries. -/
theorem commonPhysicalSpinCalendarAction_continuous {n : ℕ} {K : ℝ→ℝ}
    (hK : Continuous K) (s : Fin (n+1)→Bool) :
    Continuous (fun d : Fin (n+1)→ℝ => commonPhysicalSpinCalendarAction K d s) := by
  unfold commonPhysicalSpinCalendarAction
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (commonRingCellBlock_continuous hK i j)

#print axioms commonPhysicalSpinCalendarAction_continuous

end SK.PhysicalRenewal.Mehl
