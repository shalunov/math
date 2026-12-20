module

public import SKR102OriginalCanonicalClockJoined
public import SKWholeClockSelected
public import SKR102OriginalResidualFields

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory Marked
open scoped ENNReal RealInnerProductSpace
namespace SK
open SK.ActualTerminal

private theorem uMid_clock_sq : ∀ᵐ v ∂clock2,
    v.1∈Ioc (0:ℝ) 1 ∧ v.2∈Ioc (0:ℝ) 1 := by
  have a : ∀ᵐ t ∂clock, t∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  exact (Measure.quasiMeasurePreserving_fst.ae a).and (Measure.quasiMeasurePreserving_snd.ae a)

/-- Nonnegative connected signed field on the genuine original ring.
No stationarity of an individual group covariance is invoked. -/
theorem original_biased_connected_nonnegative_Ioc {Γ β : ℝ} (hg : 0<Γ) (hb : 0<β)
    (h : ℝ) (K : Kern) (hK : ∀ᵐ v ∂clock2,0≤K v) {s t : ℝ}
    (hs : s∈Ioc (0:ℝ) 1) (ht : t∈Ioc (0:ℝ) 1) : 0≤r102RingConnected Γ β h K (s,t) := by
  have hh {u : ℝ} (hu : 0≤u) : 0≤r102RingConnected Γ β u K (s,t) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (r102_biased_mesh_connected_limit hg.le hb u K (Ioc_subset_Icc_self hs)
        (Ioc_subset_Icc_self ht)) (Eventually.of_forall fun k => ?_)
    obtain ⟨i,hi⟩ := r102_grid_cell_exists k hs
    obtain ⟨j,hj⟩ := r102_grid_cell_exists k ht
    obtain ⟨a,l,hal⟩ := r102_sorted_grid_nonempty k
    have ha : a∈r102GridPinSet k := r102_sort_grid_mem k (by rw [hal]; exact List.mem_cons_self)
    have hl : ∀ v∈l,v∈r102GridPinSet k := fun v hv=>
      r102_sort_grid_mem k (by rw [hal]; exact List.mem_cons_of_mem a hv)
    have ho : (a::l).Pairwise (· < ·) := by rw [←hal]; exact r102_sorted_grid_strict k
    have hE := r102_backbone_duration_pos hb k ha ha hl ho
    change 0≤r102MeshConnected Γ β u K k (s,t)
    rw [r102_actual_ising_connected hg hb u K k hal hi hj]
    exact r102_finite_R_nonnegative hg hb.le hu hK _ hE i j
  rcases le_or_gt 0 h with h0|h0
  · exact hh h0
  · rw [←r102_ring_response_field_reverse hg hb h K (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self ht)]
    exact hh (neg_nonneg.mpr h0.le)

private theorem uMid_dyad_cols {β : ℝ} (hb : 0<β) {f : ℝ→ℝ} (mf : Tame f)
    (pf : Function.Periodic f β) (s : ℝ) :
    (∫ x,r102CircleDyad β f (x,s) ∂clock)=∫ a,r102CircleDyad β f a ∂clock2 := by
  have u : Tame (r102CircleDyad β f) :=
    ⟨r102_circle_dyad_meas mf.1,mf.2.choose,fun _=>mf.2.choose_spec _⟩
  have e : β*(∫ a,r102CircleDyad β f a ∂clock2)=∫ t in (0:ℝ)..β,f t := by
    rw [integral_prod_symm _ (tame_int u),←integral_const_mul]
    simp_rw [r102_circle_col_mass hb pf]
    simp
  exact mul_left_cancel₀ hb.ne' ((r102_circle_col_mass hb pf s).trans e.symm)

private theorem uMid_lag_mass {β : ℝ} (hb : 0<β) {f : ℝ→ℝ} (mf : Tame f)
    (pf : Function.Periodic f β) :
    β*(∫ a,r102CircleDyad β f a ∂clock2)=∫ t in (0:ℝ)..β,f t := by
  rw [←uMid_dyad_cols hb mf pf 0]
  exact r102_circle_col_mass hb pf 0

/-- With no extra physical mark, whole-clock source current comparisons
feed the true scalar terminal.  The only selected-law input is the
averaged connected dyad on the SAME terminal law; reference stationarity
is used only a.e., and individual biased laws need not be stationary. -/
theorem original_unmarked_actual_strict_slope_of_same_terminal_average
    {Γ β : ℝ} (hg : 0<Γ) (hb : 0<β) (X : Kern) (q : ℝ)
    (η : Measure ℝ) [IsProbabilityMeasure η] {J L : Kern} {C R : ℝ→ℝ}
    (tC : Tame C) (tR : Tame R) (pC : Function.Periodic C β) (pR : Function.Periodic R β)
    (eC : Function.Even C) (eR : Function.Even R)
    (nC : ∀ t,0≤C t) (nR : ∀ t,0≤R t)
    (hJ : r102CircleDyad β R =ᵐ[clock2] J) (hL : r102CircleDyad β C =ᵐ[clock2] L)
    (hX : X-(β^2*q/2) • probeMark hb 0 = r102OrdinaryMark β J)
    (hBase : r102RingCov Γ β (r102OrdinaryMark β L) =ᵐ[clock2] r102CircleDyad β C)
    (hMatch : ∀ᵐ z ∂clock2,r102CircleDyad β R z =
        ∫ y,r102RingConnected Γ β (y/β) (r102OrdinaryMark β J) z ∂η)
    (hχ : (∫ t in (0:ℝ)..β,C t)<1)
    (hbar : (∫ t in (0:ℝ)..β,R t)≤1) :
    ∃ U : ℝ,0≤U ∧ U<1 ∧ ∀ y,β*deriv (printedTerminalMean Γ β X q) y≤U := by
  let E := fun s=>max 0 (R s-C s)
  let A := r102CircleDyad β C
  let W := r102CircleDyad β E
  let I : Set (ℝ×ℝ) := Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1
  let F (y : ℝ) (z : ℝ×ℝ) := r102RingConnected Γ β (y/β) (r102OrdinaryMark β J) z
  let V (s : ℝ×(ℝ×ℝ)) := if s.2∈I then F s.1 s.2 else 0
  have posJ : ∀ᵐ u ∂clock2,0≤J u := hJ.mono fun _ h=>h ▸ nR _
  have posL : ∀ᵐ u ∂clock2,0≤L u := hL.mono fun _ h=>h ▸ nC _
  have hI : ∀ᵐ u ∂clock2,u∈I := uMid_clock_sq
  have mI : MeasurableSet I := measurableSet_Ioc.prod measurableSet_Ioc
  have eV (y : ℝ) {v : ℝ×ℝ} (hv : v∈I) : V (y,v)=F y v := if_pos hv
  have tV : Tame V := by
    refine ⟨?_,2,?_⟩
    · have hF := (r102_right_actual_connected_joint hg.le hb (r102OrdinaryMark β J)).comp
        ((measurable_fst.div_const β).prodMk measurable_snd)
      exact Measurable.ite (measurable_snd mI) hF measurable_const
    · intro s
      by_cases hs : s.2∈I
      · change |V (s.1,s.2)|≤2
        rw [eV _ hs]
        exact r102_right_actual_connected_bound hg.le hb _ _ _
      · simp [V,hs]
  have nV (s : ℝ×(ℝ×ℝ)) : 0≤V s := by
    by_cases hs : s.2∈I
    · change 0≤V (s.1,s.2)
      rw [eV _ hs]
      exact original_biased_connected_nonnegative_Ioc hg hb _ _
        (r102_ordinary_mark_nonnegative β posJ) hs.1 hs.2
    · simp [V,hs]
  have tE : Tame E := by
    refine ⟨measurable_const.max (tR.1.sub tC.1),tR.2.choose+tC.2.choose,fun s=>?_⟩
    have h0 := add_nonneg ((abs_nonneg (R s)).trans (tR.2.choose_spec s))
      ((abs_nonneg (C s)).trans (tC.2.choose_spec s))
    change |max 0 (R s-C s)|≤_
    rw [abs_of_nonneg (le_max_left _ _)]
    have hT : |R s-C s|≤|R s|+|C s| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (R s) 0 (C s)
    exact max_le h0 ((le_abs_self _).trans (hT.trans
      (add_le_add (tR.2.choose_spec s) (tC.2.choose_spec s))))
  have pE : Function.Periodic E β := fun s=>by simp only [E,pR s,pC s]
  have mW : Measurable W := r102_circle_dyad_meas tE.1
  have iW : Integrable W clock2 := tame_int
    ⟨mW,tE.2.choose,fun _=>tE.2.choose_spec _⟩
  have tA : Tame A := ⟨r102_circle_dyad_meas tC.1,tC.2.choose,fun _=>tC.2.choose_spec _⟩
  have wEq : (fun v=>max 0 (J v-L v)) =ᵐ[clock2] W := by
    filter_upwards [hJ,hL] with v b c
    rw [←b,←c]
    rfl
  have symW (v : ℝ×ℝ) : W v.swap=W v := by
    unfold W r102CircleDyad E
    rw [show β*(v.swap.1-v.swap.2)= -(β*(v.1-v.2)) by simp only [Prod.fst_swap,Prod.snd_swap]; ring,
      eR,eC]
  have hs : ∀ᵐ v ∂clock2,max 0 (J v-L v)=max 0 (J v.swap-L v.swap) := by
    have sw := (Measure.measurePreserving_swap (μ:=clock) (ν:=clock)).quasiMeasurePreserving.ae_eq_comp wEq
    filter_upwards [wEq,sw] with v a b
    change max 0 (J v.swap-L v.swap)=W v.swap at b
    rw [a,b,symW]
  have has : ∀ y,∀ᵐ z ∂clock2,V (y,z)=
      r102RingConnected Γ β (y/β) (X-(β^2*q/2) • probeMark hb 0) z := by
    intro y
    filter_upwards [hI] with v hv
    rw [eV _ hv,hX]
  have hR' : ∀ᵐ z ∂clock2,r102CircleDyad β R z=∫ y,V (y,z) ∂η := by
    filter_upwards [hI,hMatch] with v hv hh
    simp_rw [eV _ hv]
    exact hh
  have hBA : ∀ᵐ x ∂clock,∀ᵐ z ∂clock,
      r102RingCov Γ β (r102OrdinaryMark β L) (x,z)=A (x,z) := Measure.ae_ae_of_ae_prod hBase
  have hf : ∀ y,∀ᵐ z ∂clock2,V (y,z)-A z ≤
      β^2*squareTriple clock A W (fun v=>V (y,v)) z := by
    intro y
    let m := Measure.quasiMeasurePreserving_fst (μ:=clock) (ν:=clock)
    filter_upwards [hI,hBase,m.ae hBA] with z hz hB hBrow
    have hrow : ∀ᵐ v ∂clock2,
      r102RingCov Γ β (r102OrdinaryMark β L) (z.1,v.1)=A (z.1,v.1) := m.ae hBrow
    have integ : (∫ u,r102RingCov Γ β (r102OrdinaryMark β L) (z.1,u.1)*
           max 0 (J u-L u)*F y (u.2,z.2) ∂clock2)=squareTriple clock A W (fun v=>V (y,v)) z := by
      unfold squareTriple
      apply integral_congr_ae
      filter_upwards [hrow,wEq,hI] with u a b hu
      rw [a,b,eV y (show (u.2,z.2)∈I from ⟨hu.2,hz.2⟩)]
    have cmp := r102_actual_ordinary_mixed_comparison hg hb (y/β) posJ posL hs
      (Ioc_subset_Icc_self hz.1) (Ioc_subset_Icc_self hz.2)
    change F y z-r102RingCov Γ β (r102OrdinaryMark β L) z ≤
      β^2*(∫ u,r102RingCov Γ β (r102OrdinaryMark β L) (z.1,u.1)*
        max 0 (J u-L u)*F y (u.2,z.2) ∂clock2) at cmp
    rw [hB,integ] at cmp
    rw [eV _ hz]
    exact cmp
  let c := ∫ z,A z∂clock2
  let w := ∫ z,W z∂clock2
  refine actual_terminal_strict_of_whole_clock hg.le hb X q η tA (fun _=>nC _) mW iW
    (fun _=>le_max_left _ _) tV nV (b:=0) le_rfl (c:=c) (w:=w)
    (fun s=>uMid_dyad_cols hb tC pC s) (fun s=>uMid_dyad_cols hb tE pE s)
    hR' has hf ?_ ?_ ?_ ?_
  · change β*(∫ z,r102CircleDyad β C z ∂clock2)<1
    rwa [uMid_lag_mass hb tC pC]
  · rwa [uMid_lag_mass hb tR pR]
  · simp only [add_zero,w,W,E,r102CircleDyad]
    exact le_rfl
  · have hh : β*c<1 := by
      change β*(∫ z,r102CircleDyad β C z ∂clock2)<1
      rwa [uMid_lag_mass hb tC pC]
    simpa only [mul_zero] using sq_pos_of_pos (sub_pos.mpr hh)

end SK
#print axioms SK.original_biased_connected_nonnegative_Ioc
#print axioms SK.original_unmarked_actual_strict_slope_of_same_terminal_average
