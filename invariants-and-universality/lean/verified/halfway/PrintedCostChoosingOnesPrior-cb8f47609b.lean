module
public import PrintedAllAndDistributedRankRates
public import PrintedOddsForcedOnlyMarking
public import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import all Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import all PrintedSlowRankStability
import all PrintedOddsSubgroupCriterion
import all PrintedRandomTestingOdds
import all PrintedAllAndDistributedRankRates

public section
open Set Filter MeasureTheory Function
open scoped ENNReal NNReal Topology BigOperators
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsUniversality.MeasureGeometry.OddsSubgroups
open InvariantsAndUniversality.StatisticalExperiments
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1750000
section ActualContinuedFractions
open GenContFract

theorem real_cf_integral_contsAux (θ : ℝ) (n : ℕ) :
    ∃ p q : ℤ,(GenContFract.of θ).contsAux n = (⟨(p:ℝ),(q:ℝ)⟩ : GenContFract.Pair ℝ) :=
  Nat.strong_induction_on n (by
    clear n
    let G := GenContFract.of θ
    intro n IH
    rcases n with (_ | _ | n)
    · exact ⟨1,0,by simp [GenContFract.contsAux]⟩
    · exact ⟨⌊θ⌋,1,by simp [GenContFract.contsAux,GenContFract.of_h_eq_floor]⟩
    obtain ⟨a,b,hab⟩ := IH (n+1) (Nat.lt_succ_self (n+1))
    cases he : G.s.get? n with
    | none =>
      have h : G.contsAux (n+2)=G.contsAux (n+1) :=
        GenContFract.contsAux_stable_of_terminated (Nat.le_succ (n+1)) he
      exact ⟨a,b,h.trans hab⟩
    | some s =>
      obtain ⟨a',b',hab'⟩ := IH n (by omega)
      obtain ⟨hs, k,hk⟩ := GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq he
      refine ⟨a'+k*a,b'+k*b,?_⟩
      change G.contsAux (n+2)=_
      rw [GenContFract.contsAux_recurrence he hab' hab,hs,hk]
      simp [add_comm])

def printedCFNum (θ : ℝ) (n : ℕ) : ℤ := ⌊(GenContFract.of θ).nums n⌋

def printedCFDen (θ : ℝ) (n : ℕ) : ℤ := ⌊(GenContFract.of θ).dens n⌋

theorem printedCFNum_cast (θ : ℝ) (n : ℕ) :
    (printedCFNum θ n:ℝ)=(GenContFract.of θ).nums n := by
  obtain ⟨a,b,h⟩ := real_cf_integral_contsAux θ (n+1)
  have he : (GenContFract.of θ).nums n=(a:ℝ) := by
    rw [GenContFract.num_eq_conts_a,GenContFract.nth_cont_eq_succ_nth_contAux,h]
  simp [printedCFNum,he]

theorem printedCFDen_cast (θ : ℝ) (n : ℕ) :
    (printedCFDen θ n:ℝ)=(GenContFract.of θ).dens n := by
  obtain ⟨a,b,h⟩ := real_cf_integral_contsAux θ (n+1)
  have he : (GenContFract.of θ).dens n=(b:ℝ) := by
    rw [GenContFract.den_eq_conts_b,GenContFract.nth_cont_eq_succ_nth_contAux,h]
  simp [printedCFDen,he]

abbrev IsPrintedIrrational (x : ℝ) : Prop := ∀ q : ℚ,x≠(q:ℝ)

theorem real_cf_not_terminatedAt {θ : ℝ} (hθ : IsPrintedIrrational θ) (n : ℕ) :
    ¬ (GenContFract.of θ).TerminatedAt n := by
  intro h
  obtain ⟨r,hr⟩ := GenContFract.exists_rat_eq_of_terminates
    (show (GenContFract.of θ).Terminates from ⟨n,h⟩)
  exact hθ r hr

theorem printedCF_exact (θ : ℝ) (hθ : IsPrintedIrrational θ) :
    let p := printedCFNum θ
    let q := printedCFDen θ
    q 0=1 ∧ (∀ n,0<q n) ∧
    (∀ n,q n≤q (n+1)) ∧
    (∀ M : ℝ, ∃ n, M < (q n:ℝ)) ∧
    (∀ n,∃ u v : ℤ,p n*u+q n*v=1) ∧
    (∀ n,abs (θ-(p n:ℝ)/(q n:ℝ))≤1/((q n:ℝ)*(q (n+1):ℝ))) := by
  dsimp only
  have hF (n : ℕ) : (Nat.fib (n+1):ℝ) ≤ (printedCFDen θ n:ℝ) := by
    rw [printedCFDen_cast]
    exact GenContFract.succ_nth_fib_le_of_nth_den (Or.inr (real_cf_not_terminatedAt hθ _))
  have hPos (n : ℕ) : 0<printedCFDen θ n := by
    have hf : 0<(Nat.fib (n+1):ℝ) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
    exact_mod_cast hf.trans_le (hF n)
  refine ⟨by simp [printedCFDen,GenContFract.zeroth_den_eq_one],hPos,?_,?_,?_,?_⟩
  · intro n
    have hh : (printedCFDen θ n:ℝ)≤(printedCFDen θ (n+1):ℝ) := by
      simpa only [printedCFDen_cast] using GenContFract.of_den_mono (v:=θ) (n:=n)
    exact_mod_cast hh
  · intro M
    obtain ⟨n,hn⟩ := exists_nat_gt M
    let j := n+5
    refine ⟨j,hn.trans_le (?_ : (n:ℝ)≤(printedCFDen θ j:ℝ))⟩
    apply le_trans _ (hF j)
    exact_mod_cast (show n≤Nat.fib (j+1) from (by dsimp [j];omega : n≤j+1).trans
      (Nat.le_fib_self (by dsimp [j];omega)))
  · intro n
    have hdet := SimpContFract.determinant (s:=SimpContFract.of θ)
      (real_cf_not_terminatedAt hθ n)
    change (GenContFract.of θ).nums n*(GenContFract.of θ).dens (n+1)-
      (GenContFract.of θ).dens n*(GenContFract.of θ).nums (n+1)=(-1:ℝ)^(n+1) at hdet
    rw [←printedCFNum_cast,←printedCFDen_cast,←printedCFDen_cast,←printedCFNum_cast] at hdet
    let t : ℤ := (-1)^(n+1)
    have hZ : printedCFNum θ n*printedCFDen θ (n+1)-
      printedCFDen θ n*printedCFNum θ (n+1)=t := by
      dsimp [t]
      exact_mod_cast hdet
    refine ⟨t*printedCFDen θ (n+1),-(t*printedCFNum θ (n+1)),?_⟩
    calc
      _ = t*(printedCFNum θ n*printedCFDen θ (n+1)-
        printedCFDen θ n*printedCFNum θ (n+1)) := by ring
      _ = 1 := by rw [hZ]; dsimp [t]; rw [←mul_pow]; norm_num
  · intro n
    simpa only [printedCFNum_cast,printedCFDen_cast,←GenContFract.conv_eq_num_div_den] using
      GenContFract.abs_sub_convs_le (real_cf_not_terminatedAt hθ n)

theorem dense_pair_of_irrational_ratio {a b : ℝ} (ha : 0<a) (h : IsPrintedIrrational (b/a)) :
    Dense (AddSubgroup.closure ({a,b}:Set ℝ) : Set ℝ) := by
  let H := AddSubgroup.closure ({a,b}:Set ℝ)
  apply AddSubgroup.dense_iff_not_isAddCyclic.mpr
  intro hC
  obtain ⟨c,hc⟩ := H.isAddCyclic_iff_exists_zmultiples_eq_top.mp hC
  have ha' : a∈AddSubgroup.zmultiples c := hc ▸
    AddSubgroup.subset_closure (by simp : a∈({a,b}:Set ℝ))
  have hb' : b∈AddSubgroup.zmultiples c := hc ▸
    AddSubgroup.subset_closure (by simp : b∈({a,b}:Set ℝ))
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp ha'
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hb'
  rw [zsmul_eq_mul] at hi hj
  have hi₀ : (i:ℝ)≠0 := by intro h0; rw [h0,zero_mul] at hi; exact ha.ne' hi.symm
  have hc₀ : c≠0 := by intro h0; rw [h0,mul_zero] at hi; exact ha.ne' hi.symm
  apply h ((j:ℚ)/(i:ℚ))
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,←hi,←hj]
  field_simp

#print axioms printedCF_exact
#print axioms dense_pair_of_irrational_ratio
end ActualContinuedFractions
theorem weightedMeetReal_as_exact_odds {X : Type*} [MeasurableSpace X]
    (a b : Measure X) (t : ℝ) :
    fairPriorWeightedMeet a b (Real.exp t/(1+Real.exp t)) =
      ((1+Real.exp t)⁻¹*(((oddsExp t) • a⊓b) univ).toReal) := by
  let u : ℝ≥0 := ((1+Real.exp t)⁻¹).toNNReal
  have hp : 0 < 1+Real.exp t := by positivity
  have h0 : (1+Real.exp t)⁻¹≥0 := inv_nonneg.mpr hp.le
  have hu : (u:ℝ) = (1+Real.exp t)⁻¹ := Real.coe_toNNReal _ h0
  have h₁ : ENNReal.ofReal (Real.exp t/(1+Real.exp t))=(↑(u*oddsExp t):ℝ≥0∞) := by
    rw [←ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [NNReal.coe_mul,hu,oddsExp_coe,div_eq_mul_inv]
    ring
  have h₂ : ENNReal.ofReal (1-Real.exp t/(1+Real.exp t))=(u:ℝ≥0∞) := by
    rw [←ENNReal.ofReal_coe_nnreal,hu]
    congr 1
    field_simp
    ring
  unfold fairPriorWeightedMeet
  rw [h₁,h₂]
  change ((((u*oddsExp t) • a)⊓(u • b)) univ).toReal=_
  rw [←smul_smul,←smul_measure_nnreal_inf,Measure.smul_apply]
  change ((u:ℝ≥0∞)*((oddsExp t • a⊓b) univ)).toReal=_
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,hu]

theorem exactOdds_of_nonpositive_worst_gain {S O Y : Type*}
    [MeasurableSpace S] [MeasurableSpace O] [Nonempty Y]
    {P : Y→Measure S} {T : Y→Measure O}
    [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
    (hP : ∀ i,(P i).real univ=1) (_hT : ∀ i,(T i).real univ=1)
    {t : ℝ} (hG : oddsDistributedPhysicalGain P T t≤0)
    (hMono : ∀ i j,fairPriorWeightedMeet (T i) (T j) (Real.exp t/(1+Real.exp t)) ≤
      fairPriorWeightedMeet (P i) (P j) (Real.exp t/(1+Real.exp t))) :
    ExactOddsTest P T (oddsExp t) := by
  intro i j
  let A := oddsPriorClamp (Real.exp t/(1+Real.exp t))
  let F (k : Y×Y) := fairPriorWeightedMeet (P k.1) (P k.2) A-
    fairPriorWeightedMeet (T k.1) (T k.2) A
  have hd : BddAbove (range F) := ⟨1,by
    rintro _ ⟨k,rfl⟩
    have h₁ := odds_fairWeightedMeet_mass_bound (P k.1) (P k.2) (oddsPriorClamp_bounds (Real.exp t/(1+Real.exp t)))
    have h₂ := odds_fairWeightedMeet_mass_bound (T k.1) (T k.2) (oddsPriorClamp_bounds (Real.exp t/(1+Real.exp t)))
    rw [hP] at h₁
    exact sub_le_iff_le_add.mpr (h₁.2.trans (le_add_of_nonneg_right h₂.1))⟩
  have he : F (i,j)≤0 := (le_ciSup hd _).trans hG
  dsimp only [F,A] at he
  rw [oddsPriorClamp_exp_eq] at he
  have hEq := le_antisymm (hMono i j) (sub_nonpos.mp he)
  rw [weightedMeetReal_as_exact_odds,weightedMeetReal_as_exact_odds] at hEq
  have hr : (1+Real.exp t)⁻¹≠0 := ne_of_gt (by positivity)
  have hFinal := mul_left_cancel₀ hr hEq
  exact (ENNReal.toReal_eq_toReal_iff'
    (ne_top_of_le_ne_top (measure_ne_top _ _) (Measure.le_iff'.mp inf_le_right univ))
    (ne_top_of_le_ne_top (measure_ne_top _ _) (Measure.le_iff'.mp inf_le_right univ))).mp hFinal

theorem dense_generated_real_of_ac_full (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hAC : σ ≪ volume) {L : Set ℝ} (hFull : σ Lᶜ=0) :
    Dense (AddSubgroup.closure L : Set ℝ) := by
  let H := AddSubgroup.closure L
  apply AddSubgroup.dense_iff_not_isAddCyclic.mpr
  intro hC
  obtain ⟨b,hb⟩ := H.isAddCyclic_iff_exists_zmultiples_eq_top.mp hC
  have hSub : L ⊆ (AddSubgroup.zmultiples b:Set ℝ) := by
    intro y hy
    exact hb ▸ AddSubgroup.subset_closure hy
  have h₁ : (volume : Measure ℝ) (AddSubgroup.zmultiples b:Set ℝ)=0 := by
    have he : (AddSubgroup.zmultiples b:Set ℝ)=range (fun n : ℤ=>n • b) := by
      ext r
      exact AddSubgroup.mem_zmultiples_iff
    rw [he]
    exact (Set.countable_range _).measure_zero _
  have h₂ : σ L=0 := measure_mono_null hSub (hAC h₁)
  have h₃ := measure_union_le (μ:=σ) L Lᶜ
  rw [union_compl_self,measure_univ,h₂,hFull,add_zero] at h₃
  exact (not_le.mpr zero_lt_one) h₃

#print axioms weightedMeetReal_as_exact_odds
#print axioms exactOdds_of_nonpositive_worst_gain
#print axioms dense_generated_real_of_ac_full
section DenseOddsAtZero
universe us ux uy
variable {S O : Type us} {X : Type ux} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace O] [Nonempty Y]
variable {P : Y → Measure S} {T : Y → Measure O}
variable [∀ i, IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {p : S → X} {μ : Measure X} [IsProbabilityMeasure μ] {R : ℕ→Set X}

theorem dense_odds_worst_gain_zero_implies_brier
    (hp : Measurable p) (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (mark : Option (O→X)) (hProb : ∀ i,IsProbabilityMeasure (T i))
    (hIso : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))
    (hMark : match mark with
      | none => μ (R 2)ᶜ=0 ∧ ∀ i,T i univ=P i univ
      | some q => Measurable q ∧ (∀ i,(T i).map q=μ) ∧ MarkedBasePasting P T p q)
    (L : Set ℝ) (hL : Dense (AddSubgroup.closure L : Set ℝ))
    (hGain : ∀ t∈L,oddsDistributedPhysicalGain P T t≤0) :
    FairCoinAdmissible (P:=P) (p:=p) (μ:=μ) mark T R 0 := by
  letI (i : Y) := hProb i
  have hMass (i : Y) : (P i).real univ=1 := by simp [measureReal_def,fairSlice_mass hp hP i]
  have hTMass (i : Y) : (T i).real univ=1 := by simp [measureReal_def]
  refine ⟨hProb,hIso,?_,by cases mark <;> exact hMark⟩
  have hAll : ∀ c : ℝ≥0,0<c→ExactOddsTest P T c := by
    cases mark with
    | none =>
      obtain ⟨h₂,hM⟩ := hMark
      obtain ⟨D,_,_,hD,_,_,_,_,_,_⟩ :=
        metricDecodingUnmarked.{us,us,ux,uy,uy,uy} P T hp μ hP hFull hLevel h₂ hM hIso
      exact oddsAll_from_unmarked hp hP hFull hLevel h₂ hM hIso L (Or.inl ⟨hL,fun t ht =>
        exactOdds_of_nonpositive_worst_gain hMass hTMass (hGain t ht) (fun i j=>by
          have he := odds_positiveDecoder_weighted_mono D hD.imageMass hD.recover i j
            (Real.exp t/(1+Real.exp t))
          exact he)⟩)
    | some q =>
      obtain ⟨hq,hM,hPaste⟩ := hMark
      obtain ⟨D,_,_,_,hD,_,_,_,_,_,_,_⟩ :=
        metricDecodingMarked.{us,us,ux,uy,uy,uy} P T hp hq μ hP hM hFull hPaste hIso
      have hDM (ν : Measure O) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) :
          D.toArrow.map ν univ=ν univ := hD.mass hp hq ν hν
      exact oddsAll_from_marked hp hq hP hM hFull hPaste hIso L (Or.inl ⟨hL,fun t ht =>
        exactOdds_of_nonpositive_worst_gain hMass hTMass (hGain t ht)
          (fun i j=>odds_positiveDecoder_weighted_mono D.toArrow hDM hD.row i j _)⟩)
  intro i j
  rw [exactOdds_all_fair_risk hAll i j,sub_self]

theorem odds_worst_gain_nonnegative
    (hP : ∀ i,(P i).real univ=1) (hT : ∀ i,(T i).real univ=1) (t : ℝ) :
    0≤oddsDistributedPhysicalGain P T t := by
  let j := Classical.choice ‹Nonempty Y›
  let A := oddsPriorClamp (Real.exp t/(1+Real.exp t))
  let F (k : Y×Y) := fairPriorWeightedMeet (P k.1) (P k.2) A-
    fairPriorWeightedMeet (T k.1) (T k.2) A
  have hd : BddAbove (range F) := ⟨1,by
    rintro _ ⟨k,rfl⟩
    have h₁ := odds_fairWeightedMeet_mass_bound (P k.1) (P k.2)
      (oddsPriorClamp_bounds (Real.exp t/(1+Real.exp t)))
    have h₂ := odds_fairWeightedMeet_mass_bound (T k.1) (T k.2)
      (oddsPriorClamp_bounds (Real.exp t/(1+Real.exp t)))
    rw [hP] at h₁
    exact sub_le_iff_le_add.mpr (h₁.2.trans (le_add_of_nonneg_right h₂.1))⟩
  have he : F (j,j)=0 := by
    change fairPriorWeightedMeet (P j) (P j) A-fairPriorWeightedMeet (T j) (T j) A=0
    dsimp only [A]
    rw [oddsPriorClamp_exp_eq,weightedMeetReal_as_exact_odds,weightedMeetReal_as_exact_odds]
    rcases le_or_gt (oddsExp t) 1 with hc|hc
    · have hPj : oddsExp t • P j ≤ P j :=
        by simpa only [one_smul] using oddsMeasure_smul_mono (P j) hc
      have hTj : oddsExp t • T j ≤ T j :=
        by simpa only [one_smul] using oddsMeasure_smul_mono (T j) hc
      rw [inf_eq_left.mpr hPj,inf_eq_left.mpr hTj,Measure.smul_apply,Measure.smul_apply]
      change _*((oddsExp t:ℝ≥0∞)*(P j) univ).toReal-
        _*((oddsExp t:ℝ≥0∞)*(T j) univ).toReal = 0
      rw [ENNReal.toReal_mul,ENNReal.toReal_mul]
      change _*(_*(P j).real univ)-_*(_*(T j).real univ)=0
      rw [hP,hT,sub_self]
    · have hPj : P j ≤ oddsExp t • P j :=
        by simpa only [one_smul] using oddsMeasure_smul_mono (P j) hc.le
      have hTj : T j ≤ oddsExp t • T j :=
        by simpa only [one_smul] using oddsMeasure_smul_mono (T j) hc.le
      rw [inf_eq_right.mpr hPj,inf_eq_right.mpr hTj]
      change _*(P j).real univ-_*(T j).real univ=0
      rw [hP,hT,sub_self]
  have h := le_ciSup hd (j,j)
  change F (j,j)≤oddsDistributedPhysicalGain P T t at h
  rwa [he] at h

theorem oddsAllModulus_exact_zero (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (strict : Bool) : oddsAllModulus hp P μ R strict 0=0 := by
  refine le_antisymm (csSup_le ⟨0,mem_insert _ _⟩ (fun a ha=>?_))
    (oddsAllModulus_nonneg hp strict 0)
  rcases mem_insert_iff.mp ha with rfl|ha
  · exact le_rfl
  obtain ⟨_,_,O,m,mark,T,hProb,hE,hErr⟩ := ha
  letI := m
  letI (i : Y) := hProb i
  obtain ⟨_,hIso,hG,hMark⟩ := hE
  have he := dense_odds_worst_gain_zero_implies_brier hp hP hFull hLevel mark hProb hIso (by cases mark <;> exact hMark)
    univ (by rw [AddSubgroup.closure_univ]; exact dense_univ) (fun t _=>hG t)
  obtain ⟨A,hA,hEq⟩ := fairCoinActualCompetitor_zero hp hP hFull hLevel hProb strict mark he
  exact (hErr A hA).trans (ciSup_le (fun i=>by rw [hEq i]; simp [overlapDistance]))

theorem oddsDistributedModulus_ac_exact_zero (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (hAC : σ ≪ volume) (strict : Bool) :
    oddsDistributedModulus hp P μ R strict σ 0=0 := by
  refine le_antisymm (csSup_le ⟨0,mem_insert _ _⟩ (fun a ha=>?_))
    (oddsDistributedModulus_nonneg hp strict σ 0)
  rcases mem_insert_iff.mp ha with rfl|ha
  · exact le_rfl
  obtain ⟨_,_,O,m,mark,T,hProb,hE,hErr⟩ := ha
  letI := m
  letI (i : Y) := hProb i
  obtain ⟨_,hIso,hG,hMark⟩ := hE
  have hMass (i : Y) : (P i).real univ=1 := by simp [measureReal_def,fairSlice_mass hp hP i]
  have hTMass (i : Y) : (T i).real univ=1 := by simp [measureReal_def]
  have hNN := odds_worst_gain_nonnegative hMass hTMass
  have hInt := oddsDistributedPhysicalGain_integrable σ hMass hTMass
  have hae := (integral_eq_zero_iff_of_nonneg hNN hInt).mp
    (le_antisymm hG (integral_nonneg hNN))
  let L := {t | oddsDistributedPhysicalGain P T t = 0}
  have hL : σ Lᶜ=0 := by
    rw [Filter.EventuallyEq,ae_iff] at hae
    exact hae
  have hD := dense_generated_real_of_ac_full σ hAC hL
  have he := dense_odds_worst_gain_zero_implies_brier hp hP hFull hLevel mark hProb hIso (by cases mark <;> exact hMark)
    L hD (fun _ ht => le_of_eq ht)
  obtain ⟨A,hA,hEq⟩ := fairCoinActualCompetitor_zero hp hP hFull hLevel hProb strict mark he
  exact (hErr A hA).trans (ciSup_le (fun i=>by rw [hEq i]; simp [overlapDistance]))

#print axioms oddsAllModulus_exact_zero
#print axioms oddsDistributedModulus_ac_exact_zero
end DenseOddsAtZero
def pairedLogOddsLaw (a b : ℝ) : Measure ℝ := (1/2:ℝ≥0∞) • (Measure.dirac a+Measure.dirac b)

instance pairedLogOddsLaw_probability (a b : ℝ) : IsProbabilityMeasure (pairedLogOddsLaw a b) :=
  ⟨by
    simp [pairedLogOddsLaw,←two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp)⟩

theorem pairedLogOddsLaw_support {a b B : ℝ} (ha : a∈Icc (0:ℝ) B) (hb : b∈Icc (0:ℝ) B) :
    pairedLogOddsLaw a b (Icc (0:ℝ) B)ᶜ=0 := by
  unfold pairedLogOddsLaw
  rw [Measure.smul_apply,Measure.add_apply,Measure.dirac_apply' _ measurableSet_Icc.compl,
    Measure.dirac_apply' _ measurableSet_Icc.compl]
  simp [ha,hb]

theorem pairedLogOddsLaw_integral (a b : ℝ) (f : ℝ→ℝ) :
    (∫ t,f t ∂pairedLogOddsLaw a b)=(f a+f b)/2 := by
  unfold pairedLogOddsLaw
  rw [integral_smul_measure,integral_add_measure
    (integrable_dirac (a:=a) (by simp)) (integrable_dirac (a:=b) (by simp)),
    integral_dirac,integral_dirac,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat,smul_eq_mul]
  ring

theorem translationModulus_add_bound {B : ℝ} {f : ℝ→ℝ}
    (hf : ∀ r,f r∈Icc (0:ℝ) B) (hL : LipschitzWith 1 f) (t s : ℝ) :
    oddsTranslationModulus f (t+s)≤oddsTranslationModulus f t+oddsTranslationModulus f s := by
  obtain ⟨_,_,hK⟩ := oddsTranslationModulus_spec hf hL
  apply csSup_le (range_nonempty _)
  rintro _ ⟨r,rfl⟩
  have he : f (r+(t+s))-f r=(f ((r+t)+s)-f (r+t))+(f (r+t)-f r) := by rw [add_assoc]; ring
  change abs (f (r+(t+s))-f r)≤_
  rw [he,add_comm (oddsTranslationModulus f t)]
  exact (abs_add_le _ _).trans (add_le_add (hK (r+t) s) (hK r t))

theorem translationModulus_neg_eq {B : ℝ} {f : ℝ→ℝ}
    (hf : ∀ r,f r∈Icc (0:ℝ) B) (hL : LipschitzWith 1 f) (t : ℝ) :
    oddsTranslationModulus f (-t)=oddsTranslationModulus f t := by
  obtain ⟨_,_,hK⟩ := oddsTranslationModulus_spec hf hL
  have hh (a : ℝ) : oddsTranslationModulus f (-a)≤oddsTranslationModulus f a := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨r,rfl⟩
    change abs (f (r+ -a)-f r)≤_
    rw [←sub_eq_add_neg,abs_sub_comm]
    exact (by simpa only [sub_add_cancel] using hK (r-a) a)
  exact le_antisymm (hh t) (by simpa only [neg_neg] using hh (-t))

theorem translationModulus_int_mul {B : ℝ} {f : ℝ→ℝ}
    (hf : ∀ r,f r∈Icc (0:ℝ) B) (hL : LipschitzWith 1 f) (t : ℝ) (n : ℤ) :
    oddsTranslationModulus f ((n:ℝ)*t)≤ |(n:ℝ)| * oddsTranslationModulus f t := by
  have hNat (m : ℕ) : oddsTranslationModulus f ((m:ℝ)*t)≤(m:ℝ)*oddsTranslationModulus f t := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero,zero_mul]
      apply csSup_le (range_nonempty _)
      rintro _ ⟨r,rfl⟩
      simp
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
      exact (translationModulus_add_bound hf hL _ _).trans (add_le_add ih le_rfl)
  cases n with
  | ofNat n => simpa using hNat n
  | negSucc n =>
    rw [Int.cast_negSucc,neg_mul,translationModulus_neg_eq hf hL,abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (n+1))]
    exact hNat (n+1)

theorem twoLogOdds_lipschitz_word_bound {a b B z w : ℝ} {f : ℝ→ℝ}
    (hf : ∀ r,f r∈Icc (0:ℝ) B) (hL : LipschitzWith 1 f) (h₀ : f 0=0)
    (hTest : (∫ t,oddsTranslationModulus f t ∂pairedLogOddsLaw a b)≤z) (i j : ℤ) :
    f w≤abs (w-((i:ℝ)*a+(j:ℝ)*b))+2*z*(abs (i:ℝ)+abs (j:ℝ)) := by
  rw [pairedLogOddsLaw_integral] at hTest
  obtain ⟨_,hNN,hMk⟩ := oddsTranslationModulus_spec hf hL
  have hi : oddsTranslationModulus f a ≤2*z := by linarith [(hNN b).1]
  have hj : oddsTranslationModulus f b ≤2*z := by linarith [(hNN a).1]
  let r := (i:ℝ)*a+(j:ℝ)*b
  have hs : f r≤oddsTranslationModulus f r := by
    have h := hMk 0 r
    rw [zero_add,h₀,sub_zero,abs_of_nonneg (hf r).1] at h
    exact h
  have hd := hL.dist_le_mul w r
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at hd
  have hg : oddsTranslationModulus f r≤ 2*z*(abs (i:ℝ)+abs (j:ℝ)) := by
    apply (translationModulus_add_bound hf hL _ _).trans
    calc
      oddsTranslationModulus f ((i:ℝ)*a)+oddsTranslationModulus f ((j:ℝ)*b) ≤
          abs (i:ℝ)*oddsTranslationModulus f a+abs (j:ℝ)*oddsTranslationModulus f b :=
        add_le_add (translationModulus_int_mul hf hL a i) (translationModulus_int_mul hf hL b j)
      _ ≤ abs (i:ℝ)*(2*z)+abs (j:ℝ)*(2*z) :=
        add_le_add (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hj (abs_nonneg _))
      _ = _ := by ring
  linarith [(le_abs_self (f w-f r)).trans hd]

#print axioms twoLogOdds_lipschitz_word_bound
theorem twoLogOdds_euclidean_grid {p q k : ℤ} (hq : 0<q)
    (hBez : ∃ u v : ℤ,p*u+q*v=1) :
    ∃ i j : ℤ,0≤j ∧ j<q ∧ q*i+p*j=k := by
  obtain ⟨u,v,huv⟩ := hBez
  let m := u*k/q
  let j := u*k%q
  have hj := Int.emod_add_mul_ediv (u*k) q
  refine ⟨v*k+p*m,j,Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq,?_⟩
  change j+q*m=u*k at hj
  calc
    q*(v*k+p*m)+p*j = (q*v)*k+p*(j+q*m) := by ring
    _ = k := by rw [hj,←show (p*u+q*v)*k=(q*v)*k+p*(u*k) by ring,huv,one_mul]

theorem twoLogOdds_real_grid {a b B w : ℝ} (ha : 0<a) (hb : 0≤b) (hw : w∈Icc (0:ℝ) B)
    {p q q' : ℤ} (hq : 0<q) (hqq : q≤q')
    (hBez : ∃ u v : ℤ,p*u+q*v=1)
    (hApp : abs (b/a-(p:ℝ)/(q:ℝ))≤1/((q:ℝ)*(q':ℝ))) :
    ∃ i j : ℤ, abs (w-((i:ℝ)*a+(j:ℝ)*b))≤2*a/(q:ℝ) ∧
      abs (i:ℝ)+abs (j:ℝ)≤((B+b)/a+3)*(q:ℝ) := by
  have hq1 : (1:ℝ)≤(q:ℝ) := by exact_mod_cast (show 1≤q by omega)
  have hq0 : 0<(q:ℝ) := zero_lt_one.trans_le hq1
  have hqqr : (q:ℝ)≤(q':ℝ) := by exact_mod_cast hqq
  have hq'0 := hq0.trans_le hqqr
  let k := ⌊ (q:ℝ)*(w/a) ⌋
  obtain ⟨i,j,hj0,hjq,hk⟩ := twoLogOdds_euclidean_grid hq (k:=k) hBez
  have hj0r : 0≤(j:ℝ) := by exact_mod_cast hj0
  have hjqr : (j:ℝ)≤(q:ℝ) := by exact_mod_cast hjq.le
  have hkr : (q:ℝ)*(i:ℝ)+(p:ℝ)*(j:ℝ)=(k:ℝ) := by exact_mod_cast hk
  have hlow : (k:ℝ)≤(q:ℝ)*(w/a) := Int.floor_le _
  have hhigh : (q:ℝ)*(w/a) <(k:ℝ)+1 := Int.lt_floor_add_one _
  have hsize : abs (w-a*((k:ℝ)/(q:ℝ))) ≤ a/(q:ℝ) := by
    rw [abs_le]
    constructor
    · have hh : a*((k:ℝ)/(q:ℝ))≤w := by
        have he : (a*((k:ℝ)/(q:ℝ)))*(q:ℝ)=a*(k:ℝ) := by field_simp
        have hf : a*((q:ℝ)*(w/a))=(q:ℝ)*w := by field_simp
        exact (le_of_mul_le_mul_right (show (a*((k:ℝ)/(q:ℝ)))*(q:ℝ)≤w*(q:ℝ) by
          rw [he,mul_comm w,←hf]; exact mul_le_mul_of_nonneg_left hlow ha.le) hq0)
      linarith [div_nonneg ha.le hq0.le]
    · have h1 : a*((q:ℝ)*(w/a))=(q:ℝ)*w := by
        field_simp
      apply (le_div_iff₀ hq0).mpr
      have h2 : a*((k:ℝ)/(q:ℝ))*(q:ℝ)=a*(k:ℝ) := by field_simp
      nlinarith [mul_lt_mul_of_pos_left hhigh ha]
  have hError : abs (w-((i:ℝ)*a+(j:ℝ)*b))≤2*a/(q:ℝ) := by
    have he : w-((i:ℝ)*a+(j:ℝ)*b) =
        (w-a*((k:ℝ)/(q:ℝ)))-(a*(j:ℝ))*(b/a-(p:ℝ)/(q:ℝ)) := by
      rw [←hkr]
      field_simp
      ring
    rw [he,sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg,abs_mul,abs_of_nonneg (mul_nonneg ha.le hj0r)]
    have hA := mul_le_mul_of_nonneg_left hApp (mul_nonneg ha.le hj0r)
    have hJ : a*(j:ℝ)*(1/((q:ℝ)*(q':ℝ)))≤a/(q:ℝ) := by
      rw [mul_one_div]
      apply (div_le_div_iff₀ (mul_pos hq0 hq'0) hq0).mpr
      nlinarith [mul_le_mul_of_nonneg_left (hjqr.trans hqqr) (mul_nonneg ha.le hq0.le)]
    exact (add_le_add hsize (hA.trans hJ)).trans_eq (by ring)
  refine ⟨i,j,hError,?_⟩
  have hE₂ : abs (w-((i:ℝ)*a+(j:ℝ)*b))≤2*a :=
    hError.trans ((div_le_iff₀ hq0).mpr
       (by nlinarith [mul_nonneg (sub_nonneg.mpr hq1) ha.le]))
  have hA : abs (i:ℝ)*a ≤ 2*a+B+(q:ℝ)*b := by
    rw [←abs_of_pos ha,←abs_mul,abs_of_pos ha,show (i:ℝ)*a=
      (w-(j:ℝ)*b) - (w-((i:ℝ)*a+(j:ℝ)*b)) by ring]
    have hm₀ := abs_sub_le w 0 ((j:ℝ)*b)
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg hw.1,
      abs_of_nonneg (mul_nonneg hj0r hb)] at hm₀
    have hm₁ := abs_sub_le (w-(j:ℝ)*b) 0 (w-((i:ℝ)*a+(j:ℝ)*b))
    rw [sub_zero,zero_sub,abs_neg] at hm₁
    linarith [hw.2,mul_le_mul_of_nonneg_right hjqr hb]
  rw [abs_of_nonneg hj0r]
  have hW : abs (i:ℝ) ≤ (((B+b)/a+2)*(q:ℝ)) := by
    rw [←div_le_div_iff_of_pos_right ha] at hA
    rw [mul_div_cancel_right₀ _ ha.ne'] at hA
    apply hA.trans
    apply (div_le_iff₀ ha).mpr
    calc
      2*a+B+(q:ℝ)*b ≤ (2*a+B)*(q:ℝ)+(q:ℝ)*b := by
        nlinarith [mul_nonneg (by linarith [hw.1,hw.2] : 0≤2*a+B) (sub_nonneg.mpr hq1)]
      _ = ((B+b)/a+2)*(q:ℝ)*a := by field_simp;ring
  linarith

#print axioms twoLogOdds_real_grid
/-- The arithmetic dual obstruction at one actual rational approximant. -/
theorem twoLogOdds_lat_distance_lower {a b B z : ℝ} (ha : 0<a) (ha1 : a≤1)
    (haB : a≤B) (hb : b∈Icc (0:ℝ) B) (hz : 0<z)
    {p q q' : ℤ} (hq : 0<q) (hqq : q≤q')
    (hApp : abs (b/a-(p:ℝ)/(q:ℝ))≤1/((q:ℝ)*(q':ℝ))) :
    min (a/(2*(q:ℝ))) (z*(q':ℝ)/2) ≤ distributedOddsRealRate (pairedLogOddsLaw a b) B z := by
  let U := pairedLogOddsLaw a b
  have hU := pairedLogOddsLaw_support (a:=a) (b:=b) ⟨ha.le,haB⟩ hb
  have hq1 : (1:ℝ)≤(q:ℝ) := by exact_mod_cast (show 1≤q by omega)
  have hq0 : 0<(q:ℝ) := zero_lt_one.trans_le hq1
  have hq'0 : 0<(q':ℝ) := hq0.trans_le (by exact_mod_cast hqq)
  let ℓ := a/(q:ℝ)
  have hℓ : 0<ℓ := div_pos ha hq0
  let G := AddSubgroup.zmultiples ℓ
  let F (r : ℝ) := min B (min 1 (Metric.infDist r (G:Set ℝ)))
  have hB := ha.le.trans haB
  have hF' : LipschitzWith 1 F := by
    simpa only [F,zero_max] using
      (LipschitzWith.const B).min (oddsClippedDistance_lipschitz G)
  have hF₀ : F 0=0 := by simp [F,Metric.infDist_zero_of_mem (G.zero_mem),min_eq_right hB]
  have hF (r : ℝ) : F r∈Icc (0:ℝ) B := by
    exact ⟨le_min hB (le_min zero_le_one Metric.infDist_nonneg),min_le_left _ _⟩
  have hpG (i : ℤ) : (i:ℝ)*ℓ∈G :=
    AddSubgroup.mem_zmultiples_iff.mpr ⟨i,by rw [zsmul_eq_mul]⟩
  have hPer (i : ℤ) (r : ℝ) : F (r+(i:ℝ)*ℓ)=F r :=
    congrArg (min B) (oddsClippedDistance_period G (hpG i) r)
  let K := min 1 (z*(q:ℝ)*(q':ℝ)/a)
  have hK₀ : 0≤K := le_min zero_le_one (by positivity)
  have hK₁ : K≤1 := min_le_left _ _
  let f (r : ℝ) := K*F r
  have hf (r : ℝ) : f r∈Icc (0:ℝ) B :=
    ⟨mul_nonneg hK₀ (hF r).1,(mul_le_mul_of_nonneg_right hK₁ (hF r).1).trans_eq
      (one_mul _)|>.trans (hF r).2⟩
  have hf₀ : f 0=0 := by simp [f,hF₀]
  have hLip₀ (r s : ℝ) : abs (F r-F s)≤abs (r-s) := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hF'.dist_le_mul r s
  have hLip : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro r s
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,
      show f r-f s=K*(F r-F s) by dsimp [f];ring,abs_mul,abs_of_nonneg hK₀]
    exact (mul_le_mul_of_nonneg_left (hLip₀ r s) hK₀).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK₁ (abs_nonneg (r-s)))
  have haPer (r : ℝ) : f (r+a)=f r := by
    have he : (q:ℝ)*ℓ=a := by dsimp [ℓ]; field_simp
    simpa [f,he] using congrArg (K*·) (hPer q r)
  have hG₁ : oddsTranslationModulus f a≤0 := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨r,rfl⟩
    simp [haPer r]
  have hGap : abs (b-(p:ℝ)*ℓ)≤a/((q:ℝ)*(q':ℝ)) := by
    have he : b-(p:ℝ)*ℓ = a*(b/a-(p:ℝ)/(q:ℝ)) := by dsimp [ℓ];field_simp
    rw [he,abs_mul,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left hApp ha.le).trans_eq (by ring)
  have hG₂ : oddsTranslationModulus f b≤z := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨r,rfl⟩
    change abs (K*F (r+b)-K*F r)≤z
    rw [←hPer p r,←mul_sub,abs_mul,abs_of_nonneg hK₀]
    have he := hLip₀ (r+b) (r+(p:ℝ)*ℓ)
    rw [show r+b-(r+(p:ℝ)*ℓ)=b-(p:ℝ)*ℓ by ring] at he
    apply (mul_le_mul_of_nonneg_left (he.trans hGap) hK₀).trans
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
    field_simp
  have hInt : (∫ t,oddsTranslationModulus f t ∂U)≤z := by
    rw [pairedLogOddsLaw_integral]
    linarith
  let w := ℓ/2
  have hwA : w≤a := calc
    w = a/(2*(q:ℝ)) := by dsimp [w,ℓ]; ring
    _ ≤ a := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hw : w∈Icc (0:ℝ) B := ⟨by dsimp [w]; positivity,hwA.trans haB⟩
  have hDist : w≤Metric.infDist w (G:Set ℝ) := by
    apply (Metric.le_infDist ⟨0,G.zero_mem⟩).mpr
    intro y hy
    obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    rw [zsmul_eq_mul] at hi
    rw [Real.dist_eq,←hi,abs_sub_comm]
    rcases le_or_gt i 0 with hneg|hpos
    · have hnr : (i:ℝ)≤0 := by exact_mod_cast hneg
      exact (by dsimp [w]; nlinarith [mul_nonpos_of_nonpos_of_nonneg hnr hℓ.le] :
        w ≤ -( (i:ℝ)*ℓ-w)).trans (neg_le_abs _)
    · have hip : (1:ℤ) ≤ i := by omega
      have hpr : (1:ℝ)≤(i:ℝ) := by exact_mod_cast hip
      exact (by dsimp [w]; nlinarith [mul_nonneg hℓ.le (sub_nonneg.mpr hpr)] :
        w ≤ (i:ℝ)*ℓ-w).trans (le_abs_self _)
  have hF_w : w≤F w := le_min hw.2 (le_min (hwA.trans ha1) hDist)
  have hScaled : min (a/(2*(q:ℝ))) (z*(q':ℝ)/2)≤f w := by
    apply le_trans ?_ (mul_le_mul_of_nonneg_left hF_w hK₀)
    apply le_of_eq
    calc
      _ = min (1*w) ((z*(q:ℝ)*(q':ℝ)/a)*w) := by
        have he : (z*(q:ℝ)*(q':ℝ)/a)*w=z*(q':ℝ)/2 := by dsimp [w,ℓ]; field_simp
        rw [he,one_mul]
        congr 1
        dsimp [w,ℓ]
        ring
      _ = K*w := by rw [mul_comm K,mul_min_of_nonneg _ _ hw.1,mul_comm w 1,
        mul_comm w (z*(q:ℝ)*(q':ℝ)/a)]
  refine hScaled.trans ?_
  change f w≤(distributedOddsRate U B (ENNReal.ofReal z)).toReal
  have hBound : distributedOddsRate U B (ENNReal.ofReal z)≤ENNReal.ofReal B := by
    rw [distributedOddsRate_eq_translation_dual U hz hU]
    apply sSup_le
    rintro _ ⟨v,g,_,_,_,hg,_,rfl⟩
    exact ENNReal.ofReal_le_ofReal (hg v).2
  have hLower : ENNReal.ofReal (f w)≤distributedOddsRate U B (ENNReal.ofReal z) := by
    rw [distributedOddsRate_eq_translation_dual U hz hU]
    exact le_sSup ⟨w,f,hw,hLip,hf₀,hf,hInt,rfl⟩
  simpa only [ENNReal.toReal_ofReal (hf w).1] using
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound) hLower

#print axioms twoLogOdds_lat_distance_lower
/-- Raw denominator envelope. Its literal continued-fraction specialization is
verified separately; the quantitative argument only needs these denominator laws. -/
def twoLogDenominatorRate (q : ℕ→ℤ) (z : ℝ) : ℝ :=
  if 0<z then min 1 (sInf (range fun n => (q n:ℝ)*z+(1:ℝ)/(q n:ℝ))) else 0

theorem twoLogDenominatorRate_nonneg {q : ℕ→ℤ} (hq : ∀ n,0<q n) (z : ℝ) :
    0≤twoLogDenominatorRate q z := by
  unfold twoLogDenominatorRate
  split_ifs with hz
  · refine le_min zero_le_one (le_csInf (range_nonempty _) ?_)
    intro r hr
    obtain ⟨n,rfl⟩ := hr
    have h : 0<(q n:ℝ) := by exact_mod_cast hq n
    positivity
  · exact le_rfl

theorem twoLogDenominatorRate_le_one (q : ℕ→ℤ) (z : ℝ) :
    twoLogDenominatorRate q z≤1 := by
  unfold twoLogDenominatorRate
  split_ifs
  · exact min_le_left _ _
  · exact zero_le_one

theorem twoLogDenominatorRate_le_each {q : ℕ→ℤ} (hq : ∀ n,0<q n) {z : ℝ}
    (hz : 0<z) (n : ℕ) :
    twoLogDenominatorRate q z≤(q n:ℝ)*z+1/(q n:ℝ) := by
  unfold twoLogDenominatorRate
  rw [ite_eq_left hz]
  apply (min_le_right _ _).trans
  apply csInf_le ⟨0,?_⟩ (mem_range_self n)
  rintro _ ⟨j,rfl⟩
  have h : 0<(q j:ℝ) := by exact_mod_cast hq j
  positivity

theorem twoLogDenominatorRate_half_lower {q : ℕ→ℤ} (hq : ∀ n,0<q n) {z : ℝ} (hz : 0<z) :
    twoLogDenominatorRate q z/2≤twoLogDenominatorRate q (z/2) := by
  unfold twoLogDenominatorRate
  rw [ite_eq_left hz,ite_eq_left (show 0<z/2 by positivity)]
  apply le_min
  · exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      ((min_le_left _ _).trans (by norm_num))
  apply le_csInf (range_nonempty _)
  rintro _ ⟨n,rfl⟩
  have h : 0<(q n:ℝ) := by exact_mod_cast hq n
  have hC := twoLogDenominatorRate_le_each hq hz n
  unfold twoLogDenominatorRate at hC
  rw [ite_eq_left hz] at hC
  linarith [show 0≤(1:ℝ)/(q n:ℝ) by positivity]

theorem twoLogDenominatorRate_limit {q : ℕ→ℤ} (hq : ∀ n,0<q n)
    (hBig : ∀ M : ℝ, ∃ n, M < (q n:ℝ)) :
    Tendsto (twoLogDenominatorRate q) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    exact Eventually.of_forall fun _=>hl.trans_le (twoLogDenominatorRate_nonneg hq _)
  · intro u hu
    obtain ⟨n,hn⟩ := hBig (2/u)
    have hn' : 0<(q n:ℝ) := by exact_mod_cast hq n
    have hr : 1/(q n:ℝ)<u/2 := by
      have he := (div_lt_iff₀ hu).mp hn
      apply (div_lt_iff₀ hn').mpr
      nlinarith
    let δ := u/(2*(q n:ℝ))
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hev : ∀ᶠ z in 𝓝[>] (0:ℝ), z∈Ioo 0 δ :=
      mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ,hδ,Subset.rfl⟩
    filter_upwards [hev] with z hz
    have hz' : z*(2*(q n:ℝ))<u := (lt_div_iff₀ (by positivity)).mp hz.2
    exact (twoLogDenominatorRate_le_each hq hz.1 n).trans_lt (by nlinarith)

theorem twoLogDenominatorRate_above_bracket {q : ℕ→ℤ} (hq₀ : q 0=1) (hq : ∀ n,0<q n)
    (hBig : ∀ M : ℝ, ∃ n, M < (q n:ℝ)) {z : ℝ} (hz : 0<z) (hz₁ : z≤1) :
    ∃ n : ℕ, twoLogDenominatorRate q z≤2*min (1/(q n:ℝ)) (z*(q (n+1):ℝ)) := by
  have hEx : ∃ n : ℕ,1<(q n:ℝ)^2*z := by
    obtain ⟨n,hn⟩ := hBig (1+1/z)
    have hp : 0<(q n:ℝ) := by exact_mod_cast hq n
    have hqi : (1:ℤ)≤q n := by have := hq n; omega
    have h1 : (1:ℝ)≤(q n:ℝ) := by exact_mod_cast hqi
    refine ⟨n,?_⟩
    have h₂ : 1/z<(q n:ℝ) := (by linarith : 1/z<1+1/z).trans hn
    have h₃ := (div_lt_iff₀ hz).mp h₂
    nlinarith [mul_nonneg (mul_nonneg hp.le hz.le) (sub_nonneg.mpr h1)]
  let m := Nat.find hEx
  have hm : 1<(q m:ℝ)^2*z := Nat.find_spec hEx
  have hm₀ : m≠0 := by
    intro h
    rw [h,hq₀,Int.cast_one,one_pow,one_mul] at hm
    exact hz₁.not_gt hm
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hm₀
  have hqA : 0<(q n:ℝ) := by exact_mod_cast hq n
  have hqB : 0<(q (n+1):ℝ) := by exact_mod_cast hq (n+1)
  have h₁ : (q n:ℝ)^2*z≤1 := not_lt.mp (Nat.find_min hEx (by rw [show Nat.find hEx=m from rfl,hn];omega))
  have h₂ : 1<(q (n+1):ℝ)^2*z := by simpa [hn] using hm
  refine ⟨n,?_⟩
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  apply le_min
  · have hA : (q n:ℝ)*z≤1/(q n:ℝ) := (le_div_iff₀ hqA).mpr (by nlinarith)
    linarith [twoLogDenominatorRate_le_each hq hz n]
  · have hB : 1/(q (n+1):ℝ)≤z*(q (n+1):ℝ) := (div_le_iff₀ hqB).mpr (by nlinarith)
    linarith [twoLogDenominatorRate_le_each hq hz (n+1)]

#print axioms twoLogDenominatorRate_half_lower
#print axioms twoLogDenominatorRate_limit
#print axioms twoLogDenominatorRate_above_bracket
def twoLogArithmeticUpperConstant (a b B : ℝ) : ℝ :=
  max B (max (2*a) (2*((B+b)/a+3)))

theorem twoLogOdds_arithmetic_transport {a b B : ℝ} (ha : 0<a) (ha₁ : a≤1)
    (haB : a≤B) (hb : b∈Icc (0:ℝ) B) {q p : ℕ→ℤ}
    (hq₀ : q 0=1) (hq : ∀ n,0<q n) (hqM : ∀ n,q n≤q (n+1))
    (hBig : ∀ M : ℝ, ∃ n, M < (q n:ℝ))
    (hBez : ∀ n,∃ u v : ℤ,p n*u+q n*v=1)
    (hApp : ∀ n,abs (b/a-(p n:ℝ)/(q n:ℝ))≤1/((q n:ℝ)*(q (n+1):ℝ))) :
    let C := twoLogArithmeticUpperConstant a b B
    0<C ∧ ∀ z>0,
      (a/4)*twoLogDenominatorRate q z≤distributedOddsRealRate (pairedLogOddsLaw a b) B z ∧
      distributedOddsRealRate (pairedLogOddsLaw a b) B z≤C*twoLogDenominatorRate q z := by
  let U := pairedLogOddsLaw a b
  dsimp only
  let C := twoLogArithmeticUpperConstant a b B
  have hC : 0<C := (ha.trans_le haB).trans_le (le_max_left _ _)
  have hC₁ : 2*a≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : 2*((B+b)/a+3)≤C := (le_max_right _ _).trans (le_max_right _ _)
  have hU := pairedLogOddsLaw_support (a:=a) (b:=b) ⟨ha.le,haB⟩ hb
  refine ⟨hC,fun z hz=>⟨?_,?_⟩⟩
  · have hLo (n : ℕ) := twoLogOdds_lat_distance_lower ha ha₁ haB hb hz (hq n) (hqM n) (hApp n)
    rcases le_or_gt z 1 with hz₁|hz₁
    · obtain ⟨n,hn⟩ := twoLogDenominatorRate_above_bracket hq₀ hq hBig hz hz₁
      have hqn : 0<(q n:ℝ) := by exact_mod_cast hq n
      have hqn' : 0<(q (n+1):ℝ) := by exact_mod_cast hq (n+1)
      apply le_trans ?_ (hLo n)
      apply (mul_le_mul_of_nonneg_left hn (by positivity)).trans
      rw [←mul_assoc,mul_min_of_nonneg _ _ (by positivity : 0≤a/4*2)]
      apply min_le_min
      · ring_nf
        exact le_rfl
      · have ht : a*(z*(q (n+1):ℝ)/2)≤z*(q (n+1):ℝ)/2 := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right ha₁ (by positivity : 0≤z*(q (n+1):ℝ)/2)
        exact (le_of_eq (by ring)).trans ht
    · have hqi : (1:ℤ)≤q 1 := by have := hq 1; omega
      have hq1 : (1:ℝ)≤(q 1:ℝ) := by exact_mod_cast hqi
      apply (mul_le_mul_of_nonneg_left (twoLogDenominatorRate_le_one q z) (by positivity)).trans
      apply le_trans ?_ (hLo 0)
      rw [hq₀,Int.cast_one,zero_add,mul_one]
      exact le_min (by linarith) (by nlinarith [mul_nonneg (sub_nonneg.mpr hq1) hz.le])
  · change (distributedOddsRate U B (ENNReal.ofReal z)).toReal≤_
    have hR := twoLogDenominatorRate_nonneg hq z
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le hR))
    rw [distributedOddsRate_eq_translation_dual U hz hU]
    apply sSup_le
    rintro _ ⟨w,f,hw,hLf,hf0,hf,hInt,rfl⟩
    apply ENNReal.ofReal_le_ofReal
    unfold twoLogDenominatorRate
    rw [ite_eq_left hz,mul_min_of_nonneg _ _ hC.le,mul_one]
    apply le_min ((hf w).2.trans (le_max_left _ _))
    rw [mul_comm C]
    apply (div_le_iff₀ hC).mp
    apply le_csInf (range_nonempty _)
    rintro _ ⟨n,rfl⟩
    apply (div_le_iff₀ hC).mpr
    rw [mul_comm _ C]
    obtain ⟨i,j,hd,hl⟩ := twoLogOdds_real_grid ha hb.1 hw (hq n) (hqM n) (hBez n) (hApp n)
    have hh := twoLogOdds_lipschitz_word_bound (w:=w) hf hLf hf0 hInt i j
    have hqn : 0<(q n:ℝ) := by exact_mod_cast hq n
    calc
      f w ≤ _ := hh
      _ ≤ 2*a/(q n:ℝ)+2*z*(((B+b)/a+3)*(q n:ℝ)) :=
        add_le_add hd (mul_le_mul_of_nonneg_left hl (by positivity))
      _ = (2*a)*(1/(q n:ℝ)) + (2*((B+b)/a+3))*((q n:ℝ)*z) := by ring
      _ ≤ C*(1/(q n:ℝ))+C*((q n:ℝ)*z) :=
        add_le_add (mul_le_mul_of_nonneg_right hC₁ (by positivity))
          (mul_le_mul_of_nonneg_right hC₂ (by positivity))
      _ = C*((q n:ℝ)*z+1/(q n:ℝ)) := by ring

#print axioms twoLogOdds_arithmetic_transport
section ActualPairOdds
universe us ux uy
variable {S O : Type us} {X : Type ux} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace O] [Nonempty Y]
variable {P : Y → Measure S} {T : Y → Measure O}
variable [∀ i, IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {p : S → X} {μ : Measure X} [IsProbabilityMeasure μ] {R : ℕ→Set X}

def OddsPairEligible (P : Y→Measure S) (p : S→X) (μ : Measure X)
    (mark : Option (O→X)) (T : Y→Measure O) [∀ i,IsFiniteMeasure (T i)]
    (R : ℕ→Set X) (a b ε : ℝ) : Prop :=
  (∀ i,IsProbabilityMeasure (T i)) ∧
  (∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j)) ∧
  (oddsDistributedPhysicalGain P T a≤ε ∧ oddsDistributedPhysicalGain P T b≤ε) ∧
  match mark with
  | none => μ (R 2)ᶜ=0 ∧ ∀ i,T i univ=P i univ
  | some q => Measurable q ∧ (∀ i,(T i).map q=μ) ∧ MarkedBasePasting P T p q

def oddsPairScoreSet (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)]
    (μ : Measure X) (R : ℕ→Set X) (strict : Bool) (a b ε : ℝ) : Set ℝ :=
  {d | 0≤d ∧ d≤1 ∧ ∃ (O : Type us) (m : MeasurableSpace O),
    letI := m
    ∃ (mark : Option (O→X)) (T : Y→Measure O) (hT : ∀ i,IsProbabilityMeasure (T i)),
      letI (i : Y) := hT i
      OddsPairEligible P p μ mark T R a b ε ∧
      ∀ A,FairCoinComparison hp P strict mark T A → d≤⨆ i,overlapDistance (T i) (A (P i))}

def oddsPairModulus (hp : Measurable p) (P : Y→Measure S)
    [∀ i,IsFiniteMeasure (P i)] (μ : Measure X) (R : ℕ→Set X) (strict : Bool)
    (a b ε : ℝ) : ℝ :=
  sSup (insert 0 (oddsPairScoreSet hp P μ R strict a b ε))

theorem oddsPairScore_bdd (hp : Measurable p) (strict : Bool) (a b ε : ℝ) :
    BddAbove (insert 0 (oddsPairScoreSet hp P μ R strict a b ε)) := by
  refine ⟨1,?_⟩
  rintro d hd
  rcases mem_insert_iff.mp hd with rfl|hd
  · exact zero_le_one
  · exact hd.2.1

theorem oddsAll_le_oddsPair (hp : Measurable p) (strict : Bool) (a b ε : ℝ) :
    oddsAllModulus hp P μ R strict ε≤oddsPairModulus hp P μ R strict a b ε := by
  unfold oddsAllModulus oddsPairModulus
  apply csSup_le_csSup (oddsPairScore_bdd hp strict a b ε) ⟨0,mem_insert _ _⟩
  intro d hd
  rcases mem_insert_iff.mp hd with rfl|hd
  · exact mem_insert _ _
  obtain ⟨dh,d1,O,m,mark,T,hProb,hE,hErr⟩ := hd
  letI := m
  letI (i : Y) := hProb i
  obtain ⟨ha,hIso,hG,hMark⟩ := hE
  exact mem_insert_of_mem _ ⟨dh,d1,O,m,mark,T,hProb,
    ⟨ha,hIso,⟨hG a,hG b⟩,by cases mark <;> exact hMark⟩,hErr⟩

theorem oddsPair_le_distributed (hp : Measurable p) (strict : Bool) (a b ε : ℝ) :
    oddsPairModulus hp P μ R strict a b ε≤
      oddsDistributedModulus hp P μ R strict (pairedLogOddsLaw a b) ε := by
  unfold oddsPairModulus oddsDistributedModulus
  apply csSup_le_csSup (oddsDistributedScore_bdd hp P μ R strict _ ε) ⟨0,mem_insert _ _⟩
  intro d hd
  rcases mem_insert_iff.mp hd with rfl|hd
  · exact mem_insert _ _
  obtain ⟨dh,d1,O,m,mark,T,hProb,hE,hErr⟩ := hd
  letI := m
  letI (i : Y) := hProb i
  obtain ⟨ha,hIso,hG,hMark⟩ := hE
  have hInt : (∫ t,oddsDistributedPhysicalGain P T t ∂pairedLogOddsLaw a b)≤ε := by
    rw [pairedLogOddsLaw_integral]
    linarith [hG.1,hG.2]
  exact mem_insert_of_mem _ ⟨dh,d1,O,m,mark,T,hProb,
    ⟨ha,hIso,hInt,by cases mark <;> exact hMark⟩,hErr⟩

theorem oddsDistributed_half_le_pair (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (strict : Bool) (a b ε : ℝ) :
    oddsDistributedModulus hp P μ R strict (pairedLogOddsLaw a b) (ε/2) ≤
      oddsPairModulus hp P μ R strict a b ε := by
  unfold oddsPairModulus oddsDistributedModulus
  apply csSup_le_csSup (oddsPairScore_bdd hp strict a b ε) ⟨0,mem_insert _ _⟩
  intro d hd
  rcases mem_insert_iff.mp hd with rfl|hd
  · exact mem_insert _ _
  obtain ⟨dh,d1,O,m,mark,T,hProb,hE,hErr⟩ := hd
  letI := m
  letI (i : Y) := hProb i
  obtain ⟨ha,hIso,hG,hMark⟩ := hE
  rw [pairedLogOddsLaw_integral] at hG
  have hMass (i : Y) : (P i).real univ=1 := by simp [measureReal_def,fairSlice_mass hp hP i]
  have hTMass (i : Y) : (T i).real univ=1 := by simp [measureReal_def]
  have hNN := odds_worst_gain_nonnegative hMass hTMass
  exact mem_insert_of_mem _ ⟨dh,d1,O,m,mark,T,hProb,
    ⟨ha,hIso,⟨by linarith [hNN b],by linarith [hNN a]⟩,by cases mark <;> exact hMark⟩,hErr⟩

theorem oddsPairModulus_exact_zero (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (strict : Bool) {a b : ℝ} (hDense : Dense (AddSubgroup.closure ({a,b}:Set ℝ) : Set ℝ)) :
    oddsPairModulus hp P μ R strict a b 0=0 := by
  refine le_antisymm (csSup_le ⟨0,mem_insert _ _⟩ (fun d hd=>?_))
    (le_csSup (oddsPairScore_bdd hp strict a b 0) (mem_insert _ _))
  rcases mem_insert_iff.mp hd with rfl|hd
  · exact le_rfl
  obtain ⟨_,_,O,m,mark,T,hProb,hE,hErr⟩ := hd
  letI := m
  letI (i : Y) := hProb i
  obtain ⟨_,hIso,hG,hMark⟩ := hE
  have he := dense_odds_worst_gain_zero_implies_brier hp hP hFull hLevel mark hProb hIso
    (by cases mark <;> exact hMark) _ hDense (by
      intro t ht
      rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using ht : t=a ∨ t=b) with rfl|rfl
      · exact hG.1
      · exact hG.2)
  obtain ⟨A,hA,hEq⟩ := fairCoinActualCompetitor_zero hp hP hFull hLevel hProb strict mark he
  exact (hErr A hA).trans (ciSup_le (fun i=>by rw [hEq i]; simp [overlapDistance]))

#print axioms oddsAll_le_oddsPair
#print axioms oddsPair_le_distributed
#print axioms oddsDistributed_half_le_pair
#print axioms oddsPairModulus_exact_zero
end ActualPairOdds
section ActualPairRate
universe us ux uy
variable {S : Type us} {X : Type ux} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X] [Nonempty Y]
variable {P : Y → Measure S} {p : S → X} {μ : Measure X}
variable [∀ i, IsFiniteMeasure (P i)] [IsProbabilityMeasure μ] {R : ℕ→Set X}

def twoLogFiniteDenominatorRate (μ : Measure X) (R : ℕ→Set X) (q : ℕ→ℤ) (ε : ℝ) : ℝ :=
  let s := μ.real (fairFiniteRankPart R)
  if s=0 then 0 else s*twoLogDenominatorRate q (ε/s)

theorem pairedLogOddsLaw_positive {a b : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (ha : a∈A) :
    0<pairedLogOddsLaw a b A := by
  unfold pairedLogOddsLaw
  rw [Measure.smul_apply,Measure.add_apply,Measure.dirac_apply' _ hA]
  have hh : A.indicator (1 : ℝ→ℝ≥0∞) a = 1 := indicator_of_mem ha _
  rw [hh]
  change 0 < (1/2:ℝ≥0∞)*(1+_)
  exact ENNReal.mul_pos (ENNReal.div_pos (by simp) (by simp)).ne'
    (by rw [add_comm]; exact (zero_lt_one.trans_le le_add_self).ne')

def pairedOddsLowerConstant (a B : ℝ) : ℝ := (oddsTagAmplitude B*Real.exp (-B)/2)*(a/8)

def pairedOddsUpperConstant (a b B : ℝ) : ℝ :=
  let k := 2/((pairedLogOddsLaw a b).real (Icc a B))
  max (oddsUpperConstant₁ B a k)
    (oddsUpperConstant₂ B a k * twoLogArithmeticUpperConstant a b B)

theorem twoLogFiniteDenominatorRate_limit {q : ℕ→ℤ} (hq : ∀ n,0<q n)
    (hBig : ∀ M : ℝ, ∃ n, M < (q n:ℝ)) :
    Tendsto (twoLogFiniteDenominatorRate μ R q) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let s := μ.real (fairFiniteRankPart R)
  by_cases hs : s=0
  · have he : twoLogFiniteDenominatorRate μ R q=(fun _=>0) := by funext; exact ite_eq_left hs
    rw [he]
    exact tendsto_const_nhds
  have hs' : 0<s := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hs)
  have hS : Tendsto (fun ε : ℝ=>ε/s) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [zero_div,id_eq] using
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).div_const s
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_pos (show 0<ε from hε) hs'
  have he : twoLogFiniteDenominatorRate μ R q = (fun ε=>s*twoLogDenominatorRate q (ε/s)) := by
    funext ε
    exact ite_eq_right hs
  rw [he]
  simpa only [mul_zero,comp_apply] using
    (tendsto_const_nhds (x:=s)).mul ((twoLogDenominatorRate_limit hq hBig).comp hS)

theorem odds_pair_at_exact_rank_arithmetic
    (hp : Measurable p) (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    {a b B : ℝ} (ha : 0<a) (ha₁ : a≤1) (haB : a≤B) (hb : b∈Icc (0:ℝ) B)
    {q pn : ℕ→ℤ} (hq₀ : q 0=1) (hq : ∀ n,0<q n) (hqM : ∀ n,q n≤q (n+1))
    (hBig : ∀ M : ℝ, ∃ n, M < (q n:ℝ))
    (hBez : ∀ n,∃ u v : ℤ,pn n*u+q n*v=1)
    (hApp : ∀ n,abs (b/a-(pn n:ℝ)/(q n:ℝ))≤1/((q n:ℝ)*(q (n+1):ℝ))) :
    let c := pairedOddsLowerConstant a B
    let C := pairedOddsUpperConstant a b B
    0<c ∧ 0<C ∧
    ∀ strict : Bool,
      let h := (μ (⋂ n,R n)).toReal
      let D (ε : ℝ) := sSup (oddsDistributedAllocationSet μ R ε)
      let A := oddsPairModulus hp P μ R strict a b
      let J := twoLogFiniteDenominatorRate μ R q
      (∀ ε>0, max h (max ((Real.log 2/16)*D ε) (c*J ε))≤A ε ∧
        A ε≤h+C*(D ε+J ε)) ∧ Tendsto A (𝓝[>] (0:ℝ)) (𝓝 h) := by
  let σ := pairedLogOddsLaw a b
  have hB := ha.trans_le haB
  have hσ := pairedLogOddsLaw_support (a:=a) (b:=b) (⟨ha.le,haB⟩) hb
  have hPos : 0<σ (Icc a B) := pairedLogOddsLaw_positive measurableSet_Icc ⟨le_rfl,haB⟩
  let k := 2/(σ.real (Icc a B))
  let C₁ := oddsUpperConstant₁ B a k
  let C₂ := oddsUpperConstant₂ B a k
  have hC₁ : 0<C₁ := zero_lt_one.trans_le (le_max_left _ _)
  have hC₂ : 0≤C₂ := by dsimp [C₂,oddsUpperConstant₂,k]; positivity
  let M := twoLogArithmeticUpperConstant a b B
  obtain ⟨hM,hTransport⟩ := twoLogOdds_arithmetic_transport ha ha₁ haB hb hq₀ hq hqM hBig hBez hApp
  let c₀ := oddsTagAmplitude B*Real.exp (-B)/2
  have hc₀ : 0<c₀ := by dsimp [c₀]; positivity [oddsTagAmplitude_pos hB.le]
  let c := c₀*(a/8)
  let C := max C₁ (C₂*M)
  have hC : 0<C := hC₁.trans_le (le_max_left _ _)
  let V := fairFiniteRankPart R
  let s := μ.real V
  let J := twoLogFiniteDenominatorRate μ R q
  have hs : 0≤s := ENNReal.toReal_nonneg
  have hJN (ε : ℝ) : 0≤J ε := by
    change 0 ≤ (if s=0 then 0 else s*twoLogDenominatorRate q (ε/s))
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hs (twoLogDenominatorRate_nonneg hq _)
  have hJL (ε : ℝ) (hε : 0<ε) :
      (a/8)*J ε≤distributedFiniteRateTerm μ R σ B (ε/2) := by
    change (a/8)*(if s=0 then 0 else s*twoLogDenominatorRate q (ε/s))≤
      (if s=0 then 0 else s*distributedOddsRealRate σ B ((ε/2)/s))
    by_cases h0 : s=0
    · simp [h0]
    rw [ite_eq_right h0,ite_eq_right h0]
    have hs' : 0<s := lt_of_le_of_ne hs (Ne.symm h0)
    have he : (ε/2)/s=ε/s/2 := by ring
    have h := twoLogDenominatorRate_half_lower hq (div_pos hε hs')
    have hD := (hTransport _ (by positivity : 0<(ε/2)/s)).1
    rw [he] at hD
    calc
      _ = s*((a/4)*(twoLogDenominatorRate q (ε/s)/2)) := by ring
      _ ≤ s*((a/4)*twoLogDenominatorRate q (ε/s/2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) hs
      _ ≤ _ := by rw [he]; exact mul_le_mul_of_nonneg_left hD hs
  have hJU (ε : ℝ) (hε : 0<ε) :
      distributedFiniteRateTerm μ R σ B ε≤M*J ε := by
    change (if s=0 then 0 else s*distributedOddsRealRate σ B (ε/s))≤
      M*(if s=0 then 0 else s*twoLogDenominatorRate q (ε/s))
    by_cases h0 : s=0
    · simp [h0]
    rw [ite_eq_right h0,ite_eq_right h0,mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (hTransport _ (div_pos hε (lt_of_le_of_ne hs (Ne.symm h0)))).2 hs
  change 0<c ∧ 0<C ∧ _
  refine ⟨by dsimp [c]; positivity,hC,fun strict=>?_⟩
  dsimp only
  let h := (μ (⋂ n,R n)).toReal
  let D (ε : ℝ) := sSup (oddsDistributedAllocationSet μ R ε)
  let A := oddsPairModulus hp P μ R strict a b
  have hh (ε : ℝ) (hε : 0<ε) : max h (max ((Real.log 2/16)*D ε) (c*J ε))≤A ε ∧
      A ε≤h+C*(D ε+J ε) := by
    have hAll := oddsAll_le_oddsPair (μ:=μ) (P:=P) (R:=R) hp strict a b ε
    have hLow₁ := (oddsAll_infinite_rank_lower hp hP hFull hLevel strict hε).trans hAll
    have hLow₂ := (oddsAll_rank_allocation_lower hp hP hFull hR hLevel z strict hε.le).trans hAll
    have hLow₃ : c*J ε≤A ε := by
      have hi := (mul_le_mul_of_nonneg_left (hJL ε hε) hc₀.le).trans
        (odds_distributed_rate_lower hp hP hFull hR hLevel z σ hB (by positivity : 0<ε/2) hσ strict)
      exact (le_trans (by simpa [c,mul_assoc] using hi)
        (oddsDistributed_half_le_pair hp hP strict a b ε))
    refine ⟨max_le hLow₁ (max_le hLow₂ hLow₃),?_⟩
    have hUpper := odds_distributed_modulus_upper hp hP hFull hLevel hR z strict σ ha hPos hσ hε
    apply ((oddsPair_le_distributed (μ:=μ) (P:=P) (R:=R) hp strict a b ε).trans hUpper).trans
    change h+C₁*D ε+C₂*distributedFiniteRateTerm μ R σ B ε≤h+C*(D ε+J ε)
    calc
      _ ≤ h+C₁*D ε+C₂*(M*J ε) := add_le_add_right (mul_le_mul_of_nonneg_left (hJU ε hε) hC₂) _
      _ = h+C₁*D ε+(C₂*M)*J ε := by ring
      _ ≤ h+C*D ε+C*J ε := by
        have hD₀ := oddsDistributedAllocation_nonneg (μ:=μ) (R:=R) hε.le
        have hD₁ : C₁*D ε≤C*D ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hD₀
        have hJ₁ : (C₂*M)*J ε≤C*J ε := mul_le_mul_of_nonneg_right (le_max_right _ _) (hJN ε)
        linarith
      _ = _ := by ring
  refine ⟨hh,?_⟩
  have hDT := fairCoinD1_right_limit (μ:=μ) (fun n=>(hLevel n).1)
  have hJT : Tendsto J (𝓝[>] (0:ℝ)) (𝓝 0) := twoLogFiniteDenominatorRate_limit hq hBig
  have hHigh : Tendsto (fun ε=>h+C*(D ε+J ε)) (𝓝[>] (0:ℝ)) (𝓝 h) := by
    simpa only [add_zero,mul_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul (hDT.add hJT))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHigh
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (le_max_left _ _).trans (hh ε hε).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hh ε hε).2

#print axioms odds_pair_at_exact_rank_arithmetic
end ActualPairRate
theorem oddsDistributedAllocation_ge_min_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {R : ℕ → Set X}
    (hR : Antitone R) (hM : ∀ j, MeasurableSet (R j)) {ε : ℝ} (hε : 0 ≤ ε) :
    min (μ.real (fairFiniteRankPart R)) ε ≤ sSup (oddsDistributedAllocationSet μ R ε) := by
  let V := fairFiniteRankPart R
  let s := μ.real V
  by_cases hs : s = 0
  · have hh := oddsDistributedAllocation_nonneg (μ:=μ) (R:=R) hε
    simpa only [← show s = μ.real V from rfl, V, hs, min_eq_left hε] using hh
  have hs' : 0 < s := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hs)
  let d := min 1 (ε/s)
  have hd0 : 0 ≤ d := le_min zero_le_one (div_nonneg hε hs'.le)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hV : MeasurableSet V := MeasurableSet.iUnion (fun n => (hM _).diff (hM _))
  have ht : s*d = min s ε := by
    dsimp [d]
    rw [mul_min_of_nonneg _ _ hs'.le, mul_one, mul_div_cancel₀ _ hs]
  have hh : (∫ _ in V, d ∂μ) = s*d := by simp [s]
  have hLower : (∫ _ in V,d ∂μ) ≤ ∫ x in V,min 1 (fairFiniteRankLogTwo R x*d) ∂μ := by
    apply integral_mono_ae (integrable_const d)
      (threshold_real_bounded_integrable _ (measurable_const.min
        ((fairFiniteRankLogTwo_measurable hM).mul measurable_const))
        (fun x => ⟨le_min zero_le_one (mul_nonneg (fairFiniteRankLogTwo_nonneg x) hd0),min_le_left _ _⟩))
    filter_upwards [ae_restrict_mem hV] with x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hX : 1 ≤ fairFiniteRankLogTwo R x := by
      rw [fairFiniteRankLogTwo_spec hR hn]
      apply (le_div_iff₀ hLog).mpr
      rw [one_mul]
      apply Real.log_le_log (by norm_num)
      exact_mod_cast Nat.le_add_left 2 n
    change d ≤ min 1 (fairFiniteRankLogTwo R x*d)
    exact le_min hd1 (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hX hd0)
  rw [fairCoinD1_is_linearRankAllocation, ←ht, ←hh]
  apply hLower.trans
  apply le_csSup (linearRankAllocation_bdd _ _ (fairFiniteRankLogTwo_measurable hM)
    fairFiniteRankLogTwo_nonneg _)
  exact ⟨fun _ =>d,measurable_const,fun _=>⟨hd0,hd1⟩,by rw [hh,ht]; exact min_le_right _ _,rfl⟩

theorem distributedOddsRealRate_le_range (σ : Measure ℝ) [IsProbabilityMeasure σ]
    {B z : ℝ} (hz : 0 < z) (hσ : σ (Icc (0:ℝ) B)ᶜ = 0) :
    distributedOddsRealRate σ B z ≤ B := by
  have hB : 0 ≤ B := by
    by_contra! hB
    rw [Icc_eq_empty (not_le.mpr hB),compl_empty,measure_univ] at hσ
    exact one_ne_zero hσ
  unfold distributedOddsRealRate
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hB)
  rw [distributedOddsRate_eq_translation_dual σ hz hσ]
  apply sSup_le
  rintro _ ⟨w,f,_,_,_,hf,_,rfl⟩
  exact ENNReal.ofReal_le_ofReal (hf w).2

theorem nonnegative_linear_bounded_global_min {f : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hG : ∀ x>0,f x≤B) (hF : RateAtZero f id) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ x>0,f x ≤ C*min 1 x := by
  obtain ⟨K,hK,δ,hδ,hF⟩ := hF
  let C := max B (max K (B/δ))
  have hC : 0 ≤ C := hB.trans (le_max_left _ _)
  exact ⟨C,hC,fun x hx => by
    have hC0 : B ≤ C := le_max_left _ _
    have hC1 : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC2 : B/δ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    rcases le_or_gt 1 x with h1|h1
    · rw [min_eq_left h1,mul_one]; exact (hG x hx).trans hC0
    rw [min_eq_right h1.le]
    rcases lt_or_ge x δ with hd|hd
    · exact (hF x ⟨hx,hd⟩).trans (mul_le_mul_of_nonneg_right hC1 hx.le)
    exact (hG x hx).trans (((div_le_iff₀ hδ).mp hC2).trans
      (mul_le_mul_of_nonneg_left hd hC))⟩

theorem distributedFiniteRate_le_min_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {R : ℕ → Set X} {σ : Measure ℝ} {B C : ℝ}
    (hG : ∀ z>0,distributedOddsRealRate σ B z ≤ C*min 1 z)
    {ε : ℝ} (hε : 0<ε) :
    distributedFiniteRateTerm μ R σ B ε ≤ C*min (μ.real (fairFiniteRankPart R)) ε := by
  let s := μ.real (fairFiniteRankPart R)
  change (if s=0 then 0 else s*distributedOddsRealRate σ B (ε/s)) ≤ C*min s ε
  split_ifs with hs
  · rw [hs,min_eq_left hε.le,mul_zero]
  have hs' : 0<s := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hs)
  calc
    s*distributedOddsRealRate σ B (ε/s) ≤ s*(C*min 1 (ε/s)) :=
      mul_le_mul_of_nonneg_left (hG _ (div_pos hε hs')) hs'.le
    _ = C*min s ε := by
      rw [mul_left_comm, mul_min_of_nonneg _ _ hs'.le,mul_one,mul_div_cancel₀ _ hs]

#print axioms oddsDistributedAllocation_ge_min_mass
#print axioms distributedOddsRealRate_le_range
#print axioms nonnegative_linear_bounded_global_min
#print axioms distributedFiniteRate_le_min_mass
theorem normalizedLebesgueOdds_global_linear_bound {B : ℝ} (hB : 0<B) {E : Set ℝ}
    (hE : E ⊆ Ioc (0:ℝ) B) (h0 : 0<(volume : Measure ℝ) E) :
    ∃ C : ℝ,0≤C ∧ ∀ z>0,distributedOddsRealRate (normalizedLebesgueOdds E) B z≤C*min 1 z := by
  have hF : (volume : Measure ℝ) E≠⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (hE.trans Ioc_subset_Icc_self))
  letI := normalizedLebesgueOdds_probability E h0 hF
  exact nonnegative_linear_bounded_global_min hB.le
    (fun _ hz => distributedOddsRealRate_le_range _ hz (normalizedLebesgueOdds_supported hE))
    (normalizedLebesgueOdds_path_linear hB hE h0)

def printedLebesgueOddsConstant (B : ℝ) (E : Set ℝ) (hB : 0<B)
    (hE : E ⊆ Ioc (0:ℝ) B) (h0 : 0<(volume : Measure ℝ) E) : ℝ :=
  let σ := normalizedLebesgueOdds E
  let hF : (volume : Measure ℝ) E≠⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (hE.trans Ioc_subset_Icc_self))
  let b₀ := Classical.choose (odds_positive_anchor_band σ (normalizedLebesgueOdds_positive hE h0 hF))
  let L := Classical.choose (normalizedLebesgueOdds_global_linear_bound hB hE h0)
  let k := 2/(σ.real (Icc b₀ B))
  oddsUpperConstant₁ B b₀ k+oddsUpperConstant₂ B b₀ k*L

def printedLebesgueLogBound (E : Set ℝ) : ℝ := max 1 (sSup E)

theorem printedLebesgueLogBound_pos (E : Set ℝ) : 0<printedLebesgueLogBound E :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem printedLebesgueLogBound_covers {E : Set ℝ} (hE : E⊆Ioi (0:ℝ)) (hBd : BddAbove E) :
    E⊆Ioc (0:ℝ) (printedLebesgueLogBound E) :=
  fun _ ht=>⟨hE ht,(le_csSup hBd ht).trans (le_max_right _ _)⟩

def printedLebesguePriorConstant (E : Set ℝ) (hE : E⊆Ioi (0:ℝ)) (hBd : BddAbove E)
    (h0 : 0<(volume : Measure ℝ) E) : ℝ :=
  printedLebesgueOddsConstant (printedLebesgueLogBound E) E
    (printedLebesgueLogBound_pos E) (printedLebesgueLogBound_covers hE hBd) h0
universe us ux uy
variable {S : Type us} {X : Type ux} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X] [Nonempty Y]
variable {P : Y → Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {p : S → X} {μ : Measure X} [IsProbabilityMeasure μ]

theorem odds_all_lebesgue_at_exact_rank
    (hp : Measurable p) (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hR : Antitone R)
    (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    {B : ℝ} (hB : 0<B) {E : Set ℝ} (hE : E⊆Ioc (0:ℝ) B)
    (_hMeas : NullMeasurableSet E (volume : Measure ℝ)) (h0 : 0<(volume : Measure ℝ) E) :
    let C := printedLebesgueOddsConstant B E hB hE h0
    0<C ∧ ∀ strict : Bool,
      let h := (μ (⋂ n,R n)).toReal
      let D (ε : ℝ) := sSup (oddsDistributedAllocationSet μ R ε)
      let A := oddsAllModulus hp P μ R strict
      let A_E := oddsDistributedModulus hp P μ R strict (normalizedLebesgueOdds E)
      (∀ ε>0,max h ((Real.log 2/16)*D ε) ≤ A ε ∧ A ε≤A_E ε ∧ A_E ε≤h+C*D ε) ∧
      Tendsto A (𝓝[>] (0:ℝ)) (𝓝 h) ∧ Tendsto A_E (𝓝[>] (0:ℝ)) (𝓝 h) := by
  let σ := normalizedLebesgueOdds E
  have hF : (volume : Measure ℝ) E≠⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (hE.trans Ioc_subset_Icc_self))
  letI : IsProbabilityMeasure σ := normalizedLebesgueOdds_probability E h0 hF
  have hσ : σ (Icc (0:ℝ) B)ᶜ=0 := normalizedLebesgueOdds_supported hE
  let b₀ := Classical.choose (odds_positive_anchor_band σ (normalizedLebesgueOdds_positive hE h0 hF))
  obtain ⟨hb₀,hPos⟩ := Classical.choose_spec (odds_positive_anchor_band σ
    (normalizedLebesgueOdds_positive hE h0 hF))
  let L := Classical.choose (normalizedLebesgueOdds_global_linear_bound hB hE h0)
  obtain ⟨hL,hLB⟩ := Classical.choose_spec (normalizedLebesgueOdds_global_linear_bound hB hE h0)
  let k := 2/(σ.real (Icc b₀ B))
  let C₁ := oddsUpperConstant₁ B b₀ k
  let C₂ := oddsUpperConstant₂ B b₀ k
  have hC₁ : 0<C₁ := zero_lt_one.trans_le (le_max_left _ _)
  have hC₂ : 0≤C₂ := by dsimp [C₂,oddsUpperConstant₂,k]; positivity
  let C := C₁ + C₂*L
  have hC : 0<C := add_pos_of_pos_of_nonneg hC₁ (mul_nonneg hC₂ hL)
  refine ⟨hC,fun strict=>?_⟩
  dsimp only
  let h := (μ (⋂ n,R n)).toReal
  let D (ε : ℝ) := sSup (oddsDistributedAllocationSet μ R ε)
  let A := oddsAllModulus hp P μ R strict
  let A_E := oddsDistributedModulus hp P μ R strict σ
  have hEst (ε : ℝ) (hε : 0<ε) :
      max h ((Real.log 2/16)*D ε) ≤ A ε ∧ A ε≤A_E ε ∧ A_E ε≤h+C*D ε := by
    refine ⟨max_le (oddsAll_infinite_rank_lower hp hP hFull hLevel strict hε)
      (oddsAll_rank_allocation_lower hp hP hFull hR hLevel z strict hε.le),
      oddsAll_le_distributed hp hP strict σ ε,?_⟩
    have hUpper := odds_distributed_modulus_upper hp hP hFull hLevel hR z strict σ hb₀ hPos hσ hε
    have hJ : distributedFiniteRateTerm μ R σ B ε≤L*D ε :=
      (distributedFiniteRate_le_min_mass μ hLB hε).trans
        (mul_le_mul_of_nonneg_left
          (oddsDistributedAllocation_ge_min_mass μ hR (fun n=>(hLevel n).1) hε.le) hL)
    exact hUpper.trans (by
      change h+C₁*D ε+C₂*distributedFiniteRateTerm μ R σ B ε≤h+C*D ε
      calc
        h+C₁*D ε+C₂*distributedFiniteRateTerm μ R σ B ε≤h+C₁*D ε+C₂*(L*D ε) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hJ hC₂) _
        _ = h+C*D ε := by dsimp [C]; ring)
  refine ⟨hEst,?_⟩
  have hD : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 0) := fairCoinD1_right_limit (fun n=>(hLevel n).1)
  have hHigh : Tendsto (fun ε=>h+C*D ε) (𝓝[>] (0:ℝ)) (𝓝 h) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hD)
  have hEv : ∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε := self_mem_nhdsWithin
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHigh
    · filter_upwards [hEv] with ε hε
      exact (le_max_left _ _).trans (hEst ε hε).1
    · filter_upwards [hEv] with ε hε
      exact (hEst ε hε).2.1.trans (hEst ε hε).2.2
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHigh
    · filter_upwards [hEv] with ε hε
      exact ((le_max_left _ _).trans (hEst ε hε).1).trans (hEst ε hε).2.1
    · filter_upwards [hEv] with ε hε
      exact (hEst ε hε).2.2

#print axioms odds_all_lebesgue_at_exact_rank
section PrintedPriorCost
universe ups upx upy
variable {S : Type ups} {X : Type upx} {Y : Type upy}
variable [MeasurableSpace S] [MeasurableSpace X] [Nonempty Y]
variable {P : Y→Measure S} [∀ i,IsFiniteMeasure (P i)]
variable {p : S→X} {μ : Measure X} [IsProbabilityMeasure μ]

def printedTwoPriorLogBound (b : ℝ) : ℝ := max (Real.log 2) (Real.log b)

def printedTwoPriorRate (b ε : ℝ) : ℝ :=
  twoLogDenominatorRate (printedCFDen (Real.log b/Real.log 2)) ε

def printedTwoPriorRankTerm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (R : ℕ→Set X) (b ε : ℝ) : ℝ :=
  let s := μ.real (fairFiniteRankPart R)
  if s=0 then 0 else s*printedTwoPriorRate b (ε/s)

def printedTwoPriorLowerConstant (b : ℝ) : ℝ :=
  pairedOddsLowerConstant (Real.log 2) (printedTwoPriorLogBound b)

def printedTwoPriorUpperConstant (b : ℝ) : ℝ :=
  pairedOddsUpperConstant (Real.log 2) (Real.log b) (printedTwoPriorLogBound b)

theorem printedTwoPriorRate_at_zero (b : ℝ) : printedTwoPriorRate b 0=0 := by
  simp [printedTwoPriorRate,twoLogDenominatorRate]

theorem printedTwoPriorRate_is_denominator_inf (b ε : ℝ) (hε : 0<ε)
    (hθ : IsPrintedIrrational (Real.log b/Real.log 2)) :
    printedTwoPriorRate b ε = min 1 (sInf {u : ℝ | ∃ n : ℕ,
      let q := (GenContFract.of (Real.log b/Real.log 2)).dens n
      0<q ∧ u=q*ε+1/q}) := by
  have hPos := (printedCF_exact _ hθ).2.1
  unfold printedTwoPriorRate twoLogDenominatorRate
  rw [ite_eq_left hε]
  congr 2
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    refine ⟨n,?_⟩
    rw [←printedCFDen_cast]
    exact ⟨by exact_mod_cast hPos n,rfl⟩
  · rintro ⟨n,_,hx⟩
    refine ⟨n,?_⟩
    change (printedCFDen (Real.log b/Real.log 2) n:ℝ)*ε+
      1/(printedCFDen (Real.log b/Real.log 2) n:ℝ)=x
    rw [printedCFDen_cast,hx]

/-- Theorem 12.4.2: same original measurable extension family and
same intrinsic rank levels for the simultaneous and two-odds tests.
All moduli are of actual encodings and actual affine comparisons. -/
theorem printed_cost_of_choosing_ones_prior
    (hp : Measurable p) (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ→Set X, Antitone R ∧
      (∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      let h := (μ (⋂ n,R n)).toReal
      let D (ε : ℝ) := sSup (oddsDistributedAllocationSet μ R ε)
      (∀ strict : Bool, oddsAllModulus hp P μ R strict 0=0) ∧
      (∀ (E : Set ℝ) (hE : E⊆Ioi (0:ℝ)) (hBd : BddAbove E),
        NullMeasurableSet E (volume : Measure ℝ) →
        ∀ h0 : 0<(volume : Measure ℝ) E,
        let C := printedLebesguePriorConstant E hE hBd h0
        0<C ∧ ∀ strict : Bool,
        let A := oddsAllModulus hp P μ R strict
        let A_E := oddsDistributedModulus hp P μ R strict (normalizedLebesgueOdds E)
        (∀ ε>0,max h ((Real.log 2/16)*D ε)≤A ε ∧ A ε≤A_E ε ∧ A_E ε≤h+C*D ε) ∧
        Tendsto A (𝓝[>] (0:ℝ)) (𝓝 h) ∧ Tendsto A_E (𝓝[>] (0:ℝ)) (𝓝 h) ∧ A_E 0=0) ∧
      (∀ b : ℝ,1<b→IsPrintedIrrational (Real.log b/Real.log 2) →
        let c := printedTwoPriorLowerConstant b
        let C := printedTwoPriorUpperConstant b
        let J := printedTwoPriorRankTerm μ R b
        0<c ∧ 0<C ∧ ∀ strict : Bool,
        let A := oddsPairModulus hp P μ R strict (Real.log 2) (Real.log b)
        (∀ ε>0,max h (max ((Real.log 2/16)*D ε) (c*J ε))≤A ε ∧
          A ε≤h+C*(D ε+J ε)) ∧ Tendsto A (𝓝[>] (0:ℝ)) (𝓝 h) ∧ A 0=0) := by
  obtain ⟨R,hR,hLevel,⟨z⟩⟩ := finiteSimplex_positive P hp μ hP hFull
  refine ⟨R,hR,hLevel,fun strict=>oddsAllModulus_exact_zero hp hP hFull hLevel strict,?_,?_⟩
  · intro E hE hBd hMeas h0
    let B := printedLebesgueLogBound E
    have hB := printedLebesgueLogBound_pos E
    have hExt := printedLebesgueLogBound_covers hE hBd
    have hF : (volume : Measure ℝ) E≠⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono (hExt.trans Ioc_subset_Icc_self))
    letI := normalizedLebesgueOdds_probability E h0 hF
    obtain ⟨hC,hAll⟩ := odds_all_lebesgue_at_exact_rank hp hP hFull hR hLevel z hB hExt hMeas h0
    refine ⟨hC,fun strict=>?_⟩
    obtain ⟨hEst,hA,hE'⟩ := hAll strict
    exact ⟨hEst,hA,hE',oddsDistributedModulus_ac_exact_zero hp hP hFull hLevel _
      (normalizedLebesgueOdds_absolutelyContinuous E) strict⟩
  · intro b hb hθ
    let a := Real.log 2
    let t := Real.log b
    let B := printedTwoPriorLogBound b
    let q := printedCFDen (t/a)
    let pn := printedCFNum (t/a)
    have ha : 0<a := Real.log_pos (by norm_num)
    have ha₁ : a≤1 := by
      simpa only [a,show (2:ℝ)-1=1 by norm_num] using
        (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    have ht : 0<t := Real.log_pos hb
    obtain ⟨hq₀,hq,hqM,hBig,hBez,hApp⟩ := printedCF_exact (t/a) hθ
    have hD := dense_pair_of_irrational_ratio ha hθ
    have haB : a≤B := le_max_left _ _
    have htB : t∈Icc (0:ℝ) B := ⟨ht.le,le_max_right _ _⟩
    obtain ⟨hc,hC,hAll⟩ := odds_pair_at_exact_rank_arithmetic hp hP hFull hR hLevel z
      ha ha₁ haB htB hq₀ hq hqM hBig hBez hApp
    refine ⟨hc,hC,fun strict=>?_⟩
    obtain ⟨hEst,hLim⟩ := hAll strict
    exact ⟨hEst,hLim,oddsPairModulus_exact_zero hp hP hFull hLevel strict hD⟩

#print axioms printedTwoPriorRate_is_denominator_inf
#print axioms printed_cost_of_choosing_ones_prior
end PrintedPriorCost
end
end InvariantsAndUniversality.MeasureGeometry
