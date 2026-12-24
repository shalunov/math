module
public import PrintedRandomTestingOdds
import all PrintedRandomTestingOdds
public import PrintedBrierSecondMomentEndpoint
import all PrintedBrierSecondMomentEndpoint

public section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
section LinearAllocationRates
universe ux
variable {X : Type ux} [MeasurableSpace X]
variable (ν : Measure X) [IsFiniteMeasure ν]
variable (r : X→ℝ) (hr : Measurable r) (hr0 : ∀ x,0≤r x)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

def linearRankAllocationSet (ν : Measure X) (r : X→ℝ) (ε : ℝ) : Set ℝ :=
  {a | ∃ d : X→ℝ,Measurable d ∧ (∀ x,d x∈Icc (0:ℝ) 1) ∧
    (∫ x,d x ∂ν)≤ε ∧ a=(∫ x,min 1 (r x*d x) ∂ν)}

noncomputable def linearRankAllocation (ν : Measure X) (r : X→ℝ) (ε : ℝ) : ℝ :=
  sSup (linearRankAllocationSet ν r ε)

theorem linearRankAllocation_zero_mem {ε : ℝ} (hε : 0≤ε) : 0∈linearRankAllocationSet ν r ε :=
  ⟨fun _=>0,measurable_const,fun _=>⟨le_rfl,zero_le_one⟩,by simpa using hε,by simp⟩

include hr hr0 in
theorem linearRankAllocation_bdd (ε : ℝ) : BddAbove (linearRankAllocationSet ν r ε) := by
  refine ⟨ν.real univ,fun z ⟨d,hd,hD,_,h⟩=>?_⟩
  rw [h]
  have hI : Integrable (fun x=>min 1 (r x*d x)) ν := threshold_real_bounded_integrable ν (measurable_const.min (hr.mul hd))
    (fun x=>⟨le_min zero_le_one (mul_nonneg (hr0 x) (hD x).1),min_le_left _ _⟩)
  simpa only [integral_const,smul_eq_mul,mul_one] using integral_mono hI (integrable_const (1:ℝ)) (fun _=>min_le_left _ _)

include hr hr0 in
theorem linearRankAllocation_nonneg {ε : ℝ} (hε : 0≤ε) : 0≤linearRankAllocation ν r ε :=
  le_csSup (linearRankAllocation_bdd ν r hr hr0 _) (linearRankAllocation_zero_mem ν r hε)

include hr hr0 in
theorem linearRankAllocation_cut_upper (ε t : ℝ) (hε : 0≤ε) (ht : 0≤t)
    (A : Set X) (hA : MeasurableSet A) (hCut : ∀ᵐ x ∂ν,(x ∉ A) → (r x ≤ t)) :
    linearRankAllocation ν r ε≤t*ε+ν.real A := by
  apply csSup_le ⟨0,linearRankAllocation_zero_mem ν r hε⟩
  rintro _ ⟨d,hd,hD,hb,rfl⟩
  have hI : Integrable (fun x=>min 1 (r x*d x)) ν :=
    threshold_real_bounded_integrable ν (measurable_const.min (hr.mul hd))
      (fun x=>⟨le_min zero_le_one (mul_nonneg (hr0 x) (hD x).1),min_le_left _ _⟩)
  have hId := (threshold_real_bounded_integrable ν hd hD).const_mul t
  have hInd : Integrable (A.indicator (fun _=>(1:ℝ))) ν := (integrable_const _).indicator hA
  have h := integral_mono_ae hI (hId.add hInd) (by
    filter_upwards [hCut] with x hx
    change min 1 (r x*d x)≤t*d x+A.indicator (fun _=>(1:ℝ)) x
    by_cases hmem : x∈A
    · rw [Set.indicator_of_mem hmem]
      exact (min_le_left _ _).trans (by linarith [mul_nonneg ht (hD x).1])
    · rw [Set.indicator_of_notMem hmem,add_zero]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (hx hmem) (hD x).1))
  change (∫ x,min 1 (r x*d x) ∂ν)≤∫ x,t*d x+A.indicator (fun _=>(1:ℝ)) x ∂ν at h
  rw [integral_add hId hInd,integral_const_mul,integral_indicator hA,integral_const,
    measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hb ht) le_rfl)

include hr hr0 in
theorem linearRankAllocation_tail_upper (ε t : ℝ) (hε : 0≤ε) (ht : 0≤t) :
    linearRankAllocation ν r ε≤t*ε+quadraticRankTail ν r t :=
  linearRankAllocation_cut_upper ν r hr hr0 ε t hε ht {x | t≤r x}
    (measurableSet_le measurable_const hr) (ae_of_all _ fun _ h=>(lt_of_not_ge h).le)

include hr hr0 in
theorem linearRankAllocation_tail_lower {t : ℝ} (ht : 1≤t) :
    quadraticRankTail ν r t≤linearRankAllocation ν r (quadraticRankTail ν r t/t) := by
  let A := {x : X | t≤r x}
  let d := A.indicator (fun _=>(1/t : ℝ))
  have hA : MeasurableSet A := measurableSet_le measurable_const hr
  have hT : 0<t := zero_lt_one.trans_le ht
  have hd : Measurable d := measurable_const.indicator hA
  have hD (x : X) : d x∈Icc (0:ℝ) 1 := by
    by_cases hx : x∈A
    · have he : (1:ℝ)/t∈Icc 0 1 := ⟨by positivity,(div_le_iff₀ hT).2 (by simpa using ht)⟩
      simpa [d,hx] using he
    · simp [d,hx]
  apply le_csSup (linearRankAllocation_bdd ν r hr hr0 _)
  refine ⟨d,hd,hD,?_,?_⟩
  · unfold d
    rw [integral_indicator hA,integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul]
    exact le_of_eq (by simp [quadraticRankTail,A,measureReal_def,div_eq_mul_inv])
  · have he : (fun x=>min 1 (r x*d x))=A.indicator (fun _=> (1:ℝ)) := by
      funext x
      by_cases hx : x∈A
      · simp only [d,Set.indicator_of_mem hx]
        exact min_eq_left (by
          change t≤r x at hx
          rw [mul_one_div]
          exact (le_div_iff₀ hT).2 (by simpa using hx))
      · simp [d,hx]
    rw [he,integral_indicator hA,integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
    rfl

#print axioms linearRankAllocation_tail_upper
#print axioms linearRankAllocation_tail_lower
def EssentiallyUpperBoundedRank (ν : Measure X) (r : X→ℝ) : Prop :=
  ∃ C : ℝ,0≤C ∧ ∀ᵐ x ∂ν,r x≤C

include hr hr0 in
theorem linearRank_lipschitz_iff :
    RateAtZero (linearRankAllocation ν r) id ↔ EssentiallyUpperBoundedRank ν r := by
  constructor
  · rintro ⟨C,hC,δ,hδ,hRate⟩
    let M := ν.real univ
    let t := max (C+1) (1+M/δ)
    have ht : 1≤t := (by linarith : 1≤C+1).trans (le_max_left _ _)
    have ht' : 0<t := zero_lt_one.trans_le ht
    have hCT : C<t := (by linarith : C<C+1).trans_le (le_max_left _ _)
    have hT : M/δ<t :=
      (by linarith : M/δ<1+M/δ).trans_le (le_max_right _ _)
    let u := quadraticRankTail ν r t
    have hu : 0≤u := quadraticRankTail_nonneg ν r t
    have hδ' : u/t<δ := (div_lt_iff₀ ht').2
      ((quadraticRankTail_le_mass ν r t).trans_lt (by simpa only [mul_comm t δ] using (div_lt_iff₀ hδ).1 hT))
    have hu0 : u=0 := by
      by_contra! h0
      have hPu := lt_of_le_of_ne hu (Ne.symm h0)
      have h := (linearRankAllocation_tail_lower ν r hr hr0 ht).trans
        (hRate _ ⟨div_pos hPu ht',hδ'⟩)
      change u≤C*(u/t) at h
      rw [←mul_div_assoc] at h
      have h' := (le_div_iff₀ ht').mp h
      nlinarith [mul_pos hPu (sub_pos.2 hCT)]
    have he : ν {x | t≤r x}=0 :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp hu0
    have hA : ∀ᵐ x ∂ν,¬t≤r x := by
      rw [ae_iff]
      simpa only [not_not] using he
    exact ⟨t,ht'.le,hA.mono (fun _ hx=>(lt_of_not_ge hx).le)⟩
  · rintro ⟨t,ht,hb⟩
    refine ⟨t+1,by linarith,1,zero_lt_one,?_⟩
    intro ε hε
    have he := linearRankAllocation_cut_upper ν r hr hr0 ε t hε.1.le ht ∅ MeasurableSet.empty
      (hb.mono (fun _ h _=>h))
    change _≤(t+1)*ε
    refine (by simpa using he : linearRankAllocation ν r ε≤t*ε).trans ?_
    nlinarith [hε.1]

theorem linearRank_power_cancel {u t a C : ℝ} (hu : 0<u) (ht : 0<t) (ha : a<1)
    (h : u≤C*(u/t)^a) :
    t^(a/(1-a))*u≤C^(1/(1-a)) := by
  have hh : u≤C*(u/(Real.sqrt t)^2)^a := by simpa only [Real.sq_sqrt ht.le] using h
  have he : (Real.sqrt t)^(2*a/(1-a))=t^(a/(1-a)) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul ht.le]
    congr 1
    ring
  rw [←he]
  exact quadraticRank_power_cancel hu (Real.sqrt_pos.2 ht) ha hh

include hr hr0 in
theorem linearRank_power_necessity {a : ℝ} (ha : 0<a) (ha1 : a<1)
    (hRate : RateAtZero (linearRankAllocation ν r) (fun ε=>ε^a)) :
    WeakRankMoment ν r (a/(1-a)) := by
  obtain ⟨C,hC,δ,hδ,hb⟩ := hRate
  let p := a/(1-a)
  let M := ν.real univ
  let s := 1+M/δ
  have h1 : 0<1-a := sub_pos.mpr ha1
  have hp : 0≤p := by dsimp [p]; positivity
  have hM : 0≤M := ENNReal.toReal_nonneg
  have hs : 1≤s := by dsimp [s]; linarith [div_nonneg hM hδ.le]
  refine ⟨max (s^p*M) (C^(1/(1-a))),le_max_of_le_left
    (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs) _) hM),?_⟩
  intro t ht
  have hT : 0<t := zero_lt_one.trans_le ht
  let u := quadraticRankTail ν r t
  have hu : 0≤u := quadraticRankTail_nonneg ν r _
  by_cases hts : t≤s
  · exact (mul_le_mul (Real.rpow_le_rpow hT.le hts hp) (quadraticRankTail_le_mass ν r t)
      hu (Real.rpow_nonneg (zero_le_one.trans hs) _)).trans (le_max_left _ _)
  · by_cases h0 : u=0
    · change t^p*u≤_
      rw [h0,mul_zero]
      exact le_max_of_le_left (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs) _) hM)
    · have hu' : 0<u := lt_of_le_of_ne hu (Ne.symm h0)
      have hTs : M/δ<t := (by linarith : M/δ<s).trans (lt_of_not_ge hts)
      have hd : u/t<δ := (div_lt_iff₀ hT).2
        ((quadraticRankTail_le_mass ν r t).trans_lt (by simpa only [mul_comm t δ] using (div_lt_iff₀ hδ).mp hTs))
      have hh := (linearRankAllocation_tail_lower ν r hr hr0 ht).trans (hb _ ⟨div_pos hu' hT,hd⟩)
      exact (linearRank_power_cancel hu' hT ha1 hh).trans (le_max_right _ _)

include hr hr0 in
theorem linearRank_power_sufficiency {a : ℝ} (_ha : 0<a) (ha1 : a<1)
    (hM : WeakRankMoment ν r (a/(1-a))) :
    RateAtZero (linearRankAllocation ν r) (fun ε=>ε^a) := by
  let p := a/(1-a)
  have h1 : 0<1-a := sub_pos.mpr ha1
  obtain ⟨K,hK0,hK⟩ := hM
  refine ⟨1+K,by linarith,1,zero_lt_one,?_⟩
  intro ε hε
  have he0 : 0<ε := hε.1
  let t := ε^(a-1)
  have ht : 1≤t := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he0 hε.2.le (by linarith)
  have htp : 0<t := zero_lt_one.trans_le ht
  have hTail : quadraticRankTail ν r t≤K*ε^a := by
    have he : quadraticRankTail ν r t≤K/t^p :=
      (le_div_iff₀ (Real.rpow_pos_of_pos htp p)).2
        ((mul_comm _ _).trans_le (hK t ht))
    have hExp : (a-1)*p=-a := by
      dsimp [p]
      field_simp
      ring
    have he' : t^p=(ε^a)⁻¹ := by
      dsimp [t]
      rw [←Real.rpow_mul he0.le,hExp,Real.rpow_neg he0.le]
    rw [he',div_inv_eq_mul] at he
    exact he
  have hRate := (linearRankAllocation_tail_upper ν r hr hr0 ε t he0.le htp.le).trans
    (add_le_add le_rfl hTail)
  have he : t*ε=ε^a := by
    dsimp [t]
    calc
      ε^(a-1)*ε = ε^(a-1)*ε^(1:ℝ) := by rw [Real.rpow_one]
      _ = ε^a := by rw [←Real.rpow_add he0,show a-1+1=a by ring]
  rw [he] at hRate
  exact hRate.trans_eq (by ring)

include hr hr0 in
theorem linearRank_weak_power_iff {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    RateAtZero (linearRankAllocation ν r) (fun ε=>ε^a) ↔
      WeakRankMoment ν r (a/(1-a)) :=
  ⟨linearRank_power_necessity ν r hr hr0 ha ha1,linearRank_power_sufficiency ν r hr hr0 ha ha1⟩

#print axioms linearRank_lipschitz_iff
#print axioms linearRank_weak_power_iff

end LinearAllocationRates

section PrintedLinearRankModel
universe ub
variable {B : Type ub} [MeasurableSpace B]
variable (μ : Measure B) [IsFiniteMeasure μ] {R : ℕ→Set B}
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1450000

theorem fairCoinD1_is_linearRankAllocation (ε : ℝ) :
    sSup (oddsDistributedAllocationSet μ R ε)=
      linearRankAllocation (μ.restrict (fairFiniteRankPart R)) (fairFiniteRankLogTwo R) ε := by
  unfold oddsDistributedAllocationSet linearRankAllocation linearRankAllocationSet
  rfl

def fairRankEssentiallyBounded (μ : Measure B) (R : ℕ→Set B) : Prop := ∃ n : ℕ,μ (R n)=0

theorem fairRankEssentiallyBounded_iff_logpatch (hR : Antitone R) (hM : ∀ n,MeasurableSet (R n)) :
    fairRankEssentiallyBounded μ R ↔
      μ (⋂ n,R n)=0 ∧ EssentiallyUpperBoundedRank (μ.restrict (fairFiniteRankPart R)) (fairFiniteRankLogTwo R) := by
  let V := fairFiniteRankPart R
  let U := ⋂ n,R n
  let ν := μ.restrict V
  let L := fairFiniteRankLogTwo R
  have hV : MeasurableSet V := MeasurableSet.iUnion (fun m=>(hM _).diff (hM _))
  have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨measure_mono_null (iInter_subset R N) hN,?_⟩
    let C := Real.log ((N+2:ℕ):ℝ)/Real.log 2
    have hC : 0≤C := div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤N+2 by omega))) hLog.le
    refine ⟨C,hC,?_⟩
    have hNull : ∀ᵐ x ∂ν,x∉R N := by
      rw [ae_iff]
      simp only [not_not]
      exact le_antisymm ((Measure.restrict_le_self (μ:=μ) (s:=V) (R N)).trans_eq hN) zero_le
    filter_upwards [hNull,ae_restrict_mem hV] with x hx hVx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hVx
    have hmn : m+2<N := by
      by_contra! hn
      exact hx (hR hn hm.1)
    rw [fairFiniteRankLogTwo_spec hR hm]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by exact_mod_cast (show m+2≤N+2 by omega))) hLog.le
  · rintro ⟨hU,C,hC,hB⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (C*Real.log 2))
    let N := n+2
    have hN : Real.exp (C*Real.log 2)<(N:ℝ) :=
      hn.trans_le (by exact_mod_cast (show n≤N by dsimp [N]; omega))
    have hRb : ∀ᵐ x ∂ν,x∉R N := by
      filter_upwards [hB,ae_restrict_mem hV] with x hx hv hRN
      obtain ⟨m,hm⟩ := mem_iUnion.mp hv
      have hmn : N≤m+2 := by
        by_contra! hN'
        exact hm.2 (hR (by omega : m+3≤N) hRN)
      have hu : C<L x := by
        change C<fairFiniteRankLogTwo R x
        rw [fairFiniteRankLogTwo_spec hR hm]
        apply (lt_div_iff₀ hLog).2
        have ht : Real.exp (C*Real.log 2)<((m+2:ℕ):ℝ) := hN.trans_le (by exact_mod_cast hmn)
        have hh := Real.log_lt_log (Real.exp_pos _) ht
        rwa [Real.log_exp] at hh
      exact (not_lt_of_ge hx) hu
    have hN0 : ν (R N)=0 := by
      rw [ae_iff] at hRb
      simpa only [not_not,Set.ofPred_mem_eq] using hRb
    change (μ.restrict V) (R N)=0 at hN0
    rw [Measure.restrict_apply (hM N)] at hN0
    refine ⟨N,measure_mono_null ?_ (measure_union_null hN0 hU)⟩
    intro x hx
    have h₂ := hR (by dsimp [N]; omega : 2≤N) hx
    have hh : x∈V∪U := ((fairFiniteRankPart_join_infinite hR).symm ▸ h₂)
    rcases hh with hVx|hUx
    · exact Or.inl ⟨hx,hVx⟩
    · exact Or.inr hUx

#print axioms fairRankEssentiallyBounded_iff_logpatch
end PrintedLinearRankModel

section LinearScaledRates
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

theorem rateAtZero_add_iff (f g d : ℝ→ℝ) (hf : ∀ x>0,0≤f x)
    (hg : ∀ x>0,0≤g x) :
    RateAtZero (fun x=>f x+g x) d ↔ RateAtZero f d ∧ RateAtZero g d := by
  constructor
  · rintro ⟨C,hC,δ,hδ,h⟩
    exact ⟨⟨C,hC,δ,hδ,fun x hx=>(le_add_of_nonneg_right (hg x hx.1)).trans (h x hx)⟩,
      ⟨C,hC,δ,hδ,fun x hx=>(le_add_of_nonneg_left (hf x hx.1)).trans (h x hx)⟩⟩
  · rintro ⟨⟨C,hC,δ,hδ,h⟩,D,hD,γ,hγ,k⟩
    refine ⟨C+D,by positivity,min δ γ,lt_min hδ hγ,?_⟩
    intro ε hε
    exact (add_le_add (h ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩)
      (k ε ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩)).trans_eq (by ring)

theorem rateAtZero_scaled_power_iff (f : ℝ→ℝ) (s a : ℝ) (hs : 0<s) :
    RateAtZero (fun ε=>s*f (ε/s)) (fun ε=>ε^a) ↔ RateAtZero f (fun ε=>ε^a) := by
  constructor
  · rintro ⟨C,hC,δ,hδ,h⟩
    refine ⟨C*s^a/s,by positivity,δ/s,by positivity,?_⟩
    intro z hz
    have hz' : s*z∈Ioo (0:ℝ) δ := ⟨mul_pos hs hz.1,by
      simpa only [mul_comm s z] using (lt_div_iff₀ hs).mp hz.2⟩
    have hZ := h (s*z) hz'
    change s*f ((s*z)/s)≤C*(s*z)^a at hZ
    rw [mul_comm s z,mul_div_cancel_right₀ _ hs.ne',Real.mul_rpow hz.1.le hs.le] at hZ
    refine ((le_div_iff₀ hs).2 ((mul_comm (f z) s).trans_le hZ)).trans_eq ?_
    ring
  · rintro ⟨C,hC,δ,hδ,h⟩
    refine ⟨s*C/(s^a),by positivity,s*δ,by positivity,?_⟩
    intro ε hε
    have hZ := h (ε/s) ⟨div_pos hε.1 hs,(div_lt_iff₀ hs).2
      (by simpa only [mul_comm s δ] using hε.2)⟩
    change s*f (ε/s)≤_
    refine (mul_le_mul_of_nonneg_left hZ hs.le).trans_eq ?_
    change s*(C*(ε/s)^a)=s*C/s^a*ε^a
    rw [Real.div_rpow hε.1.le hs.le]
    ring

#print axioms rateAtZero_scaled_power_iff
end LinearScaledRates

section DistributedRankRateCorollaries
universe us ub uy
variable {S : Type us} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B] [Nonempty Y]
variable {P : Y→Measure S} [∀ i,IsFiniteMeasure (P i)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsUniversality.MeasureGeometry.OddsSubgroups
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1700000

noncomputable def distributedOddsRealRate (σ : Measure ℝ) (b z : ℝ) : ℝ :=
  (distributedOddsRate σ b (ENNReal.ofReal z)).toReal

theorem distributedFiniteRate_rateAtZero_iff (μ : Measure B) [IsFiniteMeasure μ] {R : ℕ→Set B}
    (σ : Measure ℝ) (b a : ℝ) :
    RateAtZero (distributedFiniteRateTerm μ R σ b) (fun ε=>ε^a) ↔
      μ (fairFiniteRankPart R)=0 ∨ RateAtZero (distributedOddsRealRate σ b) (fun ε=>ε^a) := by
  let s := μ.real (fairFiniteRankPart R)
  have hs : 0≤s := ENNReal.toReal_nonneg
  have hZ : s=0 ↔ μ (fairFiniteRankPart R)=0 :=
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top
  by_cases h0 : s=0
  · have he : distributedFiniteRateTerm μ R σ b=(fun _ : ℝ=>0) := by
      funext ε
      exact ite_eq_left h0
    rw [he, hZ.mp h0]
    exact ⟨fun _=>Or.inl rfl,fun _=>⟨1,zero_lt_one,1,zero_lt_one,fun ε hε=>by
      simp only [one_mul]; exact Real.rpow_nonneg hε.1.le _⟩⟩
  · have he : distributedFiniteRateTerm μ R σ b=(fun ε=>s*distributedOddsRealRate σ b (ε/s)) := by
      funext ε
      exact ite_eq_right h0
    rw [he,rateAtZero_scaled_power_iff _ _ _ (lt_of_le_of_ne hs (Ne.symm h0))]
    exact ⟨Or.inr,fun h=>h.resolve_left (fun he=>h0 (hZ.mpr he))⟩

theorem printed_distributed_rank_rate_corollaries (hp : Measurable p)
    (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {b : ℝ} (hb : 0<b)
    (hσ : σ (Icc (0:ℝ) b)ᶜ=0) (hσPos : 0<σ (Ioc (0:ℝ) b)) :
    ∃ R : ℕ→Set B,Antitone R ∧
      (∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∀ strict : Bool,
      (Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (oddsDistributedModulus hp P μ R strict σ) id ↔
        fairRankEssentiallyBounded μ R ∧
          (μ (fairFiniteRankPart R)=0 ∨
            Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (distributedOddsRealRate σ b) id)) ∧
      (∀ a : ℝ,0<a → a<1 →
        (Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (oddsDistributedModulus hp P μ R strict σ) (fun ε=>ε^a) ↔
          (μ (⋂ n,R n)=0 ∧ fairRankWeakMomentFinite μ R (a/(1-a))) ∧
            (μ (fairFiniteRankPart R)=0 ∨
              Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (distributedOddsRealRate σ b) (fun ε=>ε^a)))) := by
  obtain ⟨_,_,_,_,hc,hK,R,hR,hLevel,hRate⟩ := printed_random_testing_odds hp hP hFull σ hb hσ hσPos
  let V := fairFiniteRankPart R
  let ν := μ.restrict V
  let r := fairFiniteRankLogTwo R
  have hRM : ∀ n,MeasurableSet (R n) := fun n=>(hLevel n).1
  have hr : Measurable r := fairFiniteRankLogTwo_measurable hRM
  have hr0 : ∀ x,0≤r x := fairFiniteRankLogTwo_nonneg
  have hZ : (μ (⋂ n,R n)).toReal=0 ↔ μ (⋂ n,R n)=0 :=
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top
  refine ⟨R,hR,hLevel,fun strict=>?_⟩
  let A := oddsDistributedModulus hp P μ R strict σ
  let h := (μ (⋂ n,R n)).toReal
  let c := oddsDistributedLowerConstant b
  let K := oddsDistributedUpperConstant σ b hσPos
  let D := linearRankAllocation ν r
  let J := distributedFiniteRateTerm μ R σ b
  have hBn (x : ℝ) (hx : 0<x) : max h (c*(D x+J x))≤A x ∧ A x≤h+K*(D x+J x) := by
    obtain ⟨h₁,h₂,h₃⟩ := hRate strict x hx
    rw [fairCoinD1_is_linearRankAllocation] at h₂ h₃
    have hcc : c*(D x+J x)≤c*(h+D x+J x) :=
      mul_le_mul_of_nonneg_left (by dsimp [h]; linarith [ENNReal.toReal_nonneg (a:=μ (⋂ n,R n))]) hc.le
    exact ⟨max_le h₁ (hcc.trans h₂),h₃⟩
  have hA (ε : ℝ) (_hε : 0<ε) : 0≤A ε := oddsDistributedModulus_nonneg hp strict σ ε
  have hD (ε : ℝ) (hε : 0<ε) : 0≤D ε := linearRankAllocation_nonneg ν r hr hr0 hε.le
  have hJ (ε : ℝ) (_hε : 0<ε) : 0≤J ε := distributedFiniteRateTerm_nonneg R σ b ε
  have hS (a : ℝ) (ha : 0<a) :
      Asymptotics.IsBigO (𝓝[>] (0:ℝ)) A (fun ε=>ε^a) ↔
        (h=0 ∧ RateAtZero D (fun ε=>ε^a)) ∧
          (μ V=0 ∨ Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (distributedOddsRealRate σ b) (fun ε=>ε^a)) := by
    have hPow : Tendsto (fun x : ℝ=>x^a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [ContinuousWithinAt,Real.zero_rpow ha.ne'] using
        ((Real.continuous_rpow_const ha.le).continuousAt.continuousWithinAt :
          ContinuousWithinAt (fun x : ℝ=>x^a) (Ioi 0) 0)
    rw [←nonnegative_rate_iff_bigO A (fun x=>x^a) hA (fun x hx=>Real.rpow_nonneg hx.le a),
      quadraticRate_sandwich ENNReal.toReal_nonneg hc hK (fun x hx=>Real.rpow_nonneg hx.le a) hPow hBn,
      rateAtZero_add_iff D J _ hD hJ]
    change (h=0 ∧ RateAtZero D (fun ε=>ε^a) ∧ RateAtZero J (fun ε=>ε^a)) ↔ _
    rw [distributedFiniteRate_rateAtZero_iff μ σ b a,
      nonnegative_rate_iff_bigO (distributedOddsRealRate σ b) (fun ε=>ε^a)
        (fun _ _=>ENNReal.toReal_nonneg) (fun x hx=>Real.rpow_nonneg hx.le a),and_assoc]
  constructor
  · have h1 := hS 1 zero_lt_one
    simp only [Real.rpow_one] at h1
    change (A =O[𝓝[>] (0:ℝ)] fun ε=>ε) ↔ _
    rw [h1]
    change ((_ ∧ RateAtZero (linearRankAllocation ν r) id) ∧ _) ↔ _
    rw [linearRank_lipschitz_iff ν r hr hr0,hZ,fairRankEssentiallyBounded_iff_logpatch μ hR hRM]
    rfl
  · intro a ha ha1
    rw [hS a ha]
    change ((_ ∧ RateAtZero (linearRankAllocation ν r) (fun ε=>ε^a)) ∧ _) ↔ _
    rw [linearRank_weak_power_iff ν r hr hr0 ha ha1,hZ,fairRankWeakMoment_iff_allocation μ R hRM]

#print axioms printed_distributed_rank_rate_corollaries
end DistributedRankRateCorollaries
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments
open scoped BigOperators
noncomputable section
variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
theorem odds_finite_rank_tags_gain_linear_weighted {p : S→X} (hp : Measurable p)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : X→ℝ) (hν : Measurable ν)
    (hν01 : ∀ x,ν x∈Icc (0:ℝ) 1)
    (κ a b : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : a.map p=μ) (t : ℝ) :
    let H := fairFiniteRankTags hp ν hν hν01
    let α := Real.exp t/(1+Real.exp t)
    fairPriorWeightedMeet a b α-
      fairPriorWeightedMeet (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b) α≤
        α*((|t|/4)*(∫ x,ν x ∂μ)) := by
  let H := fairFiniteRankTags hp ν hν hν01
  let α := Real.exp t/(1+Real.exp t)
  let L (x : S) := ν (p x)/8*|t|
  have hL : Measurable L := ((hν.comp hp).div_const _).mul_const _
  have hL0 (x : S) : 0≤L x := mul_nonneg (div_nonneg (hν01 _).1 (by norm_num)) (abs_nonneg _)
  have hLi : Integrable L a := by
    have h : Integrable (ν ∘ p) a := Integrable.of_bound (hν.comp hp).aestronglyMeasurable 1
      (ae_of_all _ fun x=>by
        change ‖ν (p x)‖≤1
        rw [Real.norm_of_nonneg (hν01 _).1]
        exact (hν01 _).2)
    exact (h.div_const 8).mul_const _
  have h := odds_actual_log_profile_weighted_gain H (fairFiniteRankLogProfile ν p)
    (fun _=>0) rfl (fun j x r=>(by norm_num : 0≤(3:ℝ)/8).trans (fairTwoTagProfile_floor (ν (p x)) r j))
    κ a b t L hL hL0 hLi (ae_of_all _ fun x j r=>by
      have h := fairFiniteRankLogProfile_slope (p:=p) hν01 j x (r+t) r
      rwa [add_sub_cancel_left] at h)
  have hInt : (∫ x,L x ∂a)=((∫ x,ν x ∂μ)/8)*|t| := by
    unfold L
    rw [integral_mul_const,integral_div,←integral_map hp.aemeasurable hν.aestronglyMeasurable,ha]
  rw [hInt] at h
  exact h.trans_eq (by ring)

theorem oddsPrior_exp_reflect (t : ℝ) :
    1-Real.exp t/(1+Real.exp t)=Real.exp (-t)/(1+Real.exp (-t)) := by
  rw [Real.exp_neg]
  have h := Real.exp_pos t
  field_simp
  ring

theorem fairPriorWeightedMeet_reflect (a b : Measure S) (t : ℝ) :
    fairPriorWeightedMeet a b (Real.exp t/(1+Real.exp t))=
    fairPriorWeightedMeet b a (Real.exp (-t)/(1+Real.exp (-t))) := by
  rw [←oddsPrior_exp_reflect]
  unfold fairPriorWeightedMeet
  rw [sub_sub_cancel,inf_comm]

theorem oddsNormalized_gain_weight_le_one_of_nonpos {t : ℝ} (ht : t≤0) :
    (Real.exp t/(1+Real.exp t))*|t|≤1 := by
  rw [abs_of_nonpos ht,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0<1+Real.exp t)).2
  rw [one_mul,mul_comm]
  have h₀ : -t≤Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h := mul_le_mul_of_nonneg_right h₀ (Real.exp_nonneg t)
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos t).ne'] at h
  linarith [Real.exp_nonneg t]

theorem odds_finite_rank_tags_gain_all {p : S→X} (hp : Measurable p)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : X→ℝ) (hν : Measurable ν)
    (hν01 : ∀ x,ν x∈Icc (0:ℝ) 1)
    (κ a b : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : a.map p=μ) (hb : b.map p=μ) (t : ℝ) :
    let H := fairFiniteRankTags hp ν hν hν01
    let α := Real.exp t/(1+Real.exp t)
    fairPriorWeightedMeet a b α-
      fairPriorWeightedMeet (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b) α≤∫ x,ν x ∂μ := by
  let H := fairFiniteRankTags hp ν hν hν01
  have hInt : 0≤∫ x,ν x ∂μ := integral_nonneg (fun x=>(hν01 x).1)
  have hBounds (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v]
      (hu : u.map p=μ) (s : ℝ) (hs : s≤0) :
      fairPriorWeightedMeet u v (Real.exp s/(1+Real.exp s))-
        fairPriorWeightedMeet (fairCarrierEncoder H κ u) (fairCarrierEncoder H κ v)
          (Real.exp s/(1+Real.exp s))≤∫ x,ν x ∂μ := by
    have h := odds_finite_rank_tags_gain_linear_weighted hp μ ν hν hν01 κ u v hu s
    refine h.trans ?_
    calc
      _=((Real.exp s/(1+Real.exp s))*|s|/4)*(∫ x,ν x ∂μ) := by ring
      _≤_ := mul_le_of_le_one_left hInt (by linarith [oddsNormalized_gain_weight_le_one_of_nonpos hs])
  dsimp only
  rcases le_or_gt t 0 with ht|ht
  · exact hBounds a b ha t ht
  · rw [fairPriorWeightedMeet_reflect a b t,
      fairPriorWeightedMeet_reflect (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b) t]
    exact hBounds b a hb (-t) (neg_nonpos.mpr ht.le)

#print axioms odds_finite_rank_tags_gain_all
end
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder InvariantsAndUniversality.StatisticalExperiments Function
open scoped BigOperators Topology
noncomputable section
section FairAllOddsFiniteHeadActual
universe us ub uy
variable {S : Type us} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

theorem fairAllOdds_finite_head_actual (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (M : ℕ) (X : Fin M→Set B) (hX : ∀ m,MeasurableSet (X m))
    (hXd : Pairwise (Disjoint on X))
    (C : (m : Fin M)→Fin (m.val+2)→Set S)
    (γ : (m : Fin M)→Fin (m.val+2)→Measure S)
    (hC : ∀ m j,MeasurableSet (C m j)) (hSub : ∀ m j,C m j⊆p ⁻¹' X m)
    (hDisj : ∀ m,Pairwise (Disjoint on C m))
    (hR : ∀ m j,SupportedBaseRow P p μ (X m) (C m j) (γ m j))
    (ν : B→ℝ) (hν : Measurable ν) (hD : ∀ x,ν x∈Icc (0:ℝ) 1) :
    ∃ T : Measure S→Measure (Bool×S),
      (∀ y,IsProbabilityMeasure (T (P y))) ∧
      (∀ y,(T (P y)).map (p ∘ Prod.snd)=μ) ∧
      (∀ y {C : Set B},MeasurableSet C →
        T ((P y).restrict (p ⁻¹' C))=(T (P y)).restrict ((p ∘ Prod.snd) ⁻¹' C)) ∧
      (∀ y z,overlapDistance (T (P y)) (T (P z))=overlapDistance (P y) (P z)) ∧
      (∀ y z t,let α := Real.exp t/(1+Real.exp t)
        fairPriorWeightedMeet (P y) (P z) α-fairPriorWeightedMeet (T (P y)) (T (P z)) α≤(∫ x,ν x ∂μ)) ∧
      ∀ A : Measure S→Measure (Bool×S),FairSliceAffineTo P A→
        ∃ y,(∑ m : Fin M,∫ x in X m,min 1 (ν x*Real.log ((m.val+2:ℕ):ℝ)) ∂μ)/16 ≤
          overlapDistance (T (P y)) (A (P y)) := by
  classical
  let I := (m : Fin M) × Fin (m.val+2)
  let C' : I→Set S := fun j=>C j.1 j.2
  let γ' : I→Measure S := fun j=>γ j.1 j.2
  let X' : I→Set B := fun j=>X j.1
  let m' : Fin M→ℕ := fun m=>m.val+2
  let U := ⋃ m,X m
  have hU : MeasurableSet U := MeasurableSet.iUnion hX
  have hSub' (i : I) : C' i⊆p ⁻¹' U := fun _ hx=>mem_iUnion.mpr ⟨i.1,hSub i.1 i.2 hx⟩
  have hD' : Pairwise (Disjoint on C') := by
    intro i j hij
    by_cases h : i.1=j.1
    · rcases i with ⟨m,i⟩
      rcases j with ⟨n,j⟩
      change m=n at h
      subst n
      have hne : i≠j := fun he=>hij (by rw [he])
      exact hDisj m hne
    · exact disjoint_left.mpr (fun _ hx hy=>disjoint_left.mp (hXd h)
        (hSub i.1 i.2 hx) (hSub j.1 j.2 hy))
  letI (i : I) : IsFiniteMeasure (γ' i) := (hR i.1 i.2).finite hp
  let κ := Measure.sum γ'
  letI : IsFiniteMeasure κ := by dsimp [κ]; rw [Measure.sum_fintype]; infer_instance
  have hκ (i : I) : κ.restrict (C' i)=γ' i := by
    change (Measure.sum γ').restrict (C' i)=γ' i
    rw [Measure.restrict_sum _ (hC i.1 i.2)]
    ext W hW
    rw [Measure.sum_apply _ hW,tsum_eq_single i]
    · congr 1
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hR i.1 i.2).2)
    · intro j h
      have hN : γ' j (C' i)=0 := measure_mono_null
        (fun _ hx hy=>disjoint_left.mp (hD' (Ne.symm h)) hx hy) (hR j.1 j.2).2
      rw [Measure.restrict_eq_zero.mpr hN]
      rfl
  let H := fairFiniteRankTags hp ν hν hD
  let T := fairCarrierEncoder H κ
  have hRec (v : Measure S) [IsFiniteMeasure v] : (T v).map Prod.snd=v :=
    fairCarrierEncoder_recover H κ v
  have hPres (v : Measure S) [IsFiniteMeasure v] (hv : v.map p=μ) : IsProbabilityMeasure (T v) := by
    refine ⟨?_⟩
    have hA := congrArg (fun a : Measure S=>a univ) (hRec v)
    have hB := congrArg (fun a : Measure B=>a univ) hv
    have hC := hA.trans (by
      simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ,measure_univ] using hB)
    simpa only [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] using hC
  refine ⟨T,fun y=>hPres (P y) (hP y),?_,?_,?_,?_,?_⟩
  · intro y
    rw [←Measure.map_map hp measurable_snd,hRec,hP]
  · intro y W hW
    exact fairCarrierEncoder_restrict H κ (P y) (hp hW)
  · intro y z
    exact fairCarrierEncoder_isometry H κ (P y) (P z)
  · intro y z t
    exact odds_finite_rank_tags_gain_all hp μ ν hν hD κ (P y) (P z) (hP y) (hP z) t
  · intro A hA
    obtain ⟨r,hRp,hRG,hRe⟩ := fairFiniteHead_realize hp hP X hX hXd
      (Classical.choice ‹Nonempty Y›) C γ hC hSub hDisj hR
    letI (i : ℕ) : IsFiniteMeasure (r i) := measure_solidHull_finite hp (hRp i).le
    let N := (M+1).factorial
    let F := Finset.range N
    have hN : 0<N := Nat.factorial_pos _
    have hF : F.Nonempty := Finset.card_pos.mp (by simpa [F] using hN)
    have hv (i : ℕ) : ∃ y,P y=r i := hFull _ (hRG i) (hRp i)
    have hn (m : Fin M) : m' m∣N := Nat.dvd_factorial (by dsimp [m']; omega)
      (by have hm:=m.isLt; dsimp [m']; omega)
    let a := fairUniformMixture r F
    have ha : a.map p=μ := fairUniformMixture_map hp r hRp F hF
    have haY : ∃ y,P y=a := by
      have hh : CountablyGeneratedAC P a := by
        unfold a fairUniformMixture
        apply CountablyGeneratedAC.smul
        exact CountablyGeneratedAC.finset_add F r (fun i _=>hRG i)
      exact hFull _ hh ha
    let W : Set (Bool×S) := fairTagSlab true ∩ (p ∘ Prod.snd) ⁻¹' U
    have hW : MeasurableSet W := (fairTagSlab_measurable true).inter ((hp.comp measurable_snd) hU)
    let K := fun (m : Fin M) x=>min 1 (ν x*Real.log (m' m : ℝ))
    have hK (m : Fin M) : Measurable (K m) := measurable_const.min (hν.mul measurable_const)
    have hKB (m : Fin M) (x : B) : K m x∈Icc (0:ℝ) 1 :=
      ⟨le_min zero_le_one (mul_nonneg (hD x).1 (Real.log_nonneg (by
        have h : 1≤m' m := by dsimp [m']; omega
        exact_mod_cast h))),min_le_left _ _⟩
    have hUμ : μ U=∑ m,μ (X m) := (measure_iUnion hXd hX).trans (tsum_fintype _)
    have hMpos (m : Fin M) : (0:ℝ)<m' m := by dsimp [m']; positivity
    have hMone (m : Fin M) : (1:ℝ)≤m' m := by
      have h : 1≤m' m := by dsimp [m']; omega
      exact_mod_cast h
    have hReport (v : Measure S) [IsFiniteMeasure v] (hv : v.map p=μ)
        (t : I→ℝ) (ht : ∀ i,t i∈Icc (0:ℝ) 1)
        (hvC : ∀ i,v.restrict (C' i)=ENNReal.ofReal (t i) • γ' i)
        (hUV : μ U=∑ i,ENNReal.ofReal (t i)*μ (X' i))
        (s : I→B→ℝ) (hs : ∀ i,Measurable (s i)) (hsB : ∀ i x,s i x∈Icc (0:ℝ) 1)
        (hEq : ∀ i x,x∈C' i→fairFiniteRankLogProfile ν p true x (Real.log (t i))=s i (p x)) :
        (T v W).toReal=∑ i,∫ x in X' i,t i*s i x ∂μ := by
      apply fairLogTag_finiteSheet_readout p hp μ U hU X' C' (fun i=>hC i.1 i.2) hD' hSub' γ'
        (fun i=>(hR i.1 i.2).2) (fun i=>(hR i.1 i.2).1.2)
        (fairFiniteRankLogProfile ν p) (fun _=>0) H rfl κ v hv (fun _=>1) t (fun _=>zero_lt_one) ht _
        hvC _ hUV s hs hsB true hEq
      · intro i
        simpa using hκ i
      · simp
    let tMean := fun i : I=>1/(m' i.1:ℝ)
    have htMean (i : I) : tMean i∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg zero_le_one (hMpos i.1).le,(div_le_one (hMpos i.1)).mpr (hMone i.1)⟩
    have hMeanCut (i : I) : a.restrict (C' i)=ENNReal.ofReal (tMean i) • γ' i :=
      fairFiniteHead_mean_cut N (m' i.1) i.2.val (hn i.1) i.2.isLt hN r (γ' i)
        (hC i.1 i.2) (fun n=>hRe n i.1 i.2)
    have hMeanCover : μ U=∑ i : I,ENNReal.ofReal (tMean i)*μ (X' i) := by
      rw [Fintype.sum_sigma,hUμ]
      apply Finset.sum_congr rfl
      intro m _
      change μ (X m)=∑ j : Fin (m' m),ENNReal.ofReal (1/(m' m:ℝ))*μ (X m)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,one_div,
        ENNReal.ofReal_inv_of_pos (hMpos m),ENNReal.ofReal_natCast,
        ENNReal.mul_inv_cancel (by exact_mod_cast (hMpos m).ne') (by finiteness),one_mul]
    let sMean := fun (i : I) x=>1/2+K i.1 x/8
    have hsMean (i : I) : Measurable (sMean i) := measurable_const.add ((hK i.1).div_const _)
    have hsMeanB (i : I) (x : B) : sMean i x∈Icc (0:ℝ) 1 := by
      have hx := hKB i.1 x
      dsimp [sMean]
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hEqMean (i : I) (x : S) (_ : x∈C' i) :
        fairFiniteRankLogProfile ν p true x (Real.log (tMean i))=sMean i (p x) := by
      simpa only [fairFiniteRankLogProfile,tMean,sMean,K,one_div] using
        fairTwoTagProfile_average (hD (p x)).1 (show 0<m' i.1 by dsimp [m']; omega)
    have hMean := hReport a ha tMean htMean hMeanCut hMeanCover sMean hsMean hsMeanB hEqMean
    have hMean' : (T a W).toReal = (∑ m,(μ (X m)).toReal/2)+
        (∑ m,∫ x in X m,K m x ∂μ)/8 := by
      rw [hMean,Fintype.sum_sigma,Finset.sum_div,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      change (∑ j : Fin (m' m),∫ x in X m,(1/(m' m:ℝ))*(1/2+K m x/8) ∂μ) =
        (μ (X m)).toReal/2+(∫ x in X m,K m x ∂μ)/8
      have hKInt := threshold_real_bounded_integrable (μ.restrict (X m)) (hK m) (hKB m)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,integral_const_mul,←mul_assoc,mul_one_div_cancel
        (hMpos m).ne',one_mul,integral_add (integrable_const _) (hKInt.div_const _),integral_div,
        integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
      ring_nf
      rw [integral_mul_const]
    have hVertex (n : ℕ) : (T (r n) W).toReal=∑ m,(μ (X m)).toReal/2 := by
      let t := fun i : I=>if n%m' i.1=i.2.val then (1:ℝ) else 0
      have ht (i : I) : t i∈Icc (0:ℝ) 1 := by dsimp [t]; split_ifs <;> norm_num
      have htc (i : I) : (r n).restrict (C' i)=ENNReal.ofReal (t i) • γ' i := by
        rw [hRe]
        unfold t m' γ'
        split_ifs <;> simp
      have hone (m : Fin M) (D : ℝ≥0∞) : (∑ j : Fin (m' m),
          (if n%m' m=j.val then D else 0))=D := by
        let j : Fin (m' m) := ⟨n%m' m,Nat.mod_lt _ (by dsimp [m']; omega)⟩
        rw [Finset.sum_eq_single j]
        · simp [j]
        · intro i _ hi
          have hh : n%m' m≠i.val := by intro h; exact hi (Fin.ext h.symm)
          simp [hh]
        · simp
      have hcover : μ U=∑ i : I,ENNReal.ofReal (t i)*μ (X' i) := by
        rw [Fintype.sum_sigma,hUμ]
        apply Finset.sum_congr rfl
        intro m _
        have he (j : Fin (m' m)) :
            ENNReal.ofReal (t ⟨m,j⟩)*μ (X m) = if n%m' m=j.val then μ (X m) else 0 := by
          unfold t
          split_ifs <;> simp
        change μ (X m)=∑ j : Fin (m' m),ENNReal.ofReal (t ⟨m,j⟩)*μ (X m)
        simp_rw [he]
        exact (hone m _).symm
      have hResult := hReport (r n) (hRp n) t ht htc hcover (fun _ _=>1/2)
        (fun _=>measurable_const) (fun _ _=>by norm_num)
        (fun i x _=>by
          unfold fairFiniteRankLogProfile t
          split_ifs <;> simp [Real.log_zero,Real.log_one,fairTwoTagProfile,fairTagClip])
      rw [hResult,Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro m _
      let j : Fin (m' m) := ⟨n%m' m,Nat.mod_lt _ (by dsimp [m']; omega)⟩
      rw [Finset.sum_eq_single j]
      · change (∫ x in X m,t ⟨m,j⟩*(1/2) ∂μ)=(μ (X m)).toReal/2
        have hh : t ⟨m,j⟩=1 := by simp [j,t]
        rw [hh,one_mul,integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
        ring
      · intro i _ hi
        change (∫ _ in X m,t ⟨m,i⟩*(1/2) ∂μ)=0
        have hh : t ⟨m,i⟩=0 := by
          unfold t
          exact ite_eq_right (fun h=>hi (Fin.ext h.symm))
        simp [hh]
      · simp
    letI (i : ℕ) : IsProbabilityMeasure (T (r i)) := hPres _ (hRp i)
    letI : IsProbabilityMeasure (T a) := hPres _ ha
    letI (i : ℕ) : IsProbabilityMeasure (A (r i)) := by
      obtain ⟨y,hy⟩ := hv i
      rw [←hy]
      exact hA.1 y
    letI : IsProbabilityMeasure (A a) := by
      obtain ⟨y,hy⟩ := haY
      rw [←hy]
      exact hA.1 y
    have hGap := fairFiniteMenu_eventGap r F hF T A W hW (hA.2 r F hF hv)
      (∑ m,(μ (X m)).toReal/2) ((∑ m,∫ x in X m,K m x ∂μ)/8)
      hMean' (fun i _=>hVertex i)
    rcases hGap with hbar|⟨i,hi,hvtx⟩
    · obtain ⟨y,hy⟩ := haY
      refine ⟨y,?_⟩
      rw [hy]
      have hh : (∑ m,∫ x in X m,K m x ∂μ)/16 = ((∑ m,∫ x in X m,K m x ∂μ)/8)/2 := by ring
      rw [hh]
      exact hbar
    · obtain ⟨y,hy⟩ := hv i
      refine ⟨y,?_⟩
      rw [hy]
      have hh : (∑ m,∫ x in X m,K m x ∂μ)/16 = ((∑ m,∫ x in X m,K m x ∂μ)/8)/2 := by ring
      rw [hh]
      exact hvtx


#print axioms fairAllOdds_finite_head_actual
end FairAllOddsFiniteHeadActual
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments
noncomputable section
universe us ub uy
variable {S : Type us} {B : Type ub} {Y : Type uy} {Ω : Type us}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω] [Nonempty Y]
variable {P : Y→Measure S} {p : S→B} {μ : Measure B} {R : ℕ→Set B}
variable [∀ i,IsFiniteMeasure (P i)] [IsProbabilityMeasure μ]
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1400000

def OddsAllEligible (P : Y→Measure S) (p : S→B) (μ : Measure B)
    (mark : Option (Ω→B)) (T : Y→Measure Ω) [∀ i,IsFiniteMeasure (T i)]
    (R : ℕ→Set B) (ε : ℝ) : Prop :=
  (∀ i,IsProbabilityMeasure (T i)) ∧
  (∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j)) ∧
  (∀ t : ℝ,oddsDistributedPhysicalGain P T t≤ε) ∧
  match mark with
  | none => μ (R 2)ᶜ=0 ∧ ∀ i,T i univ=P i univ
  | some q => Measurable q ∧ (∀ i,(T i).map q=μ) ∧ MarkedBasePasting P T p q

def oddsAllScoreSet (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)]
    (μ : Measure B) (R : ℕ→Set B) (strict : Bool) (ε : ℝ) : Set ℝ :=
  {a | 0≤a ∧ a≤1 ∧ ∃ (O : Type us) (m : MeasurableSpace O),
    letI := m
    ∃ (mark : Option (O→B)) (T : Y→Measure O) (hT : ∀ i,IsProbabilityMeasure (T i)),
      letI (i : Y) := hT i
      OddsAllEligible P p μ mark T R ε ∧
      ∀ A,FairCoinComparison hp P strict mark T A → a≤⨆ i,overlapDistance (T i) (A (P i))}

noncomputable def oddsAllModulus (hp : Measurable p) (P : Y→Measure S)
    [∀ i,IsFiniteMeasure (P i)] (μ : Measure B) (R : ℕ→Set B) (strict : Bool) (ε : ℝ) : ℝ :=
  sSup (insert 0 (oddsAllScoreSet hp P μ R strict ε))

theorem oddsAllScore_bdd (hp : Measurable p) (strict : Bool) (ε : ℝ) :
    BddAbove (insert 0 (oddsAllScoreSet hp P μ R strict ε)) := by
  refine ⟨1,?_⟩
  rintro a ha
  rcases mem_insert_iff.mp ha with rfl|ha
  · exact zero_le_one
  · exact ha.2.1

theorem oddsAllModulus_nonneg (hp : Measurable p) (strict : Bool) (ε : ℝ) :
    0≤oddsAllModulus hp P μ R strict ε := le_csSup (oddsAllScore_bdd hp strict ε) (mem_insert _ _)

theorem oddsAllEligible_from_small_brier (hp : Measurable p)
    (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (mark : Option (Ω→B)) (T : Y→Measure Ω) [∀ i,IsFiniteMeasure (T i)]
    {ε : ℝ} (hε : 0≤ε)
    (h : FairCoinAdmissible (P:=P) (p:=p) (μ:=μ) mark T R (ε^2/16)) :
    OddsAllEligible P p μ mark T R ε := by
  have hh (t : ℝ) := odds_admissible_of_fair_small hp hP hFull hLevel mark (Measure.dirac t) hε h
  refine ⟨(hh 0).1,(hh 0).2.1,?_,(hh 0).2.2.2⟩
  intro t
  have hGain := (hh t).2.2.1
  rw [integral_dirac] at hGain
  exact hGain

theorem oddsAll_dominates_small_brier (hp : Measurable p)
    (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (strict : Bool) {ε : ℝ} (hε : 0≤ε) :
    fairCoinSquareModulus hp P μ R strict (ε^2/16)≤oddsAllModulus hp P μ R strict ε := by
  unfold fairCoinSquareModulus oddsAllModulus
  apply csSup_le_csSup (oddsAllScore_bdd hp strict ε) ⟨0,mem_insert _ _⟩
  intro a ha
  rcases mem_insert_iff.mp ha with rfl|h
  · exact mem_insert _ _
  obtain ⟨h0,h1,O,m,mark,T,hT,hAd,hE⟩ := h
  letI := m
  letI (i : Y) := hT i
  exact mem_insert_of_mem _ ⟨h0,h1,O,m,mark,T,hT,
    oddsAllEligible_from_small_brier hp hP hFull hLevel mark T hε hAd,hE⟩

theorem oddsAll_infinite_rank_lower (hp : Measurable p)
    (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (strict : Bool) {ε : ℝ} (hε : 0<ε) :
    (μ (⋂ n,R n)).toReal≤oddsAllModulus hp P μ R strict ε :=
  (fairCoinSquareModulus_infinite_lower hp hP hFull hLevel strict (by positivity : 0<ε^2/16)).trans
    (oddsAll_dominates_small_brier hp hP hFull hLevel strict hε.le)

theorem oddsAll_le_distributed (hp : Measurable p)
    (hP : ∀ i,(P i).map p=μ) (strict : Bool) (σ : Measure ℝ) [IsProbabilityMeasure σ] (ε : ℝ) :
    oddsAllModulus hp P μ R strict ε≤oddsDistributedModulus hp P μ R strict σ ε := by
  unfold oddsAllModulus oddsDistributedModulus
  apply csSup_le_csSup (oddsDistributedScore_bdd hp P μ R strict σ ε) ⟨0,mem_insert _ _⟩
  intro a ha
  rcases mem_insert_iff.mp ha with rfl|h
  · exact mem_insert _ _
  obtain ⟨h0,h1,O,m,mark,T,hT,hAd,hE⟩ := h
  letI := m
  letI (i : Y) := hT i
  obtain ⟨hProb,hIso,hGain,hPost⟩ := hAd
  have hMass (i : Y) : (P i).real univ=1 := by simp [measureReal_def,fairSlice_mass hp hP i]
  have hTMass (i : Y) : (T i).real univ=1 := by simp [measureReal_def]
  have hA := integral_mono (oddsDistributedPhysicalGain_integrable σ hMass hTMass)
    (integrable_const ε) hGain
  exact mem_insert_of_mem _ ⟨h0,h1,O,m,mark,T,hT,⟨hProb,hIso,by simpa using hA,hPost⟩,hE⟩

theorem oddsAllScore_of_marked_actual (hp : Measurable p)
    {q : Ω→B} (hq : Measurable q) (strict : Bool) (ε a : ℝ)
    (T : Measure S→Measure Ω)
    (hProb : ∀ i,IsProbabilityMeasure (T (P i)))
    (hM : ∀ i,(T (P i)).map q=μ)
    (hCuts : ∀ i {C : Set B},MeasurableSet C→
      T ((P i).restrict (p ⁻¹' C))=(T (P i)).restrict (q ⁻¹' C))
    (hIso : ∀ i j,overlapDistance (T (P i)) (T (P j))=overlapDistance (P i) (P j))
    (hGain : letI (i : Y) := hProb i
      ∀ t,oddsDistributedPhysicalGain P (T ∘ P) t≤ε)
    (hErr : letI (i : Y) := hProb i
      ∀ A : Measure S→Measure Ω,FairProbabilityAffine P A→
        a≤⨆ i,overlapDistance (T (P i)) (A (P i))) :
    a≤oddsAllModulus hp P μ R strict ε := by
  by_cases ha : 0≤a
  · let j : Y := Classical.choice ‹Nonempty Y›
    letI (i : Y) := hProb i
    have he := hErr (fun _=>T (P j)) (fairConstantProbabilityAffine (P:=P) (T (P j)))
    have hA : a≤1 := he.trans (ciSup_le fun i=>(overlapDistance_le_mass _ _).trans_eq (by
      rw [measure_univ,ENNReal.toReal_one]))
    apply le_csSup (oddsAllScore_bdd hp strict ε)
    exact mem_insert_of_mem _ ⟨ha,hA,Ω,inferInstance,some q,T ∘ P,hProb,
      ⟨hProb,hIso,hGain,hq,hM,fairCoinMarked_pasting_from_cuts hp hq T hCuts⟩,fun A h=>hErr A h.1⟩
  · exact (le_of_not_ge ha).trans (oddsAllModulus_nonneg hp strict ε)

#print axioms oddsAll_dominates_small_brier
#print axioms oddsAll_le_distributed
end
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Function
open scoped BigOperators
noncomputable section
universe us ux uy
variable {S : Type us} {X : Type ux} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y→Measure S} {p : S→X} {μ : Measure X} [IsProbabilityMeasure μ]
variable [∀ i,IsFiniteMeasure (P i)] [Nonempty Y]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
theorem oddsAll_realized_linear_allocation (hp : Measurable p)
    (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (strict : Bool) {ε : ℝ}
    (d : X→ℝ) (hd : Measurable d) (hd01 : ∀ x,d x∈Icc (0:ℝ) 1)
    (hBudget : (∫ x in fairFiniteRankPart R,d x ∂μ)≤ε) :
    (Real.log 2/16)*(∫ x in fairFiniteRankPart R,min 1 (fairFiniteRankLogTwo R x*d x) ∂μ)≤
      oddsAllModulus hp P μ R strict ε := by
  classical
  letI : MeasurableSpace Bool := ⊤
  letI : MeasurableSingletonClass Bool := ⟨fun _=>trivial⟩
  let V := fairFiniteRankPart R
  let L := fairFiniteRankLogTwo R
  let C₀ := Real.log 2/16
  let A := oddsAllModulus hp P μ R strict ε
  have hV : MeasurableSet V := MeasurableSet.iUnion (fun n=>(hLevel _).1.diff (hLevel _).1)
  have hLm : Measurable L := Measurable.tsum (fun i=>measurable_const.indicator ((hLevel (i+2)).1.diff (hLevel (i+3)).1))
  have hL0 (x : X) : 0≤L x := by
    apply tsum_nonneg; intro n
    apply indicator_nonneg
    intro y hy
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤n+2 by omega)))
      (Real.log_nonneg (by norm_num))
  let ν := V.indicator d
  have hν : Measurable ν := hd.indicator hV
  have hν01 (x : X) : ν x∈Icc (0:ℝ) 1 := by
    by_cases hx : x∈V
    · simpa [ν,hx] using hd01 x
    · simp [ν,hx]
  have hνInt : (∫ x,ν x ∂μ)≤ε := by
    rw [integral_indicator hV]
    exact hBudget
  have hComp : (∫ x in V,min 1 (L x*d x) ∂μ)=∫ x in V,min 1 (L x*ν x) ∂μ := by
    apply setIntegral_congr_fun hV
    intro x hx
    change min 1 (L x*d x)=min 1 (L x*ν x)
    rw [show ν x=d x from indicator_of_mem hx _]
  have hCore : ∀ δ>0,C₀*(∫ x in V,min 1 (L x*ν x) ∂μ)-δ≤A := by
    intro δ hδ
    obtain ⟨M,hM⟩ := fairAllocationLower_cutoff (μ:=μ) hR (fun n=>(hLevel n).1) ν hν hν01
      (show 0<16*δ by positivity)
    obtain ⟨C,γ,hC,hSub,hDij,hSupp⟩ := z.fairFiniteRankRows hp (fun n=>(hLevel n).1) hR M
    let Z (m : Fin M) := fairFiniteRankStratum R m.val
    have hZ (m : Fin M) : MeasurableSet (Z m) := (hLevel _).1.diff (hLevel _).1
    have hDis : Pairwise (Disjoint on Z) :=
      (fairFiniteRankStratum_disjoint hR).comp_of_injective Fin.val_injective
    obtain ⟨T,hTm,hTp,hTc,hTi,hTg,hTA⟩ :=
      fairAllOdds_finite_head_actual hp hP hFull M Z hZ hDis C γ hC hSub hDij hSupp ν hν hν01
    letI (i : Y) : IsProbabilityMeasure ((T ∘ P) i) := hTm i
    have hGain (t : ℝ) : oddsDistributedPhysicalGain P (T ∘ P) t≤ε := by
      unfold oddsDistributedPhysicalGain
      apply ciSup_le
      intro ij
      rw [oddsPriorClamp_exp_eq]
      exact (hTg ij.1 ij.2 t).trans hνInt
    apply oddsAllScore_of_marked_actual hp (hp.comp measurable_snd) strict ε _
      T hTm hTp hTc hTi hGain
    intro J hJ
    obtain ⟨i,hi⟩ := hTA J hJ.equalAverages
    have hLo : C₀*(∫ x in V,min 1 (L x*ν x) ∂μ)-δ≤overlapDistance (T (P i)) (J (P i)) := by
      dsimp [C₀,V,L]
      linarith
    exact hLo.trans (le_ciSup (fair_outcome_errors_bdd (T ∘ P) hTm J) i)
  have hh : C₀*(∫ x in V,min 1 (L x*ν x) ∂μ)≤A := by
    by_contra! hh
    have hδ : 0<(C₀*(∫ x in V,min 1 (L x*ν x) ∂μ)-A)/2 := by linarith
    linarith [hCore _ hδ]
  rw [hComp]
  exact hh

theorem oddsAll_rank_allocation_lower (hp : Measurable p)
    (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (strict : Bool) {ε : ℝ} (hε : 0≤ε) :
    (Real.log 2/16)*sSup (oddsDistributedAllocationSet μ R ε)≤
      oddsAllModulus hp P μ R strict ε := by
  let c := Real.log 2/16
  have hc : 0<c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hNE : (oddsDistributedAllocationSet μ R ε).Nonempty := by
    refine ⟨0,fun _=>0,measurable_const,(fun _=>⟨le_rfl,zero_le_one⟩),?_,?_⟩
    · simpa using hε
    · simp
  change c*sSup (oddsDistributedAllocationSet μ R ε)≤_
  rw [mul_comm]
  apply (le_div_iff₀ hc).mp
  apply csSup_le hNE
  rintro a ⟨d,hd,hD,hI,rfl⟩
  rw [le_div_iff₀ hc,mul_comm]
  exact oddsAll_realized_linear_allocation hp hP hFull hR hLevel z strict d hd hD hI

#print axioms oddsAll_rank_allocation_lower
end
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
open InvariantsAndUniversality.MeasureGeometry InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1400000

def normalizedLebesgueOdds (E : Set ℝ) : Measure ℝ :=
  ((volume : Measure ℝ) E)⁻¹ • (volume : Measure ℝ).restrict E

theorem normalizedLebesgueOdds_probability (E : Set ℝ) (h0 : 0<(volume : Measure ℝ) E)
    (hf : (volume : Measure ℝ) E≠⊤) : IsProbabilityMeasure (normalizedLebesgueOdds E) := by
  refine ⟨?_⟩
  rw [normalizedLebesgueOdds,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel h0.ne' hf]

theorem normalizedLebesgueOdds_absolutelyContinuous (E : Set ℝ) :
    normalizedLebesgueOdds E≪(volume : Measure ℝ) :=
  (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

theorem normalizedLebesgueOdds_supported {b : ℝ} {E : Set ℝ} (hE : E⊆Ioc (0:ℝ) b) :
    normalizedLebesgueOdds E (Icc (0:ℝ) b)ᶜ=0 := by
  rw [normalizedLebesgueOdds,Measure.smul_apply,Measure.restrict_apply measurableSet_Icc.compl]
  have he : (Icc (0:ℝ) b)ᶜ ∩ E=∅ := disjoint_iff_inter_eq_empty.mp
    (Disjoint.mono_right (hE.trans Ioc_subset_Icc_self) disjoint_compl_left)
  rw [he,measure_empty,smul_eq_mul,mul_zero]

theorem normalizedLebesgueOdds_positive {b : ℝ} {E : Set ℝ} (hE : E⊆Ioc (0:ℝ) b)
    (h0 : 0<(volume : Measure ℝ) E) (hf : (volume : Measure ℝ) E≠⊤) :
    0<normalizedLebesgueOdds E (Ioc (0:ℝ) b) := by
  rw [normalizedLebesgueOdds,Measure.smul_apply,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_right.mpr hE,smul_eq_mul,ENNReal.inv_mul_cancel h0.ne' hf]
  exact zero_lt_one

theorem normalizedLebesgueOdds_average (E : Set ℝ) (f : ℝ→ℝ) :
    (∫ t,f t ∂normalizedLebesgueOdds E)=
      (∫ t in E,f t ∂(volume : Measure ℝ))/((volume : Measure ℝ) E).toReal := by
  rw [normalizedLebesgueOdds,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem ac_has_nonzero_signed_odds_coupling (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (h : σ≪(volume : Measure ℝ)) : HasNonzeroACSignedCoupling σ := by
  let f (x : ℝ) (_ : Fin 1) := x
  have hf : Measurable f := measurable_pi_iff.mpr (fun _=>measurable_id)
  let ρ := σ.map f
  have hρ : IsProbabilityMeasure ρ := ⟨by rw [show ρ=σ.map f from rfl,
    Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hRead : ∀ i : Fin 1,ρ.map (fun x=>x i)=σ := by
    intro i
    rw [show ρ=σ.map f from rfl,Measure.map_map (measurable_pi_apply i) hf]
    exact Measure.map_id
  let s : Fin 1→Bool := fun _=>true
  have he : signedSum s=(fun x : Fin 1→ℝ=>x 0) := by
    funext x
    simp [signedSum,s]
  refine ⟨0,s,ρ,hρ,hRead,σ,?_,h,?_⟩
  · intro hZ
    have hh := congrArg (fun μ : Measure ℝ=>μ univ) hZ
    simp at hh
  · rw [he,hRead]

theorem linear_distributed_odds_real_rate (σ : Measure ℝ) (b : ℝ)
    (h : HasLinearDistributedOddsRate σ b) :
    RateAtZero (distributedOddsRealRate σ b) id := by
  obtain ⟨C,hC,δ,hδ,hb⟩ := h
  let q := min δ (1:ℝ≥0∞)
  have hq : 0<q := lt_min hδ zero_lt_one
  have hqt : q≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨C.toReal+1,by positivity,q.toReal,ENNReal.toReal_pos hq.ne' hqt,?_⟩
  intro ε hε
  have ht : ENNReal.ofReal ε<q := by
    rw [←ENNReal.ofReal_toReal hqt]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hq.ne' hqt)).2 hε.2
  have hGain := hb (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε.1) (ht.trans_le (min_le_left _ _))
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hGain
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hε.1.le] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hε.1.le)

theorem normalizedLebesgueOdds_path_linear {b : ℝ} (hb : 0<b) {E : Set ℝ}
    (hE : E⊆Ioc (0:ℝ) b) (h0 : 0<(volume : Measure ℝ) E) :
    RateAtZero (distributedOddsRealRate (normalizedLebesgueOdds E) b) id := by
  have hf : (volume : Measure ℝ) E≠⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (hE.trans Ioc_subset_Icc_self))
  let σ := normalizedLebesgueOdds E
  letI : IsProbabilityMeasure σ := normalizedLebesgueOdds_probability E h0 hf
  have hAC := ac_has_nonzero_signed_odds_coupling σ (normalizedLebesgueOdds_absolutelyContinuous E)
  have hB := printed_theorem_12_4_4 σ b hb (normalizedLebesgueOdds_supported hE)
  exact linear_distributed_odds_real_rate σ b ((hB.2.1.trans hB.2.2.1).mpr hAC)

theorem rateAtZero_linear_to_power (f : ℝ→ℝ) (a : ℝ) (ha : a≤1) :
    RateAtZero f id→RateAtZero f (fun ε=>ε^a) := by
  rintro ⟨C,hC,δ,hδ,h⟩
  refine ⟨C,hC,min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro ε hε
  refine (h ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  change ε≤ε^a
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε.1
    (hε.2.trans_le (min_le_right _ _)).le ha

#print axioms normalizedLebesgueOdds_average
#print axioms normalizedLebesgueOdds_path_linear
end
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsUniversality.MeasureGeometry.OddsSubgroups
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
universe us ub uy
variable {S : Type us} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B] [Nonempty Y]
variable {P : Y→Measure S} [∀ i,IsFiniteMeasure (P i)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1850000

theorem printed_all_and_lebesgue_rank_rates
    (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {b : ℝ} (hb : 0<b) {E : Set ℝ} (hE : E⊆Ioc (0:ℝ) b)
    (_hMeas : NullMeasurableSet E (volume : Measure ℝ)) (h0 : 0<(volume : Measure ℝ) E) :
    ∃ R : ℕ→Set B,Antitone R ∧
      (∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∀ strict : Bool,
      (Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (oddsAllModulus hp P μ R strict) (fun ε : ℝ=>ε) ↔ fairRankEssentiallyBounded μ R) ∧
      (Asymptotics.IsBigO (𝓝[>] (0:ℝ))
        (oddsDistributedModulus hp P μ R strict (normalizedLebesgueOdds E)) (fun ε : ℝ=>ε) ↔ fairRankEssentiallyBounded μ R) ∧
      ∀ a : ℝ,0<a→a<1→
        (Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (oddsAllModulus hp P μ R strict) (fun ε=>ε^a) ↔
          μ (⋂ n,R n)=0 ∧ fairRankWeakMomentFinite μ R (a/(1-a))) ∧
        (Asymptotics.IsBigO (𝓝[>] (0:ℝ))
          (oddsDistributedModulus hp P μ R strict (normalizedLebesgueOdds E)) (fun ε=>ε^a) ↔
          μ (⋂ n,R n)=0 ∧ fairRankWeakMomentFinite μ R (a/(1-a))) := by
  let σ := normalizedLebesgueOdds E
  have hf : (volume : Measure ℝ) E≠⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (hE.trans Ioc_subset_Icc_self))
  letI : IsProbabilityMeasure σ := normalizedLebesgueOdds_probability E h0 hf
  have hσ : σ (Icc (0:ℝ) b)ᶜ=0 := normalizedLebesgueOdds_supported hE
  obtain ⟨b₀,hb₀,hPos⟩ := odds_positive_anchor_band σ (normalizedLebesgueOdds_positive hE h0 hf)
  let k := 2/(σ.real (Icc b₀ b))
  have hb0 : b₀≤b := by by_contra! h; exact hPos.ne' (by simp [Icc_eq_empty (not_le.mpr h)])
  have hk : 0≤k := div_nonneg (by norm_num) ENNReal.toReal_nonneg
  let K := max (oddsUpperConstant₁ b b₀ k) (oddsUpperConstant₂ b b₀ k)
  have hK : 0<K := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨R,hR,hLevel,⟨z⟩⟩ := finiteSimplex_positive P hp μ hP hFull
  have hRm := fun n=>(hLevel n).1
  let V := fairFiniteRankPart R
  let ν := μ.restrict V
  let r := fairFiniteRankLogTwo R
  have hr : Measurable r := fairFiniteRankLogTwo_measurable hRm
  have hr0 : ∀ x,0≤r x := fairFiniteRankLogTwo_nonneg
  let s := μ.real V
  let h := (μ (⋂ n,R n)).toReal
  have hZ : h=0 ↔ μ (⋂ n,R n)=0 :=
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top
  let D := linearRankAllocation ν r
  let J := distributedFiniteRateTerm μ R σ b
  have hD0 (ε : ℝ) (he : 0<ε) : 0≤D ε := linearRankAllocation_nonneg ν r hr hr0 he.le
  have hJ0 (ε : ℝ) (_he : 0<ε) : 0≤J ε := distributedFiniteRateTerm_nonneg R σ b ε
  have hJ : ∀ a : ℝ,a≤1→RateAtZero J (fun ε=>ε^a) := by
    intro a ha
    exact (distributedFiniteRate_rateAtZero_iff μ σ b a).mpr
      (Or.inr (rateAtZero_linear_to_power _ a ha (normalizedLebesgueOdds_path_linear hb hE h0)))
  refine ⟨R,hR,hLevel,fun strict=>?_⟩
  let A := oddsAllModulus hp P μ R strict
  let A' := oddsDistributedModulus hp P μ R strict σ
  let c := Real.log 2/16
  have hc : 0<c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hLo (ε : ℝ) (he : 0<ε) : max h (c*D ε)≤A ε := by
    have hD := oddsAll_rank_allocation_lower hp hP hFull hR hLevel z strict he.le
    rw [fairCoinD1_is_linearRankAllocation] at hD
    exact max_le (oddsAll_infinite_rank_lower hp hP hFull hLevel strict he) hD
  have hMid (ε : ℝ) : A ε≤A' ε := oddsAll_le_distributed hp hP strict σ ε
  have hHi (ε : ℝ) (he : 0<ε) : A' ε≤h+K*(D ε+J ε) := by
    have hU := odds_distributed_modulus_upper hp hP hFull hLevel hR z strict σ hb₀ hPos hσ he
    change A' ε≤h+oddsUpperConstant₁ b b₀ k*sSup (oddsDistributedAllocationSet μ R ε)+
      oddsUpperConstant₂ b b₀ k*J ε at hU
    rw [fairCoinD1_is_linearRankAllocation] at hU
    exact hU.trans ((add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hD0 _ he)))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hJ0 _ he))).trans_eq (by ring))
  have hG (F : ℝ→ℝ) (hf : ∀ x>0,0≤F x)
      (hF : ∀ x>0,A x≤F x ∧ F x≤A' x) (a : ℝ) (ha : 0<a) (ha1 : a≤1) :
      (Asymptotics.IsBigO (𝓝[>] (0:ℝ)) F (fun ε=>ε^a) ↔
        h=0 ∧ RateAtZero D (fun ε=>ε^a)) := by
    rw [←nonnegative_rate_iff_bigO F _ hf (fun ε he=>Real.rpow_nonneg he.le _)]
    have hPow : Tendsto (fun x : ℝ=>x^a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [ContinuousWithinAt,Real.zero_rpow ha.ne'] using
        ((Real.continuous_rpow_const ha.le).continuousAt.continuousWithinAt :
          ContinuousWithinAt (fun x : ℝ=>x^a) (Ioi 0) 0)
    constructor
    · intro hF'
      obtain ⟨C,hC,δ,hδ,hCut⟩ := hF'
      have he : ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 δ :=
        mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ,hδ,Subset.rfl⟩
      have hT : Tendsto (fun x=>C*x^a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hPow (f:=fun _=>C)
      have h0' : h=0 := le_antisymm (ge_of_tendsto hT (by
        filter_upwards [he] with x hx
        exact ((le_max_left _ _).trans ((hLo x hx.1).trans (hF x hx.1).1)).trans (hCut x hx))) ENNReal.toReal_nonneg
      refine ⟨h0',C/c,by positivity,δ,hδ,?_⟩
      intro ε he
      have hW := ((le_max_right _ _).trans ((hLo ε he.1).trans (hF ε he.1).1)).trans (hCut ε he)
      have hD' : D ε≤C*ε^a/c := (le_div_iff₀ hc).2 ((mul_comm (D ε) c).trans_le hW)
      exact hD'.trans_eq (by ring)
    · rintro ⟨h0',hD⟩
      obtain ⟨C,hC,δ,hδ,hRate'⟩ := (rateAtZero_add_iff D J _ hD0 hJ0).mpr ⟨hD,hJ a ha1⟩
      refine ⟨K*C,by positivity,δ,hδ,?_⟩
      intro ε he
      have h := (hF ε he.1).2.trans (hHi ε he.1)
      rw [h0',zero_add] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (hRate' ε he) hK.le).trans_eq (by ring))
  have hAll (a : ℝ) (ha : 0<a) (ha1 : a≤1) :=
    hG A (fun ε _=>oddsAllModulus_nonneg hp strict ε) (fun x _=>⟨le_rfl,hMid x⟩) a ha ha1
  have hAve (a : ℝ) (ha : 0<a) (ha1 : a≤1) :=
    hG A' (fun ε _=>oddsDistributedModulus_nonneg hp strict σ ε) (fun x _=>⟨hMid x,le_rfl⟩) a ha ha1
  have hLin : (h=0 ∧ RateAtZero D (fun ε=>ε))↔fairRankEssentiallyBounded μ R := by
    change (_ ∧ RateAtZero (linearRankAllocation ν r) id) ↔ _
    rw [linearRank_lipschitz_iff ν r hr hr0,hZ,fairRankEssentiallyBounded_iff_logpatch μ hR hRm]
  have hPower (a : ℝ) (ha : 0<a) (ha1 : a<1) :
      (h=0 ∧ RateAtZero D (fun ε=>ε^a))↔
        μ (⋂ n,R n)=0 ∧ fairRankWeakMomentFinite μ R (a/(1-a)) := by
    change (_ ∧ RateAtZero (linearRankAllocation ν r) (fun ε=>ε^a)) ↔ _
    rw [linearRank_weak_power_iff ν r hr hr0 ha ha1,hZ,fairRankWeakMoment_iff_allocation μ R hRm]
  have hh₁ := (hAll 1 zero_lt_one le_rfl).trans (by simpa only [Real.rpow_one] using hLin)
  have hh₂ := (hAve 1 zero_lt_one le_rfl).trans (by simpa only [Real.rpow_one] using hLin)
  exact ⟨by simpa only [Real.rpow_one] using hh₁,by simpa only [Real.rpow_one] using hh₂,
    fun a ha ha1=>⟨(hAll a ha ha1.le).trans (hPower a ha ha1),
      (hAve a ha ha1.le).trans (hPower a ha ha1)⟩⟩

#print axioms printed_all_and_lebesgue_rank_rates
end
end InvariantsAndUniversality.MeasureGeometry
