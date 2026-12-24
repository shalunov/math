module

public import IUObservableCuts1052Stock
import all IUObservableCuts1052Stock
import all IUObservableAnalyticOrderStock
public import MeasureGeometry
public import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Tactic.Positivity

@[expose] public section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal BigOperators Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.IntermediateAttainment
set_option maxHeartbeats 6500000

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure CarriedSubplan (a : Measure X) (b : Measure Y) (R : Set (X×Y)) where
  law : Measure (X×Y)
  first : law.fst≤a
  second : law.snd≤b
  onRel : ∀ᵐ z ∂law,z∈R

instance {a : Measure X} [IsFiniteMeasure a] {b : Measure Y} {R : Set (X×Y)}
    (p : CarriedSubplan a b R) : IsFiniteMeasure p.law := by
  constructor
  have h := p.first univ
  rw [Measure.fst_univ] at h
  exact h.trans_lt (measure_lt_top a _)

def CarriedSubplan.zero (a : Measure X) (b : Measure Y) (R : Set (X×Y)) : CarriedSubplan a b R :=
  ⟨0,by rw [Measure.fst_zero];exact Measure.zero_le _,by rw [Measure.snd_zero];exact Measure.zero_le _,by simp⟩

def CarriedSubplan.extend {a : Measure X} {b : Measure Y} [IsFiniteMeasure a] [IsFiniteMeasure b] {R : Set (X×Y)}
    (p : CarriedSubplan a b R) (q : CarriedSubplan (a-p.law.fst) (b-p.law.snd) R) :
    CarriedSubplan a b R := by
  refine ⟨p.law+q.law,?_,?_,ae_add_measure_iff.mpr ⟨p.onRel,q.onRel⟩⟩
  · rw [Measure.fst_add,add_comm]
    calc
      _ ≤ (a-p.law.fst)+p.law.fst := add_le_add q.first le_rfl
      _ = a := Measure.sub_add_cancel_of_le p.first
  · rw [Measure.snd_add,add_comm]
    calc
      _ ≤ (b-p.law.snd)+p.law.snd := add_le_add q.second le_rfl
      _ = b := Measure.sub_add_cancel_of_le p.second

theorem choose_half_carried_mass (a : Measure X) [IsFiniteMeasure a] (b : Measure Y) (R : Set (X×Y)) :
    ∃ p : CarriedSubplan a b R, (⨆ q : CarriedSubplan a b R,q.law univ)/2≤p.law univ := by
  let v := ⨆ q : CarriedSubplan a b R,q.law univ
  have hV : v≤a univ := iSup_le fun p=> by simpa only [Measure.fst_univ] using p.first univ
  by_cases h : v=0
  · exact ⟨CarriedSubplan.zero a b R,(show v/2≤_ by rw [h,ENNReal.zero_div];exact bot_le)⟩
  · have ht : v/2<v := ENNReal.half_lt_self h ((hV.trans_lt (measure_lt_top a _)).ne)
    obtain ⟨p,hp⟩ := lt_iSup_iff.mp ht
    exact ⟨p,hp.le⟩

/-- The original physical greedy completion, with no standard-Borel
structures on either space. Positive appendability at the residual
of the limit is the only non-algebraic hypothesis. -/
theorem greedy_carried_full_marginals (a : Measure X) (b : Measure Y)
    [IsFiniteMeasure a] [IsFiniteMeasure b] (R : Set (X×Y)) (hmass : a univ=b univ)
    (hAppend : ∀ p : CarriedSubplan a b R,(a-p.law.fst) univ≠0→
      ∃ q : CarriedSubplan (a-p.law.fst) (b-p.law.snd) R,q.law univ≠0) :
    ∃ q : CarriedSubplan a b R,q.law.fst=a ∧ q.law.snd=b := by
  let chosen (p : CarriedSubplan a b R) :=
    Classical.choose (choose_half_carried_mass (a-p.law.fst) (b-p.law.snd) R)
  let P : ℕ→CarriedSubplan a b R :=
    Nat.rec (CarriedSubplan.zero a b R) (fun _ p=>p.extend (chosen p))
  let u (n : ℕ) := (chosen (P n)).law
  let w := Measure.sum u
  have qn (n : ℕ) : (∑ k∈Finset.range n,u k)=(P n).law := by
    induction n with
    | zero => simp [P,CarriedSubplan.zero]
    | succ n ih => rw [Finset.sum_range_succ,ih]; rfl
  have hF (n : ℕ) : (∑ k∈Finset.range n,(u k).fst)=(P n).law.fst := by
    change (∑ k∈Finset.range n,(u k).map Prod.fst)=_
    rw [←Measure.map_finset_sum measurable_fst.aemeasurable,qn]
    rfl
  have hS (n : ℕ) : (∑ k∈Finset.range n,(u k).snd)=(P n).law.snd := by
    change (∑ k∈Finset.range n,(u k).map Prod.snd)=_
    rw [←Measure.map_finset_sum measurable_snd.aemeasurable,qn]
    rfl
  have hFax : w.fst≤a := by
    refine Measure.le_iff.mpr fun s hs=>?_
    change (w.map Prod.fst) s≤a s
    rw [Measure.map_sum measurable_fst.aemeasurable,Measure.sum_apply _ hs,ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n=>?_
    change ∑ k∈Finset.range n,(u k).fst s≤_
    rw [←Measure.finsetSum_apply,hF]
    exact (P n).first s
  have hSay : w.snd≤b := by
    refine Measure.le_iff.mpr fun s hs=>?_
    change (w.map Prod.snd) s≤b s
    rw [Measure.map_sum measurable_snd.aemeasurable,Measure.sum_apply _ hs,ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n=>?_
    change ∑ k∈Finset.range n,(u k).snd s≤_
    rw [←Measure.finsetSum_apply,hS]
    exact (P n).second s
  let p : CarriedSubplan a b R := ⟨w,hFax,hSay,Measure.ae_sum_iff.mpr fun k=>(chosen (P k)).onRel⟩
  let _ : IsFiniteMeasure w.fst := isFiniteMeasure_of_le a hFax
  let _ : IsFiniteMeasure w.snd := isFiniteMeasure_of_le b hSay
  let _ : IsFiniteMeasure w := ⟨by
    rw [←Measure.fst_univ];exact measure_lt_top w.fst _⟩
  have hsub (n : ℕ) : (P n).law≤w := by
    refine Measure.le_iff.mpr fun s hs=>?_
    rw [←qn,Measure.finsetSum_apply,show w=Measure.sum u from rfl,Measure.sum_apply _ hs,
      ENNReal.tsum_eq_iSup_nat]
    exact le_iSup (fun n=>∑ k∈Finset.range n,u k s) n
  have hZero : (a-w.fst) univ=0 := by
    by_contra hpos
    obtain ⟨q,hq⟩ := hAppend p hpos
    have ba (n : ℕ) : a-w.fst≤a-(P n).law.fst := by
      have : IsFiniteMeasure (P n).law.fst := isFiniteMeasure_of_le a (P n).first
      refine Measure.le_iff.mpr fun s hs=>?_
      rw [Measure.sub_apply hs hFax,Measure.sub_apply hs (P n).first]
      exact tsub_le_tsub_left ((Measure.map_mono (hsub n) measurable_fst) s) _
    have bb (n : ℕ) : b-w.snd≤b-(P n).law.snd := by
      have : IsFiniteMeasure (P n).law.snd := isFiniteMeasure_of_le b (P n).second
      refine Measure.le_iff.mpr fun s hs=>?_
      rw [Measure.sub_apply hs hSay,Measure.sub_apply hs (P n).second]
      exact tsub_le_tsub_left ((Measure.map_mono (hsub n) measurable_snd) s) _
    let qb (n : ℕ) : CarriedSubplan (a-(P n).law.fst) (b-(P n).law.snd) R :=
      ⟨q.law,q.first.trans (ba n),q.second.trans (bb n),q.onRel⟩
    have lower (n : ℕ) : q.law univ/2≤u n univ := by
      have h := Classical.choose_spec (choose_half_carried_mass (a-(P n).law.fst) (b-(P n).law.snd) R)
      have H := le_iSup (fun t : CarriedSubplan (a-(P n).law.fst)
        (b-(P n).law.snd) R=>t.law univ) (qb n)
      change (qb n).law univ/2≤(chosen (P n)).law univ
      exact (ENNReal.div_le_div_right H 2).trans h
    have hz : q.law univ/2≠0 := (ENNReal.half_pos hq).ne'
    have hinf := ENNReal.tsum_le_tsum lower
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hz,←Measure.sum_apply _ MeasurableSet.univ] at hinf
    exact (not_le_of_gt (measure_lt_top w univ)) hinf
  have hx : w.fst=a := by
    have he := Measure.sub_add_cancel_of_le hFax
    rw [Measure.measure_univ_eq_zero.mp hZero,zero_add] at he
    exact he
  have hZeroY : (b-w.snd) univ=0 := by
    rw [Measure.sub_apply MeasurableSet.univ hSay,←hmass,Measure.snd_univ,←Measure.fst_univ (ρ:=w),hx,tsub_self]
  have hy : w.snd=b := by
    have he := Measure.sub_add_cancel_of_le hSay
    rw [Measure.measure_univ_eq_zero.mp hZeroY,zero_add] at he
    exact he
  exact ⟨p,hx,hy⟩

end InvariantsUniversality.InvariantChoice.IntermediateAttainment
end
#print axioms InvariantsUniversality.InvariantChoice.IntermediateAttainment.greedy_carried_full_marginals



@[expose] public section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open InvariantsUniversality.InvariantChoice.ObservableOrder
open scoped ENNReal BigOperators Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.IntermediateAttainment
set_option maxHeartbeats 6500000

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def UnivMeasurableRelation (R : Set (X×Y)) : Prop :=
  ∀ p : Measure (X×Y),IsFiniteMeasure p→NullMeasurableSet R p

def LeftTrace (G : MeasurableSpace (X⊕Y)) (a : Measure X) : @Measure (X⊕Y) G :=
  @Measure.map X (X⊕Y) _ G Sum.inl a

def RightTrace (G : MeasurableSpace (X⊕Y)) (b : Measure Y) : @Measure (X⊕Y) G :=
  @Measure.map Y (X⊕Y) _ G Sum.inr b

def EdgeCompatible (G : MeasurableSpace (X⊕Y)) (R : Set (X×Y)) : Prop :=
  ∀ U : Set (X⊕Y),@MeasurableSet (X⊕Y) G U→
    ∀ z∈R,Sum.inl z.1∈U ↔ Sum.inr z.2∈U

def PositiveMatching (G : MeasurableSpace (X⊕Y)) (R : Set (X×Y)) : Prop :=
  ∀ (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      LeftTrace G μ=RightTrace G ν→
        ∃ P : ObservableCoupling μ ν,P.law R ≠ 0

theorem leftTrace_map_measurable (G : MeasurableSpace (X⊕Y))
    (hG : G ≤ (Sum.instMeasurableSpace : MeasurableSpace (X⊕Y))) : @Measurable X (X⊕Y) _ G Sum.inl :=
  fun _ h=>measurable_inl (hG _ h)

theorem rightTrace_map_measurable (G : MeasurableSpace (X⊕Y))
    (hG : G ≤ (Sum.instMeasurableSpace : MeasurableSpace (X⊕Y))) : @Measurable Y (X⊕Y) _ G Sum.inr :=
  fun _ h=>measurable_inr (hG _ h)

theorem trace_carried_equal (G : MeasurableSpace (X⊕Y)) (hG : G ≤ (Sum.instMeasurableSpace : MeasurableSpace (X⊕Y)))
    (R : Set (X×Y)) (hC : EdgeCompatible G R) (p : Measure (X×Y)) (hR : ∀ᵐ z ∂p,z∈R) :
    LeftTrace G p.fst=RightTrace G p.snd := by
  let _ : MeasurableSpace (X⊕Y) := G
  ext U hU
  have ml := leftTrace_map_measurable G hG hU
  have mr := rightTrace_map_measurable G hG hU
  simp only [LeftTrace,RightTrace,Measure.map_apply (leftTrace_map_measurable G hG) hU,
    Measure.map_apply (rightTrace_map_measurable G hG) hU,Measure.fst_apply ml,Measure.snd_apply mr]
  apply measure_congr
  exact hR.mono fun z hz=>propext (hC U hU z hz)

theorem trace_mass_eq (G : MeasurableSpace (X⊕Y)) (hG : G ≤ (Sum.instMeasurableSpace : MeasurableSpace (X⊕Y)))
    (a : Measure X) (b : Measure Y) (h : LeftTrace G a=RightTrace G b) : a univ=b univ := by
  have he := congrArg (fun p : @Measure (X⊕Y) G=>p univ) h
  simpa only [LeftTrace,RightTrace,Measure.map_apply (leftTrace_map_measurable G hG) MeasurableSet.univ,
    Measure.map_apply (rightTrace_map_measurable G hG) MeasurableSet.univ,preimage_univ] using he

theorem trace_residual_equal (G : MeasurableSpace (X⊕Y)) (hG : G ≤ (Sum.instMeasurableSpace : MeasurableSpace (X⊕Y))) (R : Set (X×Y))
    (hC : EdgeCompatible G R) (a : Measure X) (b : Measure Y) [IsFiniteMeasure a]
    [IsFiniteMeasure b] (ha : LeftTrace G a=RightTrace G b) (p : CarriedSubplan a b R) :
    LeftTrace G (a-p.law.fst)=RightTrace G (b-p.law.snd) := by
  let _ : MeasurableSpace (X⊕Y) := G
  have hP : LeftTrace G p.law.fst=RightTrace G p.law.snd := trace_carried_equal G hG R hC p.law p.onRel
  have hl : LeftTrace G (a-p.law.fst)+LeftTrace G p.law.fst=LeftTrace G a := by
    rw [LeftTrace,LeftTrace,←Measure.map_add _ _ (leftTrace_map_measurable G hG),
      Measure.sub_add_cancel_of_le p.first,LeftTrace]
  have hr : RightTrace G (b-p.law.snd)+RightTrace G p.law.snd=RightTrace G b := by
    rw [RightTrace,RightTrace,←Measure.map_add _ _ (rightTrace_map_measurable G hG),
      Measure.sub_add_cancel_of_le p.second,RightTrace]
  rw [hP,ha,←hr] at hl
  have fin : IsFiniteMeasure (RightTrace G p.law.snd) :=
    inferInstanceAs (IsFiniteMeasure (p.law.snd.map (Sum.inr : Y→X⊕Y)))
  exact le_antisymm
    (InvariantsAndUniversality.MeasureGeometry.finite_measure_add_le_cancel_right hl.le)
    (InvariantsAndUniversality.MeasureGeometry.finite_measure_add_le_cancel_right hl.ge)

theorem positive_carried_finite_budgets (G : MeasurableSpace (X⊕Y)) (hG : G ≤ (Sum.instMeasurableSpace : MeasurableSpace (X⊕Y)))
    (R : Set (X×Y)) (hR : UnivMeasurableRelation R) (hPos : PositiveMatching G R)
    (a : Measure X) (b : Measure Y) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hEq : LeftTrace G a=RightTrace G b) (hNZ : a univ≠0) :
    ∃ q : CarriedSubplan a b R,q.law univ≠0 := by
  let r := a univ
  have hrt : r≠∞ := measure_ne_top a _
  have hm : b univ=r := (trace_mass_eq G hG a b hEq).symm
  let μ := r⁻¹ • a
  let ν := r⁻¹ • b
  have : IsProbabilityMeasure μ :=
    ⟨by change r⁻¹ • a univ=1;exact ENNReal.inv_mul_cancel hNZ hrt⟩
  have : IsProbabilityMeasure ν :=
    ⟨by change r⁻¹ • b univ=1;rw [hm];exact ENNReal.inv_mul_cancel hNZ hrt⟩
  have hT : LeftTrace G μ=RightTrace G ν := by
    let _ : MeasurableSpace (X⊕Y) := G
    change μ.map (Sum.inl : X→X⊕Y)=ν.map (Sum.inr : Y→X⊕Y)
    rw [show μ=r⁻¹ • a from rfl,show ν=r⁻¹ • b from rfl,
      Measure.map_smul _ (leftTrace_map_measurable G hG).aemeasurable,
      Measure.map_smul _ (rightTrace_map_measurable G hG).aemeasurable]
    exact congrArg (fun p : @Measure (X⊕Y) G=>r⁻¹ • p) hEq
  obtain ⟨P,hMass⟩ := hPos μ ν hT
  let d := P.law.restrict R
  have hn := hR P.law inferInstance
  have hdX : d.fst≤μ := (Measure.map_mono Measure.restrict_le_self measurable_fst).trans_eq P.first
  have hdY : d.snd≤ν := (Measure.map_mono Measure.restrict_le_self measurable_snd).trans_eq P.second
  have hhX : r • μ=a := by
    rw [show μ=r⁻¹ • a from rfl,smul_smul,ENNReal.mul_inv_cancel hNZ hrt,one_smul]
  have hhY : r • ν=b := by
    rw [show ν=r⁻¹ • b from rfl,smul_smul,ENNReal.mul_inv_cancel hNZ hrt,one_smul]
  let w := r • d
  have hwX : w.fst≤a := by
    change (r • d).map Prod.fst ≤ a
    rw [Measure.map_smul _ measurable_fst.aemeasurable,←hhX]
    intro s
    simp only [Measure.smul_apply,smul_eq_mul]
    gcongr
    exact hdX
  have hwY : w.snd≤b := by
    change (r • d).map Prod.snd ≤ b
    rw [Measure.map_smul _ measurable_snd.aemeasurable,←hhY]
    intro s
    simp only [Measure.smul_apply,smul_eq_mul]
    gcongr
    exact hdY
  have hwR : ∀ᵐ z ∂w,z∈R := Measure.ae_smul_measure (ae_restrict_mem₀ hn) r
  refine ⟨⟨w,hwX,hwY,hwR⟩,?_⟩
  change (r • d) univ≠0
  rw [Measure.smul_apply,smul_eq_mul,show d=P.law.restrict R from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact mul_ne_zero hNZ hMass

theorem carried_coupling_of_trace_agreement (G : MeasurableSpace (X⊕Y)) (hG : G ≤ (Sum.instMeasurableSpace : MeasurableSpace (X⊕Y)))
    (R : Set (X×Y)) (hR : UnivMeasurableRelation R) (hC : EdgeCompatible G R) (hPos : PositiveMatching G R)
    (a : Measure X) (b : Measure Y) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hEq : LeftTrace G a=RightTrace G b) :
    ∃ p : CarriedSubplan a b R,p.law.fst=a ∧ p.law.snd=b :=
  greedy_carried_full_marginals a b R (trace_mass_eq G hG a b hEq) fun p h=>
    positive_carried_finite_budgets G hG R hR hPos _ _
      (trace_residual_equal G hG R hC a b hEq p) h

end InvariantsUniversality.InvariantChoice.IntermediateAttainment
end
#print axioms InvariantsUniversality.InvariantChoice.IntermediateAttainment.carried_coupling_of_trace_agreement



@[expose] public section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
open InvariantsUniversality.InvariantChoice.ObservableOrder
open InvariantsUniversality.Transport.ComputedObstruction
open scoped ENNReal BigOperators Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.IntermediateAttainment
set_option maxHeartbeats 7500000

theorem probability_measure_meet_discrepancy_max {T : Type*} [MeasurableSpace T]
    (α β : Measure T) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    ∃ U : Set T,MeasurableSet U ∧ |α.real U-β.real U|=1-(α⊓β).real univ ∧
      ∀ V : Set T,MeasurableSet V→|α.real V-β.real V|≤1-(α⊓β).real univ := by
  let c := α⊓β
  let l := α-c
  let r := β-c
  have hca : c≤α := inf_le_left
  have hcb : c≤β := inf_le_right
  have : IsFiniteMeasure c := isFiniteMeasure_of_le α hca
  have hl : l+c=α := Measure.sub_add_cancel_of_le hca
  have hr : r+c=β := Measure.sub_add_cancel_of_le hcb
  have er (p q t : Measure T) [IsFiniteMeasure p] [IsFiniteMeasure q] (e : p+q=t) (U : Set T) :
      p.real U+q.real U=t.real U := by
    simp only [measureReal_def]
    rw [←ENNReal.toReal_add (measure_ne_top p U) (measure_ne_top q U),←Measure.add_apply,e]
  have hfit (V : Set T) : α.real V-β.real V=l.real V-r.real V := by
    linarith [er l c α hl V,er r c β hr V]
  have hL : l.real univ=1-c.real univ := by linarith [er l c α hl univ,probReal_univ (μ:=α)]
  have hR : r.real univ=1-c.real univ := by linarith [er r c β hr univ,probReal_univ (μ:=β)]
  obtain ⟨W,hW,hWl,hWr⟩ := finite_measure_meet_residuals_singular α β
  have hlx : l.real W=0 := by rw [measureReal_def,hWl,ENNReal.toReal_zero]
  have hrx : r.real Wᶜ=0 := by rw [measureReal_def,hWr,ENNReal.toReal_zero]
  have hc := measureReal_add_measureReal_compl (μ:=l) hW
  refine ⟨Wᶜ,hW.compl,?_,?_⟩
  · rw [hfit,hrx,sub_zero,abs_of_nonneg measureReal_nonneg]
    linarith
  · intro V _
    rw [hfit]
    apply abs_le.mpr
    have hlm := measureReal_mono (μ:=l) (subset_univ V)
    have hrm := measureReal_mono (μ:=r) (subset_univ V)
    constructor <;> linarith [measureReal_nonneg (μ:=l) (s:=V),measureReal_nonneg (μ:=r) (s:=V)]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def TraceGap (G : MeasurableSpace (X⊕Y)) (μ : Measure X) (ν : Measure Y) (U : Set (X⊕Y)) : ℝ :=
  |(LeftTrace G μ).real U-(RightTrace G ν).real U|

def TraceDistance (G : MeasurableSpace (X⊕Y)) (μ : Measure X) (ν : Measure Y) : ℝ :=
  sSup (TraceGap G μ ν '' {U | @MeasurableSet (X⊕Y) G U})

theorem traceDistance_max_meet (G : MeasurableSpace (X⊕Y)) (hG : G ≤ Sum.instMeasurableSpace)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    1-((LeftTrace G μ)⊓(RightTrace G ν)).real univ = TraceDistance G μ ν ∧
    ∃ U : Set (X⊕Y),@MeasurableSet (X⊕Y) G U ∧ TraceGap G μ ν U=TraceDistance G μ ν ∧
      ∀ V : Set (X⊕Y),@MeasurableSet (X⊕Y) G V→TraceGap G μ ν V≤TraceDistance G μ ν := by
  let _ : MeasurableSpace (X⊕Y) := G
  have : IsProbabilityMeasure (LeftTrace G μ) := (Measure.isProbabilityMeasure_map_iff (leftTrace_map_measurable G hG).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (RightTrace G ν) := (Measure.isProbabilityMeasure_map_iff (rightTrace_map_measurable G hG).aemeasurable).mpr inferInstance
  obtain ⟨U,hU,hEq,hLe⟩ := probability_measure_meet_discrepancy_max (LeftTrace G μ) (RightTrace G ν)
  let c := 1-((LeftTrace G μ)⊓(RightTrace G ν)).real univ
  have hm : c∈TraceGap G μ ν '' {U | MeasurableSet U} := ⟨U,hU,hEq⟩
  have hb : ∀ x∈TraceGap G μ ν '' {U | MeasurableSet U},x≤c := by
    rintro _ ⟨V,hV,rfl⟩
    exact hLe V hV
  have eq : TraceDistance G μ ν=c :=
    (csSup_le ⟨c,hm⟩ hb).antisymm (le_csSup ⟨c,hb⟩ hm)
  exact ⟨eq.symm,⟨U,hU,hEq.trans eq.symm,fun V hV=>(hLe V hV).trans_eq eq.symm⟩⟩

theorem trace_distance_agreement {G : MeasurableSpace (X⊕Y)} {μ : Measure X} {ν : Measure Y}
    (e : LeftTrace G μ=RightTrace G ν) : TraceDistance G μ ν=0 := by
  have h (U : Set (X⊕Y)) : TraceGap G μ ν U=0 := by simp [TraceGap,e]
  unfold TraceDistance
  have he : TraceGap G μ ν '' {U | @MeasurableSet (X⊕Y) G U}={0} := by
    ext r
    exact ⟨fun ⟨U,_,hr⟩=>mem_singleton_iff.mpr (hr.symm.trans (h U)),
      fun hr=>⟨∅,MeasurableSet.empty,(h ∅).trans (mem_singleton_iff.mp hr).symm⟩⟩
  rw [he,csSup_singleton]

theorem trace_gap_le_primal (G : MeasurableSpace (X⊕Y)) (hG : G ≤ Sum.instMeasurableSpace)
    (R : Set (X×Y)) (hC : EdgeCompatible G R)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U : Set (X⊕Y)) (hU : @MeasurableSet (X⊕Y) G U) :
    TraceGap G μ ν U≤ObservableInfimum μ ν R := by
  let _ : MeasurableSpace (X⊕Y) := G
  let Q (x y : X⊕Y) := ∀ V : Set (X⊕Y),MeasurableSet V→(x∈V↔y∈V)
  have hP (x : X) (y : Y) (hxy : (x,y)∈R) : Q (Sum.inl x) (Sum.inr y) :=
    fun V hV=>hC V hV (x,y) hxy
  have hU' : IsOrderUpset Q U := by
    intro x y hx he
    exact (he U hU).mp hx
  have hUc : IsOrderUpset Q Uᶜ := by
    intro x y hx he hy
    exact hx ((he U hU).mpr hy)
  have h1 := observableGap_le_original_infimum μ ν (leftTrace_map_measurable G hG)
    (rightTrace_map_measurable G hG) hP hU hU'
  have h2 := observableGap_le_original_infimum μ ν (leftTrace_map_measurable G hG)
    (rightTrace_map_measurable G hG) hP hU.compl hUc
  have : IsProbabilityMeasure (LeftTrace G μ) := (Measure.isProbabilityMeasure_map_iff (leftTrace_map_measurable G hG).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (RightTrace G ν) := (Measure.isProbabilityMeasure_map_iff (rightTrace_map_measurable G hG).aemeasurable).mpr inferInstance
  change (LeftTrace G μ).real U-(RightTrace G ν).real U≤_ at h1
  change (LeftTrace G μ).real Uᶜ-(RightTrace G ν).real Uᶜ≤_ at h2
  rw [measureReal_compl hU,measureReal_compl hU,probReal_univ,probReal_univ] at h2
  change |(LeftTrace G μ).real U-(RightTrace G ν).real U|≤_
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem trace_meet_carried (G : MeasurableSpace (X⊕Y)) (hG : G ≤ Sum.instMeasurableSpace)
    (R : Set (X×Y)) (hR : UnivMeasurableRelation R) (hC : EdgeCompatible G R) (hPos : PositiveMatching G R)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ w : CarriedSubplan μ ν R,w.law univ=ENNReal.ofReal (((LeftTrace G μ)⊓(RightTrace G ν)).real univ) := by
  let _ : MeasurableSpace (X⊕Y) := G
  let c : @Measure (X⊕Y) G := LeftTrace G μ⊓RightTrace G ν
  have : IsProbabilityMeasure (LeftTrace G μ) := (Measure.isProbabilityMeasure_map_iff (leftTrace_map_measurable G hG).aemeasurable).mpr inferInstance
  have : IsFiniteMeasure c := isFiniteMeasure_of_le (LeftTrace G μ) inf_le_left
  obtain ⟨a,ha,ea⟩ := exists_le_with_map_eq (Sum.inl : X→X⊕Y)
    (leftTrace_map_measurable G hG) μ c inf_le_left
  obtain ⟨b,hb,eb⟩ := exists_le_with_map_eq (Sum.inr : Y→X⊕Y)
    (rightTrace_map_measurable G hG) ν c inf_le_right
  have : IsFiniteMeasure a := isFiniteMeasure_of_le μ ha
  have : IsFiniteMeasure b := isFiniteMeasure_of_le ν hb
  obtain ⟨w,ew,_⟩ := carried_coupling_of_trace_agreement G hG R hR hC hPos a b (ea.trans eb.symm)
  let P : CarriedSubplan μ ν R := ⟨w.law,w.first.trans ha,w.second.trans hb,w.onRel⟩
  refine ⟨P,?_⟩
  change w.law univ=ENNReal.ofReal (c.real univ)
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top c _),←ea,
    Measure.map_apply (leftTrace_map_measurable G hG) MeasurableSet.univ,preimage_univ]
  exact (Measure.fst_univ (ρ:=w.law)).symm.trans (congrArg (fun m : Measure X=>m univ) ew)

end InvariantsUniversality.InvariantChoice.IntermediateAttainment
end
#print axioms InvariantsUniversality.InvariantChoice.IntermediateAttainment.trace_meet_carried



@[expose] public section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open InvariantsUniversality.InvariantChoice.ObservableOrder
open InvariantsUniversality.Transport.ComputedObstruction
open scoped ENNReal BigOperators Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.IntermediateAttainment
set_option maxHeartbeats 8000000

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def IntermediateCost {μ : Measure X} {ν : Measure Y} (R : Set (X×Y)) (p : ObservableCoupling μ ν) : ℝ :=
  1-p.law.real R

def IntermediateInfimum (μ : Measure X) (ν : Measure Y) (R : Set (X×Y)) : ℝ :=
  sInf (range fun p : ObservableCoupling μ ν=>IntermediateCost R p)

def IntermediateValue (G : MeasurableSpace (X⊕Y)) (R : Set (X×Y)) : Prop :=
  ∀ (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    TraceDistance G μ ν=IntermediateInfimum μ ν R

def IntermediateAttained (G : MeasurableSpace (X⊕Y)) (R : Set (X×Y)) : Prop :=
  ∀ (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    ∃ (p : ObservableCoupling μ ν) (U : Set (X⊕Y)),@MeasurableSet (X⊕Y) G U ∧
      TraceGap G μ ν U=TraceDistance G μ ν ∧ TraceGap G μ ν U=IntermediateCost R p ∧
      IntermediateCost R p=IntermediateInfimum μ ν R

theorem intermediateInfimum_observable (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    (R : Set (X×Y)) (hR : UnivMeasurableRelation R) :
    IntermediateInfimum μ ν R=ObservableInfimum μ ν R := by
  have h (p : ObservableCoupling μ ν) : IntermediateCost R p=p.law.real Rᶜ := by
    have e := measureReal_add_measureReal_compl₀ (hR p.law inferInstance)
    rw [probReal_univ] at e
    change 1-p.law.real R=p.law.real Rᶜ
    linarith
  unfold IntermediateInfimum ObservableInfimum
  exact congrArg sInf (congrArg range (funext h))

theorem intermediateAttained_of_matching (G : MeasurableSpace (X⊕Y)) (hG : G ≤ Sum.instMeasurableSpace)
    (R : Set (X×Y)) (hR : UnivMeasurableRelation R) (hC : EdgeCompatible G R)
    (hPos : PositiveMatching G R) : IntermediateAttained G R := by
  intro μ ν _ _
  obtain ⟨e,⟨U,hU,hEq,_⟩⟩ := traceDistance_max_meet G hG μ ν
  obtain ⟨w,hw⟩ := trace_meet_carried G hG R hR hC hPos μ ν
  obtain ⟨P,_,hle,hPx,hPy⟩ := complete_subplan_by_physical_residual μ ν w.law w.first w.second
  let p : ObservableCoupling μ ν := ⟨P,hPx,hPy⟩
  have h : w.law univ≤P R := by
    rw [←measure_congr (Filter.eventuallyEqSet_univ.2 w.onRel)]
    exact hle R
  rw [hw] at h
  have hreal := ENNReal.toReal_mono (measure_ne_top P R) h
  rw [ENNReal.toReal_ofReal measureReal_nonneg] at hreal
  have hUp : IntermediateCost R p≤TraceDistance G μ ν := by
    change 1-P.real R≤_
    rw [←e]
    exact sub_le_sub_left hreal 1
  have hLow : TraceDistance G μ ν≤IntermediateInfimum μ ν R := by
    rw [←hEq,intermediateInfimum_observable μ ν R hR]
    exact trace_gap_le_primal G hG R hC μ ν U hU
  have hp : IntermediateInfimum μ ν R≤IntermediateCost R p :=
    csInf_le ⟨0,by
      rintro _ ⟨q,rfl⟩
      exact sub_nonneg.mpr ((measureReal_mono (subset_univ R)).trans_eq probReal_univ)⟩ (mem_range_self p)
  exact ⟨p,U,hU,hEq,hEq.trans (hUp.antisymm (hLow.trans hp)).symm,(hUp.trans hLow).antisymm hp⟩

theorem intermediateValue_edgeCompatible (G : MeasurableSpace (X⊕Y)) (hG : G ≤ Sum.instMeasurableSpace)
    (R : Set (X×Y)) (hV : IntermediateValue G R) : EdgeCompatible G R := by
  intro U hU z hz
  let μ : Measure X := Measure.dirac z.1
  let ν : Measure Y := Measure.dirac z.2
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac z.1))
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.dirac z.2))
  let p : ObservableCoupling μ ν := ⟨Measure.dirac z,Measure.map_dirac' measurable_fst _,
    Measure.map_dirac' measurable_snd _⟩
  have h0 : IntermediateCost R p=0 := by
    simp [IntermediateCost,p,measureReal_def,Measure.dirac_apply_of_mem hz]
  have hInf : IntermediateInfimum μ ν R≤0 := by
    rw [←h0]
    apply csInf_le _ (mem_range_self p)
    refine ⟨0,?_⟩
    rintro _ ⟨q,rfl⟩
    exact sub_nonneg.mpr ((measureReal_mono (subset_univ R)).trans_eq probReal_univ)
  obtain ⟨_,⟨_,_,_,hmax⟩⟩ := traceDistance_max_meet G hG μ ν
  have hbound : TraceGap G μ ν U≤0 := (hmax U hU).trans ((hV μ ν).trans_le hInf)
  let _ : MeasurableSpace (X⊕Y) := G
  have hh : (LeftTrace G μ).real U=(RightTrace G ν).real U := by
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _)))
  change ((μ.map (Sum.inl : X→X⊕Y)) U).toReal=((ν.map (Sum.inr : Y→X⊕Y)) U).toReal at hh
  rw [show μ=Measure.dirac z.1 from rfl,show ν=Measure.dirac z.2 from rfl,
    Measure.map_dirac' (leftTrace_map_measurable G hG),Measure.map_dirac' (rightTrace_map_measurable G hG),
    Measure.dirac_apply' _ hU,Measure.dirac_apply' _ hU] at hh
  by_cases hx : Sum.inl z.1∈U <;> by_cases hy : Sum.inr z.2∈U <;> simp_all

theorem intermediateValue_positiveMatching (G : MeasurableSpace (X⊕Y))
    (R : Set (X×Y)) (hV : IntermediateValue G R) : PositiveMatching G R := by
  intro μ ν _ _ h
  have h0 := trace_distance_agreement h
  have hI : IntermediateInfimum μ ν R=0 := (hV μ ν).symm.trans h0
  let _ := observableCoupling_exists μ ν
  by_contra! hn
  have hp : 1≤IntermediateInfimum μ ν R := le_csInf (range_nonempty _) (by
    rintro _ ⟨p,rfl⟩
    simp [IntermediateCost,measureReal_def,hn p])
  rw [hI] at hp
  exact (not_le_of_gt zero_lt_one) hp

theorem intermediateAttained_value (G : MeasurableSpace (X⊕Y)) (R : Set (X×Y))
    (h : IntermediateAttained G R) : IntermediateValue G R := by
  intro μ ν _ _
  obtain ⟨p,U,_,hd,hcost,hopt⟩ := h μ ν
  exact hd.symm.trans (hcost.trans hopt)

/-- The universal-measurability form of the printed equivalence.
Original probability measures, their completed event values, and their
actual countably additive coupling laws are retained throughout. -/
theorem printed_intermediate_attainment_10_6_1 [Nonempty X] [Nonempty Y]
    (G : MeasurableSpace (X⊕Y)) (hG : G ≤ Sum.instMeasurableSpace)
    (R : Set (X×Y)) (hR : UnivMeasurableRelation R) :
    (IntermediateValue G R ↔ IntermediateAttained G R) ∧
    (IntermediateAttained G R ↔ EdgeCompatible G R ∧ PositiveMatching G R) := by
  have hp : (EdgeCompatible G R ∧ PositiveMatching G R)→IntermediateAttained G R :=
    fun h=>intermediateAttained_of_matching G hG R hR h.1 h.2
  have hv : IntermediateValue G R→EdgeCompatible G R ∧ PositiveMatching G R :=
    fun h=>⟨intermediateValue_edgeCompatible G hG R h,intermediateValue_positiveMatching G R h⟩
  exact ⟨⟨fun h=>hp (hv h),intermediateAttained_value G R⟩,
    ⟨fun h=>hv (intermediateAttained_value G R h),hp⟩⟩

theorem printed_measurable_intermediate_attainment_10_6_1 [Nonempty X] [Nonempty Y]
    (G : MeasurableSpace (X⊕Y)) (hG : G ≤ Sum.instMeasurableSpace)
    (R : Set (X×Y)) (hR : MeasurableSet R) :
    (IntermediateValue G R ↔ IntermediateAttained G R) ∧
    (IntermediateAttained G R ↔ EdgeCompatible G R ∧ PositiveMatching G R) :=
  printed_intermediate_attainment_10_6_1 G hG R (fun _ _=>hR.nullMeasurableSet)

end InvariantsUniversality.InvariantChoice.IntermediateAttainment
end
#print axioms InvariantsUniversality.InvariantChoice.IntermediateAttainment.printed_intermediate_attainment_10_6_1
#print axioms InvariantsUniversality.InvariantChoice.IntermediateAttainment.printed_measurable_intermediate_attainment_10_6_1
