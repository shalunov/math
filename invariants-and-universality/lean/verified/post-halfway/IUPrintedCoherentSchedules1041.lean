import AnalyticQuotaStandard
import CompactMoving
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/- From exact IUCoherentScheduleJointMassStock.lean -/
section
open Set Filter Topology TopologicalSpace MeasureTheory
open InvariantsUniversality.Transport.FiniteObservable
open InvariantsUniversality.Transport.AnalyticQuota
open scoped ENNReal Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.CoherentSchedules

theorem joint_narrow_compact_mass_usc {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    UpperSemicontinuous (fun p : ProbabilityMeasure S×Compacts S=>(p.1 : Measure S).real ↑p.2) := by
  intro p c hc
  let δ (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε : 0<c-(p.1 : Measure S).real ↑p.2 := sub_pos.mpr hc
  have ha := eventually_measureReal_cthickening_lt_of_tendsto
    (tendsto_const_nhds (x:=p.1) (f:=atTop)) p.2.isCompact.isClosed ht hε
  obtain ⟨n,hn⟩ := ha.exists
  have hd : 0<δ n := by dsimp [δ]; positivity
  let C := Metric.cthickening (δ n) (p.2 : Set S)
  have hpc : (p.1 : Measure S).real C<c := by
    change (p.1 : Measure S).real C<(p.1 : Measure S).real ↑p.2+(c-(p.1 : Measure S).real ↑p.2) at hn
    linarith
  have hδ := eventually_measureReal_cthickening_lt_of_tendsto
    (continuous_fst.continuousAt : ContinuousAt (fun q : ProbabilityMeasure S×Compacts S=>q.1) p)
    (show IsClosed C from Metric.isClosed_cthickening)
    (r:=fun _=>0) tendsto_const_nhds (sub_pos.mpr hpc)
  have hcc : (p.1 : Measure S).real C + (c-(p.1 : Measure S).real C)=c := by linarith
  have hδ' : ∀ᶠ q : ProbabilityMeasure S×Compacts S in 𝓝 p,(q.1 : Measure S).real C<c := by
    simpa only [Metric.cthickening_zero,(show IsClosed C from Metric.isClosed_cthickening).closure_eq,hcc] using hδ
  have hO : {K : Compacts S | ↑K ⊆ Metric.thickening (δ n) (p.2 : Set S)}∈𝓝 p.2 :=
    (Compacts.isOpen_subsets_of_isOpen Metric.isOpen_thickening).mem_nhds (Metric.self_subset_thickening hd _)
  have hsub := (continuous_snd.continuousAt : ContinuousAt (fun q : ProbabilityMeasure S×Compacts S=>q.2) p).eventually hO
  filter_upwards [hδ',hsub] with q hq hq'
  exact (measureReal_mono (hq'.trans (Metric.thickening_subset_cthickening _ _))).trans_lt hq

theorem compact_finite_score_panel_closed {D V : Type*} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace V] (score : D×V→ℝ) (hus : UpperSemicontinuous score)
    (C : Set D) (hC : IsClosed C) (n : ℕ) :
    IsClosed {v : Fin n→V×ℝ | ∃ d∈C,∀ j,(v j).2≤score (d,(v j).1)} := by
  let P (v : D×(Fin n→V×ℝ)) : Prop := v.1∈C∧∀ j,(v.2 j).2≤score (v.1,(v.2 j).1)
  have hc : IsClosed {v | P v} := by
    have h : IsClosed {w : (D×V)×ℝ | w.2≤score w.1} :=
      upperSemicontinuous_iff_IsClosed_hypograph.mp hus
    have he : {v | P v} = Prod.fst ⁻¹' C ∩ ⋂ j : Fin n,
      (fun v : D×(Fin n→V×ℝ)=>((v.1,(v.2 j).1),(v.2 j).2)) ⁻¹'
        {w : (D×V)×ℝ | w.2≤score w.1} := by ext v; simp [P]
    rw [he]
    exact (hC.preimage continuous_fst).inter (isClosed_iInter fun j=>
      h.preimage ((continuous_fst.prodMk (continuous_fst.comp ((continuous_apply j).comp continuous_snd))).prodMk
        (continuous_snd.comp ((continuous_apply j).comp continuous_snd))))
  have H := isClosedMap_snd_of_compactSpace {v | P v} hc
  convert H using 1
  ext v
  exact ⟨fun ⟨d,hd,hj⟩=>⟨(d,v),⟨hd,hj⟩,rfl⟩,fun ⟨⟨d,u⟩,⟨hd,hj⟩,he⟩=>he ▸ ⟨d,hd,hj⟩⟩

end InvariantsUniversality.InvariantChoice.CoherentSchedules
end
#print axioms InvariantsUniversality.InvariantChoice.CoherentSchedules.joint_narrow_compact_mass_usc
#print axioms InvariantsUniversality.InvariantChoice.CoherentSchedules.compact_finite_score_panel_closed

end

/- From exact IUCoherentSchedulePanelSelectorStock.lean -/
section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open InvariantsUniversality.Transport.AnalyticQuota
open scoped Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.CoherentSchedules
set_option maxHeartbeats 5500000

/-- Finite Borel panels can vary within an equivalence class. Closed
misses for their whole classwise intersection are analytic without
any same-class Borel enumeration or compact-valued selection. -/
theorem invariant_choice_of_finite_score_panels
    {X D V I : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace D] [CompactSpace D] [Nonempty D] [MeasurableSpace D] [BorelSpace D]
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [Countable I]
    (E : Setoid X) (hE : MeasurableSet {p : X×X | E p.1 p.2})
    (score : D×V→ℝ) (hus : UpperSemicontinuous score)
    (v : I→X→V) (hv : ∀ i,Measurable (v i)) (a : I→X→ℝ) (ha : ∀ i,Measurable (a i))
    (hFinite : ∀ (x : X) (n : ℕ) (u : Fin n→I×X), (∀ j,E x (u j).2) →
      ∃ d : D,∀ j,a (u j).1 (u j).2≤score (d,v (u j).1 (u j).2)) :
    ∃ f : X→D,Measurable f ∧ (∀ x y,E x y→f x=f y) ∧
      ∀ i x,a i x≤score (f x,v i x) := by
  let J (x : X) := {t : I×X // E x t.2}
  let K (t : I×X) : Set D := {d | a t.1 t.2≤score (d,v t.1 t.2)}
  have hk (t : I×X) : IsClosed (K t) := by
    have h := upperSemicontinuous_iff_IsClosed_hypograph.mp hus
    exact h.preimage ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  let F (x : X) := ⋂ j : J x,K j.1
  have hF (x : X) (d : D) : d∈F x ↔ ∀ t : I×X,E x t.2→d∈K t := by
    change d∈(⋂ j : J x,K j.1) ↔ _
    rw [mem_iInter]
    exact ⟨fun h t ht=>h ⟨t,ht⟩,fun h t=>h t.1 t.2⟩
  have fc (x : X) : IsClosed (F x) := isClosed_iInter fun _=>hk _
  have fn (x : X) : (F x).Nonempty := by
    rw [←univ_inter (F x)]
    apply isCompact_univ.inter_iInter_nonempty _ (fun _=>hk _)
    intro s
    let e := s.equivFin
    obtain ⟨d,hd⟩ := hFinite x s.card (fun j=>(e.symm j).val.val)
      (fun j=>(e.symm j).val.property)
    refine ⟨d,mem_univ _,mem_iInter.mpr fun t=>mem_iInter.mpr fun ht=>?_⟩
    simpa [K] using hd (e ⟨t,ht⟩)
  have fi (x y : X) (h : E x y) : F x=F y := by
    ext d
    rw [hF,hF]
    exact ⟨fun u t ht=>u t (E.trans h ht),fun u t ht=>u t (E.trans (E.symm h) ht)⟩
  have hm (C : Set D) (hC : IsClosed C) : AnalyticSet {x | ¬(F x∩C).Nonempty} := by
    let Panel (n : ℕ) (tag : Fin n→I) : Set (X×(Fin n→X)) :=
      {p | (∀ j,E p.1 (p.2 j)) ∧ ¬(C ∩ ⋂ j,K (tag j,p.2 j)).Nonempty}
    have pB (n : ℕ) (tag : Fin n→I) : MeasurableSet (Panel n tag) := by
      let g (p : X×(Fin n→X)) (j : Fin n) : V×ℝ := (v (tag j) (p.2 j),a (tag j) (p.2 j))
      have hg : Measurable g := measurable_pi_iff.mpr fun j=>
        ((hv (tag j)).comp ((measurable_pi_apply j).comp measurable_snd)).prodMk
          ((ha (tag j)).comp ((measurable_pi_apply j).comp measurable_snd))
      let Ctest := {q : Fin n→V×ℝ | ∃ d∈C,∀ j,(q j).2≤score (d,(q j).1)}
      have htest : IsClosed Ctest := compact_finite_score_panel_closed score hus C hC n
      have he : Panel n tag =
          (⋂ j : Fin n,(fun p : X×(Fin n→X)=>(p.1,p.2 j)) ⁻¹' {q : X×X | E q.1 q.2}) ∩
            (g ⁻¹' Ctest)ᶜ := by ext p; simp [Panel,Ctest,g,K,Set.Nonempty]
      rw [he]
      exact (MeasurableSet.iInter fun j=>hE.preimage
        (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).inter
          (htest.measurableSet.preimage hg).compl
    have eq : {x | ¬(F x∩C).Nonempty} = ⋃ n : ℕ,⋃ tag : Fin n→I,Prod.fst '' Panel n tag := by
      ext x
      simp only [mem_ofPred_eq,mem_iUnion]
      constructor
      · intro hx
        have hd : Disjoint C (⋂ t : J x,K t.val) := by
          rw [Set.disjoint_iff_inter_eq_empty,inter_comm]
          exact Set.not_nonempty_iff_eq_empty.mp hx
        obtain ⟨s,hs⟩ := hC.isCompact.elim_finite_subfamily_closed (fun t : J x=>K t.val) (fun _=>hk _) hd
        let e := s.equivFin
        let t (j : Fin s.card) := (e.symm j).val.val
        let tag (j : Fin s.card) := (t j).1
        let u (j : Fin s.card) := (t j).2
        refine ⟨s.card,tag,⟨(x,u),⟨fun j=>(e.symm j).val.2,?_⟩,rfl⟩⟩
        rintro ⟨d,hdC,hi⟩
        exact Set.disjoint_left.mp hs hdC (mem_iInter.mpr fun p=>mem_iInter.mpr fun hp=>by
          simpa [t,tag,u] using mem_iInter.mp hi (e ⟨p,hp⟩))
      · rintro ⟨n,tag,⟨⟨z,u⟩,⟨he,hn⟩,rfl⟩⟩ ⟨d,hdF,hdC⟩
        exact hn ⟨d,hdC,mem_iInter.mpr fun j=>(hF z d).mp hdF (tag j,u j) (he j)⟩
    rw [eq]
    exact AnalyticSet.iUnion fun n=>AnalyticSet.iUnion fun tag=>(pB n tag).analyticSet.image_of_continuous continuous_fst
  obtain ⟨f,hf,hI,hr⟩ := invariant_borel_compact_selector E hE.analyticSet F fc fn fi hm
  exact ⟨f,hf,hI,fun i x=>(hF x (f x)).mp (hr x) (i,x) (E.refl x)⟩

end InvariantsUniversality.InvariantChoice.CoherentSchedules
end
#print axioms InvariantsUniversality.InvariantChoice.CoherentSchedules.invariant_choice_of_finite_score_panels

end

/- From exact IUCoherentSchedules1041Stock.lean -/
section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.CoherentSchedules
set_option maxHeartbeats 6500000

/-- The book's positive accuracy index is j+1, with j indexed by ℕ. -/
def dyadicScheduleError (j : ℕ) : ℝ := (1/2)^(j+1)
theorem dyadicScheduleError_pos (j : ℕ) : 0<dyadicScheduleError j := by
  unfold dyadicScheduleError
  positivity

theorem dyadicScheduleError_tendsto : Tendsto dyadicScheduleError atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:= (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_const (1/2)
  change Tendsto (fun j : ℕ=>(1/2 : ℝ)^(j+1)) atTop (𝓝 0)
  simpa only [zero_mul,pow_succ] using h

/-- Quantification of Borel fields into the actual narrow topology:
no measurable structure on couplings stronger than its Borel sets. -/
abbrev NarrowAllowedLaw {S : Type*} [MeasurableSpace S] [TopologicalSpace S] [OpensMeasurableSpace S]
    (F : Set (ProbabilityMeasure S)) := F

noncomputable instance {S : Type*} [MeasurableSpace S] [TopologicalSpace S] [OpensMeasurableSpace S]
    (F : Set (ProbabilityMeasure S)) : MeasurableSpace (NarrowAllowedLaw F) :=
  borel (NarrowAllowedLaw F)
instance {S : Type*} [MeasurableSpace S] [TopologicalSpace S] [OpensMeasurableSpace S]
    (F : Set (ProbabilityMeasure S)) : BorelSpace (NarrowAllowedLaw F) :=
  ⟨rfl⟩

theorem probability_measureReal_iUnion_tendsto {S : Type*} [MeasurableSpace S]
    (p : ProbabilityMeasure S) (K : ℕ→Set S) (hk : Monotone K) :
    Tendsto (fun n=>(p : Measure S).real (K n)) atTop (𝓝 ((p : Measure S).real (⋃ n,K n))) := by
  exact (ENNReal.continuousAt_toReal (measure_ne_top (p : Measure S) _)).tendsto.comp
    (tendsto_measure_iUnion_atTop (μ:=(p : Measure S)) hk)

theorem coherent_schedules_fixed_narrow_body {X S I : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S] [Countable I]
    (F : Set (ProbabilityMeasure S)) (hFc : IsCompact F) (hFn : F.Nonempty)
    (E : Setoid X) (hE : MeasurableSet {p : X×X | E p.1 p.2})
    (P : I→Set (X×S)) (_hP : ∀ i,MeasurableSet (P i))
    (_hPI : ∀ i x y,E x y→{s | (x,s)∈P i}={s | (y,s)∈P i})
    (K : I→ℕ→X→Compacts S)
    (hK : ∀ i n,@Measurable X (Compacts S) _ (borel _) (K i n))
    (hMon : ∀ i x,Monotone fun n=>(K i n x : Set S))
    (hUnion : ∀ i x,{s | (x,s)∈P i}=⋃ n,(K i n x : Set S))
    (a : I→X→ℝ) (ha : ∀ i,Measurable (a i))
    (_ha01 : ∀ i x,a i x∈Icc 0 1) (_haI : ∀ i x y,E x y→a i x=a i y) :
    (∃ f : X→NarrowAllowedLaw F,Measurable f ∧ (∀ x y,E x y→f x=f y) ∧
      ∀ i x,a i x≤((f x).val : Measure S).real {s | (x,s)∈P i}) ↔
    (∃ n : I→ℕ→X→ℕ, (∀ i j,Measurable (n i j)) ∧
      ∀ (x : X) (k : ℕ) (u : Fin k→(I×ℕ)×X),
        (∀ l,E x (u l).2)→ ∃ p : NarrowAllowedLaw F,∀ l,
          a (u l).1.1 (u l).2-dyadicScheduleError (u l).1.2 ≤
            (p.val : Measure S).real ↑(K (u l).1.1 (n (u l).1.1 (u l).1.2 (u l).2) (u l).2)) := by
  let _ : MeasurableSpace (Compacts S) := borel _
  let _ : BorelSpace (Compacts S) := ⟨rfl⟩
  let _ : MetricSpace (NarrowAllowedLaw F) := TopologicalSpace.metrizableSpaceMetric _
  let _ : CompactSpace (NarrowAllowedLaw F) := isCompact_iff_compactSpace.mp hFc
  let _ : Nonempty (NarrowAllowedLaw F) := hFn.to_subtype
  let s (p : NarrowAllowedLaw F×Compacts S) := (p.1.val : Measure S).real ↑p.2
  have hS : UpperSemicontinuous s :=
    joint_narrow_compact_mass_usc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  constructor
  · rintro ⟨f,mf,hf,hu⟩
    have hExists (i : I) (j : ℕ) (x : X) :
        ∃ n,a i x-dyadicScheduleError j≤((f x).val : Measure S).real ↑(K i n x) := by
      have H := probability_measureReal_iUnion_tendsto (f x).val (fun n=>(K i n x : Set S)) (hMon i x)
      rw [←hUnion i x] at H
      have hh : a i x-dyadicScheduleError j<((f x).val : Measure S).real {s | (x,s)∈P i} :=
        (sub_lt_self _ (dyadicScheduleError_pos j)).trans_le (hu i x)
      obtain ⟨n,hn⟩ := (H.eventually_const_lt hh).exists
      exact ⟨n,hn.le⟩
    let n (i : I) (j : ℕ) (x : X) := Nat.find (hExists i j x)
    have hn (i : I) (j : ℕ) : Measurable (n i j) := by
      apply measurable_find
      intro k
      exact measurableSet_le ((ha i).sub measurable_const) (hS.measurable.comp (mf.prodMk (hK i k)))
    refine ⟨n,hn,fun x k u he=>⟨f x,fun l=>?_⟩⟩
    rw [hf x (u l).2 (he l)]
    exact Nat.find_spec (hExists (u l).1.1 (u l).1.2 (u l).2)
  · rintro ⟨n,hn,hFinite⟩
    let v (i : I×ℕ) (x : X) := K i.1 (n i.1 i.2 x) x
    have hv (i : I×ℕ) : Measurable (v i) := by
      let g (x : X) : ℕ×X := (n i.1 i.2 x,x)
      have hg : Measurable g := (hn i.1 i.2).prodMk measurable_id
      have hG : Measurable (fun p : ℕ×X=>K i.1 p.1 p.2) :=
        measurable_from_prod_countable_right fun k=>hK i.1 k
      exact hG.comp hg
    obtain ⟨f,mf,hf,hQuota⟩ := invariant_choice_of_finite_score_panels E hE s hS v hv
      (fun i x=>a i.1 x-dyadicScheduleError i.2) (fun i=>(ha i.1).sub measurable_const)
      (fun x k u e=>hFinite x k u e)
    refine ⟨f,mf,hf,fun i x=>?_⟩
    have hlim : Tendsto (fun j=>a i x-dyadicScheduleError j) atTop (𝓝 (a i x)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub dyadicScheduleError_tendsto
    refine le_of_tendsto' hlim fun j=> (hQuota (i,j) x).trans ?_
    exact measureReal_mono ((hUnion i x).symm ▸ subset_iUnion (fun r=>(K i r x : Set S)) (n i j x))

/-- The displayed countable form of Theorem 10.4.1, with exactly the
two prescribed marginals and the original compact-narrow allowed body.
Taking the event index to be Unit gives the single-event statement. -/
theorem printed_coherent_schedules_10_4_1 {X Z Y I : Type*}
    [TopologicalSpace X] [PolishSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [MetrizableSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace Y] [MetrizableSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Countable I]
    (μ : ProbabilityMeasure Z) (ν : ProbabilityMeasure Y)
    (F : Set (ProbabilityMeasure (Z×Y))) (hFc : IsCompact F) (hFn : F.Nonempty)
    (_hMarginals : ∀ p∈F,p.map Prod.fst=μ ∧ p.map Prod.snd=ν)
    (E : Setoid X) (hE : MeasurableSet {p : X×X | E p.1 p.2})
    (P : I→Set (X×(Z×Y))) (hP : ∀ i,MeasurableSet (P i))
    (hPI : ∀ i x y,E x y→{s | (x,s)∈P i}={s | (y,s)∈P i})
    (K : I→ℕ→X→Compacts (Z×Y))
    (hK : ∀ i n,@Measurable X (Compacts (Z×Y)) _ (borel _) (K i n))
    (hMon : ∀ i x,Monotone fun n=>(K i n x : Set (Z×Y)))
    (hUnion : ∀ i x,{s | (x,s)∈P i}=⋃ n,(K i n x : Set (Z×Y)))
    (a : I→X→ℝ) (ha : ∀ i,Measurable (a i))
    (ha01 : ∀ i x,a i x∈Icc 0 1) (haI : ∀ i x y,E x y→a i x=a i y) :
    (∃ f : X→NarrowAllowedLaw F,Measurable f ∧ (∀ x y,E x y→f x=f y) ∧
      ∀ i x,a i x≤((f x).val : Measure (Z×Y)).real {s | (x,s)∈P i}) ↔
    (∃ n : I→ℕ→X→ℕ, (∀ i j,Measurable (n i j)) ∧
      ∀ (x : X) (k : ℕ) (u : Fin k→(I×ℕ)×X),
        (∀ l,E x (u l).2)→ ∃ p : NarrowAllowedLaw F,∀ l,
          a (u l).1.1 (u l).2-dyadicScheduleError (u l).1.2 ≤
            (p.val : Measure (Z×Y)).real ↑(K (u l).1.1 (n (u l).1.1 (u l).1.2 (u l).2) (u l).2)) := by
  let _ : MetricSpace (Z×Y) := TopologicalSpace.metrizableSpaceMetric _
  exact coherent_schedules_fixed_narrow_body F hFc hFn E hE P hP hPI K hK hMon hUnion a ha ha01 haI

/-- Single-event wording of the same numbered result, with no unused
event coordinate in its actual list of schedules. -/
theorem printed_single_event_coherent_schedule_10_4_1 {X Z Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [MetrizableSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace Y] [MetrizableSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure Z) (ν : ProbabilityMeasure Y)
    (F : Set (ProbabilityMeasure (Z×Y))) (hFc : IsCompact F) (hFn : F.Nonempty)
    (hMarginals : ∀ p∈F,p.map Prod.fst=μ ∧ p.map Prod.snd=ν)
    (E : Setoid X) (hE : MeasurableSet {p : X×X | E p.1 p.2})
    (P : Set (X×(Z×Y))) (hP : MeasurableSet P)
    (hPI : ∀ x y,E x y→{s | (x,s)∈P}={s | (y,s)∈P})
    (K : ℕ→X→Compacts (Z×Y))
    (hK : ∀ n,@Measurable X (Compacts (Z×Y)) _ (borel _) (K n))
    (hMon : ∀ x,Monotone fun n=>(K n x : Set (Z×Y)))
    (hUnion : ∀ x,{s | (x,s)∈P}=⋃ n,(K n x : Set (Z×Y)))
    (a : X→ℝ) (ha : Measurable a)
    (ha01 : ∀ x,a x∈Icc 0 1) (haI : ∀ x y,E x y→a x=a y) :
    (∃ f : X→NarrowAllowedLaw F,Measurable f ∧ (∀ x y,E x y→f x=f y) ∧
      ∀ x,a x≤((f x).val : Measure (Z×Y)).real {s | (x,s)∈P}) ↔
    (∃ n : ℕ→X→ℕ, (∀ j,Measurable (n j)) ∧
      ∀ (x : X) (k : ℕ) (u : Fin k→ℕ×X),
        (∀ l,E x (u l).2)→ ∃ p : NarrowAllowedLaw F,∀ l,
          a (u l).2-dyadicScheduleError (u l).1 ≤
            (p.val : Measure (Z×Y)).real ↑(K (n (u l).1 (u l).2) (u l).2)) := by
  have e := printed_coherent_schedules_10_4_1 (I:=Unit) μ ν F hFc hFn hMarginals E hE
    (fun _=>P) (fun _=>hP) (fun _=>hPI) (fun _=>K) (fun _=>hK) (fun _=>hMon)
    (fun _=>hUnion) (fun _=>a) (fun _=>ha) (fun _=>ha01) (fun _=>haI)
  constructor
  · rintro ⟨f,hf,hI,h⟩
    obtain ⟨n,hn,H⟩ := e.mp ⟨f,hf,hI,fun _=>h⟩
    exact ⟨n (),hn (),fun x k u hu=>H x k (fun l=>(((),(u l).1),(u l).2)) hu⟩
  · rintro ⟨n,hn,H⟩
    obtain ⟨f,hf,hI,h⟩ := e.mpr ⟨fun _=>n,fun _=>hn,fun x k u hu=>
      H x k (fun l=>((u l).1.2,(u l).2)) hu⟩
    exact ⟨f,hf,hI,h ()⟩

end InvariantsUniversality.InvariantChoice.CoherentSchedules
end
#print axioms InvariantsUniversality.InvariantChoice.CoherentSchedules.coherent_schedules_fixed_narrow_body
#print axioms InvariantsUniversality.InvariantChoice.CoherentSchedules.printed_coherent_schedules_10_4_1
#print axioms InvariantsUniversality.InvariantChoice.CoherentSchedules.printed_single_event_coherent_schedule_10_4_1

end
