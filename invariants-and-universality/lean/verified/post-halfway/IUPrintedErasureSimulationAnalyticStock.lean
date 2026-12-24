import IUPrintedErasureSimulationStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureReflection
open Set Function MeasureTheory Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2700000

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : DiscreteMeasurableSpace (List ℕ) := ⟨fun _=>trivial⟩

theorem simPath_measurable (s : List ℕ) : Measurable (fun d : DigitCode=>simPath d s) := by
  induction s with
  | nil => exact measurable_const
  | cons i s ih =>
    exact (measurable_of_countable (fun p : ℕ×List ℕ=>p.1::p.2)).comp
      ((measurable_pi_apply (i::s)).prodMk ih)

theorem chain_measurable (s : List ℕ) : MeasurableSet {w : RelCode | List.IsChain (decode w) s} := by
  induction s with
  | nil => simp
  | cons i s ih =>
    cases s with
    | nil =>
      have h : {w : RelCode | List.IsChain (decode w) [i]}=univ := by ext w; simp
      rw [h]
      exact MeasurableSet.univ
    | cons j s =>
      have e : {w : RelCode | List.IsChain (decode w) (i::j::s)}=
          {w : RelCode | w i j=true} ∩ {w : RelCode | List.IsChain (decode w) (j::s)} := by
        ext w
        exact List.isChain_cons_cons
      rw [e]
      exact ((measurableSet_singleton true).preimage
        ((measurable_pi_apply j).comp (measurable_pi_apply i))).inter ih

theorem evalTrue_measurable {X : Type u} [MeasurableSpace X]
    {g : X→TreeCode} (hg : Measurable g) {j : X→List ℕ} (hj : Measurable j) :
    MeasurableSet {x | g x (j x)=true} := by
  have e : {x | g x (j x)=true} =
      ⋃ t : List ℕ,{x | g x t=true}∩{x | j x=t} := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h=>⟨j x,h,rfl⟩,by rintro ⟨t,h,rfl⟩; exact h⟩
  rw [e]
  exact MeasurableSet.iUnion fun t=> ((measurableSet_singleton true).preimage
    ((measurable_pi_apply t).comp hg)).inter ((measurableSet_singleton t).preimage hj)

theorem simulations_graph_measurable {X : Type u} [MeasurableSpace X]
    {T : X→TreeCode} (hT : Measurable T) :
    MeasurableSet {z : (RelCode×X)×DigitCode | ∀ s : List ℕ,
      List.IsChain (decode z.1.1) s→T z.1.2 (simPath z.2 s)=true} := by
  have e : {z : (RelCode×X)×DigitCode | ∀ s : List ℕ,
      List.IsChain (decode z.1.1) s→T z.1.2 (simPath z.2 s)=true} =
      ⋂ s : List ℕ,
        ({z : (RelCode×X)×DigitCode | List.IsChain (decode z.1.1) s})ᶜ ∪
        {z : (RelCode×X)×DigitCode | T z.1.2 (simPath z.2 s)=true} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff]
    exact forall_congr' fun s=>imp_iff_not_or
  rw [e]
  exact MeasurableSet.iInter fun s=>
    (((chain_measurable s).preimage (measurable_fst.comp measurable_fst)).compl).union
      (evalTrue_measurable (hT.comp (measurable_snd.comp measurable_fst))
        ((simPath_measurable s).comp measurable_snd))

/-- The comparison is jointly analytic in the source-order code and
an arbitrary Borel tree reading. No assertion of uniform Borelness in
the source-order code is made. -/
theorem simulations_analytic_family {X : Type u}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X→TreeCode} (hT : Measurable T) :
    AnalyticSet {z : RelCode×X | Simulates z.1 (T z.2)} := by
  have e : {z : RelCode×X | Simulates z.1 (T z.2)} =
      Prod.fst '' {z : (RelCode×X)×DigitCode | ∀ s : List ℕ,
        List.IsChain (decode z.1.1) s→T z.1.2 (simPath z.2 s)=true} := by
    ext p
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨(p,d),hd,rfl⟩
    · rintro ⟨⟨_,d⟩,hd,rfl⟩
      exact ⟨d,hd⟩
  rw [e]
  exact (simulations_graph_measurable hT).analyticSet_image measurable_fst

end
end InvariantsUniversality.Chapter4.Interval.ErasureReflection

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.simulations_analytic_family
