module
public import PrintedOneFairCoinExact
import all PrintedOneFairCoinExact
public section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section FairCoinNestedValueIdentity
universe u ub uy
variable {S : Type u} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} {p : S→B} {μ : Measure B}
variable {Ω : Type u} [MeasurableSpace Ω]
variable [∀ i,IsFiniteMeasure (P i)] [Nonempty Y]
open InvariantsAndUniversality.StatisticalExperiments
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

def fairCoinComparisonValues (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)]
    (strict : Bool) (mark : Option (Ω→B)) (T : Y→Measure Ω) [∀ i,IsFiniteMeasure (T i)] : Set ℝ :=
  {a | ∃ A,FairCoinComparison hp P strict mark T A ∧ a=⨆ i,overlapDistance (T i) (A (P i))}

noncomputable def fairCoinEncoderGap (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)]
    (strict : Bool) (mark : Option (Ω→B)) (T : Y→Measure Ω) [∀ i,IsFiniteMeasure (T i)] : ℝ :=
  sInf (fairCoinComparisonValues hp P strict mark T)

theorem fairCoinEncoderGap_cut (hp : Measurable p) (strict : Bool) (mark : Option (Ω→B))
    (T : Y→Measure Ω) (hT : ∀ i,IsProbabilityMeasure (T i))
    (hN : letI (i : Y) := hT i; (fairCoinComparisonValues hp P strict mark T).Nonempty)
    (a : ℝ) :
    letI (i : Y) := hT i
    (∀ A,FairCoinComparison hp P strict mark T A → a≤⨆ i,overlapDistance (T i) (A (P i))) ↔
      a≤fairCoinEncoderGap hp P strict mark T := by
  letI (i : Y) := hT i
  have hL : BddBelow (fairCoinComparisonValues hp P strict mark T) := by
    refine ⟨0,?_⟩
    rintro _ ⟨A,hA,rfl⟩
    let j : Y := Classical.choice ‹Nonempty Y›
    exact (overlapDistance_nonneg _ _).trans (le_ciSup (fair_outcome_errors_bdd T hT A) j)
  constructor
  · intro h
    apply le_csInf hN
    rintro _ ⟨A,hA,rfl⟩
    exact h A hA
  · intro h A hA
    exact h.trans (csInf_le hL ⟨A,hA,rfl⟩)

theorem fairCoinEncoderGap_unit (hp : Measurable p) (strict : Bool) (mark : Option (Ω→B))
    (T : Y→Measure Ω) (hT : ∀ i,IsProbabilityMeasure (T i))
    (hN : letI (i : Y) := hT i; (fairCoinComparisonValues hp P strict mark T).Nonempty) :
    letI (i : Y) := hT i
    fairCoinEncoderGap hp P strict mark T ∈ Icc (0:ℝ) 1 := by
  letI (i : Y) := hT i
  have h₀ := (fairCoinEncoderGap_cut hp strict mark T hT hN 0).mp (fun A _=>by
    let j : Y := Classical.choice ‹Nonempty Y›
    exact (overlapDistance_nonneg _ _).trans (le_ciSup (fair_outcome_errors_bdd T hT A) j))
  have hL : BddBelow (fairCoinComparisonValues hp P strict mark T) := ⟨0,by
    rintro _ ⟨A,_,rfl⟩
    let j : Y := Classical.choice ‹Nonempty Y›
    exact (overlapDistance_nonneg _ _).trans (le_ciSup (fair_outcome_errors_bdd T hT A) j)⟩
  obtain ⟨b,A,hA,rfl⟩ := hN
  have hu : (⨆ i : Y,overlapDistance (T i) (A (P i)))≤1 := by
    apply ciSup_le
    intro i
    exact (overlapDistance_le_mass (T i) (A (P i))).trans_eq (by rw [measure_univ,ENNReal.toReal_one])
  exact ⟨h₀,(csInf_le hL ⟨A,hA,rfl⟩).trans hu⟩

def fairCoinNestedValues (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)] (μ : Measure B)
    (R : ℕ→Set B) (strict : Bool) (ε : ℝ) : Set ℝ :=
  {a | ∃ (Ω : Type u) (m : MeasurableSpace Ω),
    letI := m
    ∃ (mark : Option (Ω→B)) (T : Y→Measure Ω) (hT : ∀ i,IsProbabilityMeasure (T i)),
      letI (i : Y) := hT i
      FairCoinAdmissible (P:=P) (p:=p) (μ:=μ) mark T R ε ∧
      a=fairCoinEncoderGap hp P strict mark T}

/-- The lower-bound cut used in the formal modulus equals the literal
supremum of the same-encoder infima of worst-state TV errors. -/
theorem fairCoinSquareModulus_eq_nested (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hR : Antitone R)
    (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (strict : Bool) {ε : ℝ} (hε : 0≤ε) :
    fairCoinSquareModulus hp P μ R strict ε=sSup (fairCoinNestedValues hp P μ R strict ε) := by
  have hNi {Ω' : Type u} [MeasurableSpace Ω'] (mark : Option (Ω'→B)) (T : Y→Measure Ω')
      (hT : ∀ i,IsProbabilityMeasure (T i))
      (hA : FairCoinAdmissible (P:=P) (p:=p) (μ:=μ) mark T R ε) :
      letI (i : Y) := hT i
      (fairCoinComparisonValues hp P strict mark T).Nonempty := by
    letI (i : Y) := hT i
    obtain ⟨A,hA',_⟩ := fairCoinActualCompetitor_upper hp hP hFull hR hLevel z hT strict mark ε hA
    exact ⟨_,A,hA',rfl⟩
  have hNested_unit (a : ℝ) (ha : a∈fairCoinNestedValues hp P μ R strict ε) : a∈Icc (0:ℝ) 1 := by
    obtain ⟨Ω',m,mark,T,hT,hA,rfl⟩ := ha
    letI := m
    letI (i : Y) := hT i
    exact fairCoinEncoderGap_unit hp strict mark T hT (hNi mark T hT hA)
  have hb : BddAbove (fairCoinNestedValues hp P μ R strict ε) := ⟨1,fun a ha=>(hNested_unit a ha).2⟩
  have hn : (fairCoinNestedValues hp P μ R strict ε).Nonempty := by
    letI (i : Y) : IsProbabilityMeasure (P i) := ⟨fairSlice_mass hp hP i⟩
    refine ⟨_,S,inferInstance,some p,P,fun i=>inferInstance,?_,rfl⟩
    unfold FairCoinAdmissible
    refine ⟨fun i=>inferInstance,fun _ _=>rfl,fun _ _=>?_,hp,hP,?_⟩
    · simpa only [sub_self] using hε
    · intro _ _ _ _ _ he
      exact he
  unfold fairCoinSquareModulus
  refine le_antisymm (csSup_le ⟨0,mem_insert _ _⟩ (fun a ha=>?_)) (csSup_le hn (fun a ha=>?_))
  · rcases Set.mem_insert_iff.mp ha with rfl|ha
    · obtain ⟨b,hh⟩ := hn
      exact (hNested_unit _ hh).1.trans (le_csSup hb hh)
    · obtain ⟨_,_,Ω',m,mark,T,hT,hA,hCut⟩ := ha
      letI := m
      letI (i : Y) := hT i
      have h' := (fairCoinEncoderGap_cut hp strict mark T hT (hNi mark T hT hA) a).mp hCut
      exact h'.trans (le_csSup hb ⟨Ω',m,mark,T,hT,hA,rfl⟩)
  · have hUnit := hNested_unit a ha
    obtain ⟨Ω',m,mark,T,hT,hA,rfl⟩ := ha
    letI := m
    letI (i : Y) := hT i
    refine le_csSup (fairCoinScore_bdd hp P μ R strict ε)
      (mem_insert_of_mem _ ⟨hUnit.1,hUnit.2,Ω',m,mark,T,hT,hA,?_⟩)
    exact (fairCoinEncoderGap_cut hp strict mark T hT (hNi mark T hT hA) _).mpr le_rfl

#print axioms fairCoinSquareModulus_eq_nested
end FairCoinNestedValueIdentity


section FairCoinAmbientBandScope
universe us ux uy
variable {S : Type us} {X : Type ux} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} {μ : Measure X} {P : Y→Measure S}

/-- The manuscript permits a larger ambient order-closed band H. When its
full μ-slice is P, its usual band decomposition implies exactly the
generated completeness hypothesis; the part of H invisible to μ is not
added to the decoder's source band. -/
theorem fairGeneratedComplete_of_ambientBand
    (H : Measure S→Prop) (hRows : ∀ i,H (P i))
    (hBand : ∀ (u : Measure S) [IsFiniteMeasure u],
      ∃ v w : Measure S,u=v+w ∧ H v ∧ ∀ r,H r→w⟂ₘr)
    (hSlice : ∀ (v : Measure S) [IsFiniteMeasure v],H v→v.map p=μ→∃ i,P i=v) :
    GeneratedCompleteLiftFamily P p μ := by
  intro u hfin hu hm
  obtain ⟨v,w,he,hv,hw⟩ := hBand u
  have hwL : w≤u := (Measure.le_add_left le_rfl).trans_eq he.symm
  have hMut : w⟂ₘw := (hu.mono hwL).singular_of_each (fun i=>(hw (P i) (hRows i)).symm)
  have hZ : w=0 := (inf_idem w).symm.trans (Measure.mutuallySingular_iff_disjoint.mp hMut).eq_bot
  have hvu : v=u := by simpa only [hZ,add_zero] using he.symm
  let : IsFiniteMeasure v := hvu.symm ▸ hfin
  obtain ⟨i,hi⟩ := hSlice v hv (hvu.symm ▸ hm)
  exact ⟨i,hi.trans hvu⟩


theorem fairGeneratedComplete_of_orderClosedIdeal [Nonempty Y]
    (H : Measure S→Prop) (hRows : ∀ i,H (P i))
    (hSolid : ∀ {u v : Measure S},u≤v → H v → H u)
    (hAdd : ∀ {u v : Measure S},H u → H v → H (u+v))
    (hClosed : ∀ (u : Measure S) [IsFiniteMeasure u] (K : Set (Measure S)), K.Nonempty →
      (∀ v∈K,v≤u ∧ H v) → H (sSup K))
    (hSlice : ∀ (v : Measure S) [IsFiniteMeasure v],H v→v.map p=μ→∃ i,P i=v) :
    GeneratedCompleteLiftFamily P p μ := by
  refine fairGeneratedComplete_of_ambientBand H hRows ?_ hSlice
  intro u _
  let K := {v : Measure S | v≤u ∧ H v}
  let v := sSup K
  let w := u-v
  have hv : v≤u := sSup_le (fun _ hv=>hv.1)
  let : IsFiniteMeasure v := isFiniteMeasure_of_le u hv
  have hK : K.Nonempty := ⟨0,bot_le,hSolid bot_le (hRows (Classical.choice ‹Nonempty Y›))⟩
  have hV : H v := hClosed u K hK (fun _ h=>h)
  have hw : w+v=u := Measure.sub_add_cancel_of_le hv
  refine ⟨v,w,((add_comm _ _).trans hw).symm,hV,?_⟩
  intro r hr
  apply Measure.mutuallySingular_iff_disjoint.mpr
  apply disjoint_iff.mpr
  let c := w⊓r
  have hc : c≤w := inf_le_left
  have hC : H c := hSolid inf_le_right hr
  have hcv : c+v≤v := le_sSup (show c+v∈K from
    ⟨(add_le_add hc le_rfl).trans_eq hw,hAdd hC hV⟩)
  change c=0
  apply le_antisymm _ bot_le
  exact finite_measure_add_le_cancel_right (hcv.trans_eq (zero_add v).symm)

#print axioms fairGeneratedComplete_of_orderClosedIdeal

#print axioms fairGeneratedComplete_of_ambientBand
end FairCoinAmbientBandScope

end
end InvariantsAndUniversality.MeasureGeometry
