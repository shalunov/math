import IUPrintedTraceTagCodeStock

namespace InvariantsUniversality.Chapter4.Interval
open Set Function MeasureTheory
open scoped Classical
noncomputable section

def PrintedTraceRowMatch (F G : ℕ→TraceTape) : Prop :=
  (∀ i,∃ j,range (F i)=range (G j)) ∧ (∀ j,∃ i,range (F i)=range (G j))

private theorem printedTraceRange_equal_countable {X : Type*} [MeasurableSpace X]
    (g : X→TraceTape) (mg : Measurable g) (Q : Set TraceReal) (cQ : Q.Countable) :
    MeasurableSet {x | range (g x)=Q} := by
  let _ : Countable Q := cQ.to_subtype
  have e : {x | range (g x)=Q} =
      (⋂ i : ℕ,{x | g x i∈Q}) ∩ (⋂ z : Q,⋃ i : ℕ,{x | g x i=z.1}) := by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_iUnion]
    constructor
    · intro e
      exact ⟨fun i=>e ▸ mem_range_self i,fun z=>(show z.1∈range (g x) from e.symm ▸ z.2)⟩
    · rintro ⟨P,R⟩
      exact Subset.antisymm (by rintro _ ⟨i,rfl⟩; exact P i) (fun _ h=>R ⟨_,h⟩)
  rw [e]
  refine (MeasurableSet.iInter (fun i=>cQ.measurableSet.preimage ((measurable_pi_apply i).comp mg))).inter ?_
  exact MeasurableSet.iInter (fun z=>MeasurableSet.iUnion (fun i=>
    (measurableSet_singleton z.1).preimage ((measurable_pi_apply i).comp mg)))

/-- Once all actual rows are in one fixed countable bank, equality
of their roster is smooth by the literal bank membership bits. -/
theorem printedTrace_rows_countable_bank_smooth {X : Type*} [MeasurableSpace X]
    (G : X→ℕ→TraceTape) (mg : Measurable G)
    (Q : ℕ→Set TraceReal) (cQ : ∀ n,(Q n).Countable)
    (hC : ∀ x i,∃ j,range (G x i)=Q j) :
    ∃ v : X→TraceReal,Measurable v ∧ ∀ x y,PrintedTraceRowMatch (G x) (G y)↔v x=v y := by
  let test (x : X) (n : ℕ) := ∃ i,range (G x i)=Q n
  let v (x : X) (n : ℕ) : Bool := if test x n then true else false
  have ht (n : ℕ) : MeasurableSet {x | test x n} := by
    have H : {x | test x n}=⋃ i : ℕ,{x | range (G x i)=Q n} := by ext x; simp [test]
    rw [H]
    exact MeasurableSet.iUnion (fun i=>printedTraceRange_equal_countable
      (fun x=>G x i) ((measurable_pi_apply i).comp mg) (Q n) (cQ n))
  have nv (x : X) (n : ℕ) : v x n=true↔test x n := by
    by_cases h : test x n <;> simp [v,h]
  refine ⟨v,measurable_pi_iff.mpr (fun n=>measurable_const.ite (ht n) measurable_const),?_⟩
  intro x y
  constructor
  · rintro ⟨L,R⟩
    funext n
    have h : test x n↔test y n := by
      constructor
      · rintro ⟨i,hi⟩
        obtain ⟨j,hj⟩ := L i
        exact ⟨j,hj.symm.trans hi⟩
      · rintro ⟨j,hj⟩
        obtain ⟨i,hi⟩ := R j
        exact ⟨i,hi.trans hj⟩
    simp only [v,h]
  · intro e
    have t (n : ℕ) : test x n↔test y n := by rw [←nv x n,←nv y n,e]
    constructor
    · intro i
      obtain ⟨n,hn⟩ := hC x i
      obtain ⟨j,hj⟩ := (t n).mp ⟨i,hn⟩
      exact ⟨j,hn.trans hj.symm⟩
    · intro j
      obtain ⟨n,hn⟩ := hC y j
      obtain ⟨i,hi⟩ := (t n).mpr ⟨j,hn⟩
      exact ⟨i,hi.trans hn.symm⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedTrace_rows_countable_bank_smooth
