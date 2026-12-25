import IU1861MixedIndices
import IUEndExactPrintedFourProblems

/-! return.tex 840–849. Preserve the smooth tuple on the actual
continuous column map, including every law trace. -/

open Set Function Filter MeasureTheory MeasurableSpace ProbabilityTheory
open InvariantsUniversality.Chapter18
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical Topology ENNReal

namespace InvariantsUniversality.PrimeExtension
noncomputable section

variable {s : PrimeStageData}

def ColumnCube.toRelCopy (r : ColumnCube s) : BorelRelCopy s.control s.control :=
  ⟨r.run,r.cont.measurable,r.rel⟩

/-- Keep the correct score and feasibility on the same further column
map that fixes the supplied native smooth coordinates, using the
finite trace of each physical law. -/
theorem joint_tuple_column_copy (r : ColumnCube s)
    {I : Type*} [Countable I] (g : I → Cantor → Cantor)
    (mg : ∀ i, Measurable (g i)) (ig : ∀ i x y, s.ideal.Rel x y → g i x = g i y)
    {P : Type*} [Countable P] (tasks : P → LocalExperiment Cantor s.control)
    (control : ∀ j, ∃ μ : Measure (tasks j).Space, IsFiniteMeasure μ ∧
      ∀ z,
        let R := JointSection (tasks j).S (r.run z)
        let C := {q : (tasks j).Q // q.val.restrict R ≪ μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q, q.val R) = (⨆ q : C, q.val.val R)) :
    ∃ (e : ColumnCube s) (p : ∀ j, Measure (tasks j).Space),
      (∀ i z w, g i (e.run z) = g i (e.run w)) ∧ (∀ j, p j ∈ (tasks j).Q) ∧
      ∀ j z, p j (JointSection (tasks j).S (r.run (e.run z))) =
        ⨆ q : (tasks j).Q, q.val (JointSection (tasks j).S (r.run (e.run z))) := by
  have localLaws (j : P) : ∃ k : Kernel Cantor (tasks j).Space, (∀ z, k z ∈ (tasks j).Q) ∧
      (∀ x y, s.ideal.Rel x y → k x = k y) ∧
      ∀ z, k z (JointSection (tasks j).S (r.run z)) =
        ⨆ q : (tasks j).Q, q.val (JointSection (tasks j).S (r.run z)) := by
    obtain ⟨μ,hμ,c⟩ := control j
    let _ := hμ
    obtain ⟨k,q,inv,opt⟩ := (tasks j).localSolve Cantor s.control r.toRelCopy μ
    refine ⟨k,q,inv,?_⟩
    intro z
    let R := JointSection (tasks j).S (r.run z)
    refine le_antisymm (le_iSup (fun p : (tasks j).Q => p.val R) ⟨k z,q z⟩) ?_
    rw [(c z).2]
    exact iSup_le fun p => opt z p.val.val p.val.property p.property
  choose k q inv opt using localLaws
  let T := Finset ℕ → ℝ≥0∞
  let traces (j : P) (z : Cantor) : T := fun n => k j z (finiteTrace n)
  obtain ⟨c,mc,ic⟩ := measurable_injection_nat_bool_of_countablySeparated T
  let obs : I ⊕ P → Cantor → Cantor := Sum.elim g (fun j z => c (traces j z))
  have mo (i : I ⊕ P) : Measurable (obs i) := by
    cases i with
    | inl i => exact mg i
    | inr j => exact mc.comp (measurable_pi_iff.mpr fun n =>
        (k j).measurable_coe (finiteTrace_measurable n))
  have io (i : I ⊕ P) (x y : Cantor) (h : s.ideal.Rel x y) : obs i x = obs i y := by
    cases i with
    | inl i => exact ig i x y h
    | inr j =>
      apply congrArg c
      exact funext fun n => congrArg (fun p : Measure (tasks j).Space => p (finiteTrace n))
        (inv j x y h)
  obtain ⟨e,he⟩ := smooth_tuple_cube s obs mo io
  let z₀ : Cantor := fun _ => false
  let p (j : P) := k j (e.run z₀)
  refine ⟨e,p,fun i => he (.inl i),fun j => q j _,?_⟩
  intro j z
  have eq : traces j (e.run z₀) = traces j (e.run z) := ic (he (.inr j) z₀ z)
  have : IsFiniteMeasure (p j) := ⟨((tasks j).prob (p j) (q j _)).trans_lt ENNReal.one_lt_top⟩
  have h : p j = k j (e.run z) := finiteTrace_determines _ _ (fun n => congrFun eq n)
  rw [h]
  exact opt j (e.run z)

end

#print axioms joint_tuple_column_copy
end InvariantsUniversality.PrimeExtension
