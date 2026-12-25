import IU211Mix

/-! Least-Supports.tex 19–32, 98–106. A Borel bank of candidates for all
labels attained on a positive set of fillers. The membership test can
discard non-atoms after enumeration. -/
open Set Filter MeasureTheory InvariantsUniversality.RowPermutation
open scoped ENNReal Topology
noncomputable section
namespace InvariantsUniversality.RowCore

def Atoms (L : Filter Ω) : Prop :=
  ∀ k : Ω × Ω → C, Measurable k → ∃ b : ℕ → Ω → C, (∀ n, Measurable (b n)) ∧
    ∀ x v, (∃ᶠ y in L, k (x,y) = v) → ∃ n, b n x = v

namespace Atomic

abbrev Word := Σ n : ℕ, Fin n → Bool

def cut (v : C) (n : ℕ) : Fin n → Bool := fun j => v j.val

lemma cut_meas {X : Type*} [MeasurableSpace X] {f : X → C} (m : Measurable f) (n : ℕ) :
    Measurable (fun x => cut (f x) n) := .of_eval fun _ => m.eval

/-- Inside some prefix of an atom, all other values together weigh less. -/
lemma isolate {f : Ω → C} (m : Measurable f) (v : C) (h : ∃ᶠ y in ae μ, f y = v) :
    ∃ n, μ {y | cut (f y) n = cut v n ∧ f y ≠ v} < μ {y | f y = v} := by
  let D (n : ℕ) := {y | cut (f y) n = cut v n ∧ f y ≠ v}
  have md (n) : MeasurableSet (D n) :=
    (measurableSet_eq_fun (cut_meas m n) measurable_const).inter
      (measurableSet_eq_fun m measurable_const).compl
  have anti : Antitone D := by
    intro i j hij y hy
    exact ⟨funext fun l => congrFun hy.1 (Fin.castLE hij l), hy.2⟩
  have empty : ⋂ n, D n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    have e := mem_iInter.mp hy
    exact (e 0).2 (funext fun j => congrFun (e (j+1)).1 ⟨j,Nat.lt_succ_self j⟩)
  have t := tendsto_measure_iInter_atTop (μ := μ) (fun i => (md i).nullMeasurableSet)
    anti ⟨0, measure_ne_top _ _⟩
  rw [empty,measure_empty] at t
  have pos : 0 < μ {y | f y = v} := by
    apply pos_iff_ne_zero.mpr
    exact fun e => h (ae_iff.mpr (by simpa only [not_not] using e))
  exact (t.eventually_lt_const pos).exists

def test (k : Ω × Ω → C) (w : Word) (j : ℕ) (b : Bool) :=
  {z | cut (k z) w.1 = w.2 ∧ k z j = b}

def read (k : Ω × Ω → C) (w : Word) (x : Ω) : C := fun j =>
  if μ (Prod.mk x ⁻¹' test k w j false) < μ (Prod.mk x ⁻¹' test k w j true) then true else false

lemma measurable_read {k : Ω × Ω → C} (m : Measurable k) (w : Word) :
    Measurable (read k w) := by
  refine .of_eval fun j => ?_
  have mt (b) : MeasurableSet (test k w j b) :=
    (measurableSet_eq_fun (cut_meas m w.1) measurable_const).inter
      (measurableSet_eq_fun m.eval measurable_const)
  exact Measurable.ite (measurableSet_lt (measurable_measure_prodMk_left (mt false))
    (measurable_measure_prodMk_left (mt true))) measurable_const measurable_const

lemma reads_atom {k : Ω × Ω → C} (m : Measurable k) (x : Ω) (v : C)
    (h : ∃ᶠ y in ae μ, k (x,y) = v) : ∃ w : Word, read k w x = v := by
  obtain ⟨n,hn⟩ := isolate (f := fun y => k (x,y)) (m.comp measurable_prodMk_left) v h
  let w : Word := ⟨n,cut v n⟩
  refine ⟨w,?_⟩
  funext j
  have bd : μ (Prod.mk x ⁻¹' test k w j (!v j)) < μ (Prod.mk x ⁻¹' test k w j (v j)) := by
    refine lt_of_le_of_lt (measure_mono ?_) (lt_of_lt_of_le hn (measure_mono ?_))
    · intro y hy
      refine ⟨hy.1,?_⟩
      intro e
      have bad := (congrFun e j).symm.trans hy.2
      cases e' : v j <;> simp [e'] at bad
    · intro y hy
      exact ⟨congrArg (fun a => cut a n) hy, congrFun hy j⟩
  cases e : v j
  · simp only [e,Bool.not_false] at bd
    exact ite_eq_right bd.not_gt
  · simp only [e,Bool.not_true] at bd
    exact ite_eq_left bd

end Atomic

lemma prob_atoms : Atoms (ae μ) := by
  intro k m
  obtain ⟨a,ha⟩ := exists_surjective_nat Atomic.Word
  refine ⟨fun i => Atomic.read k (a i),fun _ => Atomic.measurable_read m _,?_⟩
  intro x v h
  obtain ⟨w,hw⟩ := Atomic.reads_atom m x v h
  obtain ⟨i,rfl⟩ := ha w
  exact ⟨i,hw⟩

end InvariantsUniversality.RowCore
