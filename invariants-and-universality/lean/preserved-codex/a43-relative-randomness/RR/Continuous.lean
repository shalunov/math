import RR.Point
open MeasureTheory Filter Set
open RR.Transport RR.Enum RR.Slice
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical
namespace RR.Separation
noncomputable section

def total (E : Record) := ∃ y : Tape, Reduces (graph y) E ∧ Reduces E (graph y)

def readGraph (A : Record) : Tape := fun i => decide (Nat.pair i 1 ∈ A)
theorem readGraph_exact (y : Tape) : readGraph (graph y) = y := by
  funext i
  unfold readGraph
  rw [graph_pair]
  unfold tapeNat
  cases y i <;> simp

theorem readGraph_meas {F : Tape → Record} (m : Observable F) :
    Measurable (fun r => readGraph (F r)) := by
  apply Measurable.of_eval
  intro i
  apply measurable_to_countable'
  intro v
  change MeasurableSet {r | decide (Nat.pair i 1 ∈ F r) = v}
  cases v with
  | true => simpa using m (Nat.pair i 1)
  | false => simpa only [decide_eq_false_iff_not,Set.compl_ofPred] using (m (Nat.pair i 1)).compl

/-- Positive probability of totality suffices. No lift for the possible
witness y or prior fixed pair of forward and reverse programs is required. -/
theorem continuous_degree {E : Record}
    (p : 0 < fairHaar {r | total (columns E (graph r))}) :
    ∃ z : Cube.Point, Reduces E (Cube.cuts z) ∧ Reduces (Cube.cuts z) E := by
  let x (i : ℕ) (r : Tape) := readGraph (decode i (columns E (graph r)))
  let T (i : ℕ) := {r | Operator (decode i) ∧
    Reduces (graph (x i r)) (columns E (graph r)) ∧ Reduces E (graph (x i r))}
  have sub : {r | total (columns E (graph r))} ⊆ ⋃ i, T i := by
    rintro r ⟨y,⟨F,f,a⟩,b⟩
    obtain ⟨i,rfl⟩ := numbered f
    have t : x i r = y := by unfold x; rw [a,readGraph_exact]
    apply mem_iUnion.mpr
    refine ⟨i,f,?_⟩
    rw [t]
    exact ⟨⟨_,f,a⟩,(col_left _ _).trans b⟩
  have u : ∃ i, 0 < fairHaar (T i) := by
    by_contra! z
    exact p.ne' (measure_mono_null sub (measure_iUnion_null fun i => nonpos_iff_eq_zero.mp (z i)))
  obtain ⟨i,t⟩ := u
  have f : Operator (decode i) := (nonempty_of_measure_ne_zero t.ne').choose_spec.1
  have q : Measurable (x i) := readGraph_meas ((columns_obs E).run f)
  obtain ⟨Θ,Ψ,o,v,b⟩ := fixed_good (E:=E) q
    (t.trans_le (measure_mono (fun _ h => h.2)))
  exact point_of_good o v b
end
end RR.Separation

namespace RR.Slice
noncomputable section
theorem continuous_slice (a : Cube.Point) {f : Tape → Tape} (hf : Measurable f)
    (hi : Invariant f) (h : ∀ᵐ v ∂fairHaar, Strict (Cube.name a v) (f (Cube.name a v))) :
    ∃ z : Cube.Point, (Reduces (Cube.cuts a) (Cube.cuts z) ∧
      ¬Reduces (Cube.cuts z) (Cube.cuts a)) ∧ ∀ᵐ v ∂fairHaar,
      Reduces (graph (f (Cube.name a v))) (columns (Cube.cuts z) (graph v)) ∧
      Reduces (columns (Cube.cuts z) (graph v)) (graph (f (Cube.name a v))) := by
  obtain ⟨E,⟨p,n⟩,q,Θ,Ψ,t,s,u⟩ := fixed_parameter a hf hi h
  obtain ⟨z,l,r⟩ := Separation.point_of_good t s u
  refine ⟨z,⟨p.trans l,fun b => n (l.trans b)⟩,?_⟩
  filter_upwards [q] with v a
  exact ⟨a.1.trans (col_pair (l.trans (col_left _ _)) (col_right _ _)),
    (col_pair (r.trans (col_left _ _)) (col_right _ _)).trans a.2⟩

theorem name_above {a : Cube.Point} {b : Tape} (h : Reduces (graph b) (Cube.cuts a))
    (v : Tape) : ActualTuringLe b (Cube.name a v) :=
  (graph_iff _ _).mp (h.trans ((col_left _ _).trans (Cube.reverse _ _)))
end
end RR.Slice
