module
public import SKRNeighbors

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 200000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

theorem completion_cont : Continuous blockCompletion := continuous_id.prodMk continuous_const

theorem radius_measurable (hb : 0 < β) (j : ℕ) :
    Measurable (fun A => cloneActualDualRadius hb (blockCompletion A) j) := by
  let U := ⋃ n : ℕ, radiusCut hb j n
  have m : MeasurableSet U := MeasurableSet.iUnion fun _ => (cut_closed ..).measurableSet
  have e (A : FullBlocks) : A ∈ U ↔ BddAbove (cloneDualRadiusCandidates hb (blockCompletion A) j) := by
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n,w⟩
      exact ⟨n,w⟩
    · rintro ⟨b,h⟩
      obtain ⟨n,v⟩ := exists_nat_gt b
      exact ⟨n,fun _ a => (h a).trans v.le⟩
  apply measurable_of_Iic
  intro t
  have a : (fun A => cloneActualDualRadius hb (blockCompletion A) j) ⁻¹' Set.Iic t =
      radiusCut hb j t ∪ (Uᶜ ∩ {A | (0:ℝ) ≤ t}) := by
    ext A
    change sSup (cloneDualRadiusCandidates hb (blockCompletion A) j) ≤ t ↔
      A ∈ radiusCut hb j t ∨ A ∉ U ∧ 0 ≤ t
    rw [e]
    by_cases v : BddAbove (cloneDualRadiusCandidates hb (blockCompletion A) j)
    · simp only [v,not_true,false_and,or_false]
      exact ⟨fun l _ w => (le_csSup v w).trans l,
        csSup_le ⟨0,clone_dual_radius_zero_mem hb _ j⟩⟩
    · have z : A ∉ radiusCut hb j t := fun k => v ⟨t,k⟩
      simp [z,v]
  rw [a]
  exact (cut_closed ..).measurableSet.union (m.compl.inter (MeasurableSet.const _))

theorem near_tuple_measurable (hb : 0 < β) (j : ℕ) (ε : ℝ) (r : Fin d ↪ ℕ) :
    MeasurableSet {A | nearTuple hb (blockCompletion A) j ε r} := by
  have q (a b : ℕ) : Measurable (fun A => cloneRetainedScalar hb (blockCompletion A) a b) :=
    ((clone_retained_scalar_cont hb a b).comp completion_cont).measurable
  have g (a : ℕ) : Measurable (fun A : FullBlocks => A (a,a)) := measurable_pi_apply _
  have z : Measurable (fun _ : FullBlocks => ε) := measurable_const
  have v (a b : ℕ) := measurableSet_lt ((q a b).dist (radius_measurable hb j)) z
  have e (a : ℕ) : MeasurableSet {A | nearPin hb (blockCompletion A) j ε a} := by
    have f := measurableSet_lt ((g a).dist (g j)) z
    have u := measurableSet_lt ((radius_measurable hb a).dist (radius_measurable hb j)) z
    exact (MeasurableSet.const (j ≠ a)).inter (f.inter (u.inter (v j a)))
  simp only [nearTuple,Set.ofPred_and,Set.ofPred_forall]
  refine (MeasurableSet.iInter fun a => e (r a)).inter ?_
  apply MeasurableSet.iInter
  intro b
  apply MeasurableSet.iInter
  intro c
  exact MeasurableSet.iInter fun _ : b ≠ c => v (r b) (r c)

theorem tuple_scan (hb : 0 < β) (j d : ℕ) (ε : ℝ) :
    ∃ r : FullBlocks → (Fin d ↪ ℕ), (∀ i, MeasurableSet {A | r A = i}) ∧
    ∀ x : CloneRetained, (∃ i : Fin d ↪ ℕ, nearTuple hb x j ε i) → nearTuple hb x j ε (r x.1) := by
  have : Nonempty (Fin d ↪ ℕ) := ⟨initialPins d⟩
  have : Countable (Fin d ↪ ℕ) := Function.Injective.countable
    (f:=fun r : Fin d ↪ ℕ => (r : Fin d → ℕ)) (fun _ _ h => Function.Embedding.ext (congrFun h))
  obtain ⟨l,w⟩ := exists_surjective_nat (Fin d ↪ ℕ)
  let H := fun A k => nearTuple hb (blockCompletion A) j ε (l k)
  let p := fun A k => H A k ∨ ¬ ∃ i, H A i
  have a (A) : ∃ k, p A k := by
    by_cases e : ∃ i, H A i
    · exact ⟨_,Or.inl e.choose_spec⟩
    exact ⟨0,Or.inr e⟩
  have m : Measurable (fun A => Nat.find (a A)) := by
    apply measurable_find a
    intro k
    have v : MeasurableSet {A | ∃ i, H A i} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun b => near_tuple_measurable hb j ε (l b)
    exact (near_tuple_measurable hb j ε (l k)).union v.compl
  refine ⟨fun A => l (Nat.find (a A)),fun i =>
    m (show MeasurableSet {k | l k = i} from Set.to_countable _ |>.measurableSet),?_⟩
  rintro x ⟨i,h⟩
  obtain ⟨k,rfl⟩ := w i
  exact (Nat.find_spec (a x.1)).resolve_right (not_not.mpr ⟨k,h⟩)

-- REPORTS
end SK
end
end
#check SK.completion_cont
#print axioms SK.completion_cont
#check SK.radius_measurable
#print axioms SK.radius_measurable
#check SK.near_tuple_measurable
#print axioms SK.near_tuple_measurable
#check SK.tuple_scan
#print axioms SK.tuple_scan
