import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Constructions.SumProd

/-!
# Sequential clipping with strict finite evidence

The input to step n is either a witnessed proposal or a block. An empty
proposal is allowed, so finite rows can be padded forever. The history
must be defined through step n before that proposal can be accepted.
-/

noncomputable section
namespace FirstJump.Majorants.Trim
open Set Filter MeasureTheory Topology
open scoped Classical

variable {Y U D : Type} [MeasurableSpace U]
  (μ : Measure U) (c : ℝ) (cyl : D → Set U) (next : ℕ → Y → Option D)

def piece (n : ℕ) (y : Y) : Set U := {u | ∃ d, next n y = some d ∧ u ∈ cyl d}

def Ready (y : Y) (n : ℕ) := ∀ k < n, ∃ d, next k y = some d

def stage (y : Y) : ℕ → Set U
  | 0 => ∅
  | n+1 =>
    let S := stage y n
    let T := S ∪ piece cyl next n y
    if Ready next y (n+1) ∧ μ.real T ≤ c then T else S

def row (y : Y) := ⋃ n, stage μ c cyl next y n

def raw (y : Y) := ⋃ n, piece cyl next n y

theorem stage_mono (y : Y) : Monotone (stage μ c cyl next y) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [stage]
  split
  · exact subset_union_left
  · exact le_rfl

theorem stage_cap (hc : 0 ≤ c) (y : Y) (n : ℕ) :
    μ.real (stage μ c cyl next y n) ≤ c := by
  induction n with
  | zero => simpa [stage] using hc
  | succ n ih =>
    rw [stage]
    split
    · next h => exact h.2
    · exact ih

theorem stage_sub (y : Y) (n : ℕ) : stage μ c cyl next y n ⊆ raw cyl next y := by
  induction n with
  | zero => exact empty_subset _
  | succ n ih =>
    rw [stage]
    split
    · exact union_subset ih (subset_iUnion (fun k => piece cyl next k y) n)
    · exact ih

theorem blocked {y : Y} {m : ℕ} (h : next m y = none) (n : ℕ) (hm : m ≤ n) :
    stage μ c cyl next y (n+1) = stage μ c cyl next y n := by
  rw [stage]
  apply ite_eq_right
  rintro ⟨r,_⟩
  obtain ⟨d,hd⟩ := r m (Nat.lt_succ_of_le hm)
  simp [h] at hd

theorem row_cap [IsFiniteMeasure μ] (hc : 0 ≤ c) (y : Y) : μ.real (row μ c cyl next y) ≤ c := by
  have t := (ENNReal.tendsto_toReal (measure_ne_top μ (row μ c cyl next y))).comp
    (tendsto_measure_iUnion_atTop (μ := μ) (stage_mono μ c cyl next y))
  exact le_of_tendsto t (Eventually.of_forall (stage_cap μ c cyl next hc y))

/-- On a complete run within the exact budget, every proposed cylinder is kept. -/
theorem row_eq_raw [IsFiniteMeasure μ] {y : Y}
    (hr : ∀ k, ∃ d, next k y = some d) (hm : μ.real (raw cyl next y) ≤ c) :
    row μ c cyl next y = raw cyl next y := by
  apply Subset.antisymm (iUnion_subset (stage_sub μ c cyl next y))
  refine iUnion_subset fun n => Subset.trans ?_ (subset_iUnion _ (n+1))
  have ha : Ready next y (n+1) := fun k _ => hr k
  have hb : μ.real (stage μ c cyl next y n ∪ piece cyl next n y) ≤ c :=
    (measureReal_mono (union_subset (stage_sub μ c cyl next y n) (subset_iUnion (fun k => piece cyl next k y) n))).trans hm
  rw [stage]
  rw [ite_eq_left ⟨ha,hb⟩]
  exact subset_union_right

theorem history {y z : Y} (n : ℕ) (h : ∀ k < n, next k y = next k z) :
    stage μ c cyl next y n = stage μ c cyl next z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : Ready next y (n+1) ↔ Ready next z (n+1) := by
      unfold Ready
      exact forall_congr' fun k => forall_congr' fun hk => by rw [h k hk]
    have hp : piece cyl next n y = piece cyl next n z := by
      unfold piece
      rw [h n (Nat.lt_succ_self _)]
    rw [stage, stage, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), hp, he]


/-- Every membership has a nonblocked finite witness. -/
theorem witness {y : Y} {u : U} (h : u ∈ row μ c cyl next y) :
    ∃ n, Ready next y n ∧ u ∈ stage μ c cyl next y n := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  induction n with
  | zero => exact (notMem_empty _ hn).elim
  | succ n ih =>
    by_cases hr : Ready next y (n+1)
    · exact ⟨n+1,hr,hn⟩
    simp only [stage, hr, false_and, ite_false] at hn
    exact ih hn

variable [TopologicalSpace Y] [TopologicalSpace U]

omit [TopologicalSpace Y] in
theorem stage_open (ho : ∀ d, IsOpen (cyl d)) (y : Y) (n : ℕ) :
    IsOpen (stage μ c cyl next y n) := by
  induction n with
  | zero => exact isOpen_empty
  | succ n ih =>
    rw [stage]
    split
    · refine ih.union (isOpen_iff_mem_nhds.mpr ?_)
      rintro u ⟨d,hd,h⟩
      exact mem_of_superset ((ho d).mem_nhds h) (fun _ hw => ⟨d,hd,hw⟩)
    · exact ih

/-- Openness is required only for successful step outputs. There is no
assumption that the failure to settle a comparison is an open condition. -/
theorem joint_open (ho : ∀ d, IsOpen (cyl d))
    (hw : ∀ k d, IsOpen {y | next k y = some d}) :
    IsOpen {p : Y × U | p.2 ∈ row μ c cyl next p.1} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨n,hr,hn⟩ := witness μ c cyl next hp
  have he : ∀ᶠ q : Y × U in 𝓝 p, ∀ k : Fin n, next k p.1 = next k q.1 := by
    refine eventually_all.mpr fun k => ?_
    obtain ⟨d,hd⟩ := hr k k.isLt
    refine mem_of_superset (((hw k d).preimage continuous_fst).mem_nhds
      (show p ∈ _ from hd)) ?_
    intro q hq
    exact hd.trans (Eq.symm hq)
  have hu := ((stage_open μ c cyl next ho p.1 n).preimage continuous_snd).mem_nhds
    (show p ∈ _ from hn)
  filter_upwards [he, hu] with q hq hqu
  refine mem_iUnion.mpr ⟨n,?_⟩
  rw [← history μ c cyl next n (y := p.1) (z := q.1) (fun k hk => hq ⟨k,hk⟩)]
  exact hqu

end FirstJump.Majorants.Trim

