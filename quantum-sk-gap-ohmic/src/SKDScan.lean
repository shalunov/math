module
public import SKDReturn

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
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

def localCell (hb : 0 < β) (j b n : ℕ) (A : FullBlocks) :=
  cloneActualDualRadius hb (blockCompletion A) b + cloneActualDualRadius hb (blockCompletion A) j -
      2 * cloneRetainedScalar hb (blockCompletion A) b j < (shrinkPin n)^2 ∧
    dist (A (b,b)) (A (j,j)) < shrinkPin n

def physicalChoice (hb : 0 < β) (j i n : ℕ) (A : FullBlocks) :=
  lane j i (seek fun k => localCell hb j (lane j i k) n A)

def physicalSearch (hb : 0 < β) : BlockScan := fun j _ n A =>
  ⟨fun i => physicalChoice hb j i.val n A,fun _ _ e => Fin.ext (separate_lane e).1⟩

theorem cell_meas (hb : 0 < β) (j b n : ℕ) :
    MeasurableSet {A | localCell hb j b n A} := by
  have m := ((clone_retained_scalar_cont hb b j).comp completion_cont).measurable
  exact (measurableSet_lt (((radius_measurable hb b).add (radius_measurable hb j)).sub
      (measurable_const.mul m)) measurable_const).inter
    (measurableSet_lt (show Measurable (fun A : FullBlocks => dist (A (b,b)) (A (j,j))) by fun_prop)
      measurable_const)

theorem choice_meas (hb : 0 < β) (j i n : ℕ) : Measurable (physicalChoice hb j i n) :=
  (measurable_of_countable (lane j i)).comp (seek_meas (fun _ => cell_meas ..))

theorem search_meas (hb : 0 < β) (j d n : ℕ) (r : Fin d ↪ ℕ) :
    MeasurableSet {A | physicalSearch hb j d n A = r} := by
  have e : {A | physicalSearch hb j d n A = r} =
      ⋂ i : Fin d, (physicalChoice hb j i.val n) ⁻¹' {r i} := by
    ext A
    rw [Set.mem_iInter]
    exact ⟨fun h i => DFunLike.congr_fun h i,fun h => Function.Embedding.ext h⟩
  rw [e]
  exact MeasurableSet.iInter fun i => choice_meas hb j i.val n (measurableSet_singleton _)

def decodedGram (hb : 0 < β) (z : GramSample) :=
  ∀ j, cloneActualDualRadius hb (blockCompletion (gramBlocks hb z)) j = gramRadius (z j)

theorem cell_exact (hb : 0 < β) {z : GramSample} (h : decodedGram hb z)
    (j b n : ℕ) (k : j ≠ b) :
    localCell hb j b n (gramBlocks hb z) ↔ z b ∈ Metric.ball (z j) (shrinkPin n) := by
  rw [localCell,h b,h j,gram_off hb z k.symm,Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  simp only [gramBlocks,↓reduceIte,gramRadius]
  rw [add_sub_right_comm,← norm_sub_sq_real,← dist_eq_norm]
  exact and_congr_left' (sq_lt_sq₀ (dist_nonneg) (shrinkPin_pos n).le)

theorem exact_choice (hb : 0 < β) {z : GramSample} (h : decodedGram hb z)
    (j i n : ℕ) : physicalChoice hb j i n (gramBlocks hb z) = localIndex j i n z := by
  unfold physicalChoice localIndex
  congr 2
  exact funext fun k => propext (cell_exact hb h _ _ _ (lane_after j i k))

theorem local_meas (j i n : ℕ) : Measurable (localIndex j i n) := by
  refine (measurable_of_countable (lane j i)).comp (seek_meas fun k => ?_)
  exact measurableSet_lt
    (show Measurable (fun z : GramSample => dist (z (lane j i k)) (z j)) by fun_prop) measurable_const

-- REPORTS
end SK
end
end
#check SK.cell_meas
#print axioms SK.cell_meas
#check SK.choice_meas
#print axioms SK.choice_meas
#check SK.search_meas
#print axioms SK.search_meas
#check SK.cell_exact
#print axioms SK.cell_exact
#check SK.exact_choice
#print axioms SK.exact_choice
#check SK.local_meas
#print axioms SK.local_meas
