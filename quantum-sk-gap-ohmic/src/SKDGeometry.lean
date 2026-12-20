module
public import SKDProject
public import SKDRestricted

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

-- A Gram point and a strong diagonal. Only the second coordinate is a clock kernel.
abbrev GramPoint := Kern × Kern
abbrev GramSample := ℕ → GramPoint
def gramRadius (z : GramPoint) := ‖z.1‖^2

def gramBlocks (hb : 0 < β) (z : GramSample) : FullBlocks := fun p =>
  if p.1 = p.2 then (z p.1).2 else inner ℝ (z p.1).1 (z p.2).1 • probeMark hb 0

def gramTape (hb : 0 < β) (Y : GramPoint → ℝ) (z : GramSample) : BiasTape :=
  (gramBlocks hb z,fun i => Y (z i))

theorem gram_continuous_blocks (hb : 0 < β) : Continuous (gramBlocks hb) := by
  apply continuous_pi
  intro p
  unfold gramBlocks
  split <;> fun_prop

theorem gram_tape_meas (hb : 0 < β) {Y : GramPoint → ℝ} (m : Measurable Y) :
    Measurable (gramTape hb Y) :=
  (gram_continuous_blocks hb).measurable.prodMk (measurable_pi_lambda _ fun _ => m.comp
    (measurable_pi_apply _))

theorem gram_off (hb : 0 < β) (z : GramSample) (u : j ≠ a) :
    cloneRetainedScalar hb (blockCompletion (gramBlocks hb z)) j a =
      inner ℝ (z j).1 (z a).1 := by
  simp [cloneRetainedScalar,blockCompletion,gramBlocks,u,real_inner_smul_right,
    static_length]

def frameRegular (hb : 0 < β) (A : FullBlocks) :=
  ∀ j, BddAbove (cloneDualRadiusCandidates hb (blockCompletion A) j)

theorem frame_meas (hb : 0 < β) : MeasurableSet {A | frameRegular hb A} := by
  have e : {A | frameRegular hb A} = ⋂ j : ℕ, ⋃ n : ℕ, radiusCut hb j n := by
    ext A
    simp only [Set.mem_ofPred_eq,frameRegular,Set.mem_iInter,Set.mem_iUnion]
    exact forall_congr' fun j => ⟨fun ⟨b,h⟩ => by
      obtain ⟨n,e⟩ := exists_nat_gt b
      exact ⟨n,fun _ a => (h a).trans e.le⟩,by rintro ⟨n,h⟩;exact ⟨_,h⟩⟩
  rw [e]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => (cut_closed ..).measurableSet

theorem frame_regular (h : retainedAlong hg hb N i ρ) :
    ∀ᵐ A ∂ρ.toMeasure.map Prod.fst, frameRegular hb A := by
  rw [ae_map_iff measurable_fst.aemeasurable (frame_meas hb)]
  filter_upwards [dual_regular h] with x u
  exact fun j => (u j).2

theorem gram_radius_return (hb : 0 < β) {z : GramSample} (h : frameRegular hb (gramBlocks hb z))
    (j : ℕ) {p : ℕ → ℕ} (u : Tendsto p atTop atTop) (t : Tendsto (fun k => z (p k)) atTop (𝓝 (z j))) :
    cloneActualDualRadius hb (blockCompletion (gramBlocks hb z)) j = gramRadius (z j) := by
  have b : dualRegular hb (blockCompletion (gramBlocks hb z)) j := by
    refine ⟨fun a c => ?_,h j⟩
    by_cases e : a=c
    · rw [e]
    rw [gram_off hb z e,gram_off hb z (Ne.symm e),real_inner_comm]
  have r : rowReturn (gramBlocks hb z) j p := by
    refine ⟨u,?_,fun a q => ?_⟩
    · simpa only [gramBlocks,↓reduceIte] using t.snd_nhds
    rw [gramBlocks,if_neg q.symm]
    apply ((t.fst_nhds.inner (tendsto_const_nhds (x:=(z a).1))).smul (tendsto_const_nhds
      (x:=probeMark hb 0))).congr'
    filter_upwards [u.eventually (eventually_gt_atTop a)] with k d
    simp only [gramBlocks,d.ne',↓reduceIte]
  apply tendsto_nhds_unique (neighbor_radius b r)
  rw [gramRadius,← real_inner_self_eq_norm_sq]
  apply ((tendsto_const_nhds (x:=(z j).1)).inner t.fst_nhds).congr'
  filter_upwards [u.eventually (eventually_gt_atTop j)] with k d
  exact (gram_off hb z d.ne).symm

-- REPORTS
end SK
end
end
#check SK.gram_continuous_blocks
#print axioms SK.gram_continuous_blocks
#check SK.gram_tape_meas
#print axioms SK.gram_tape_meas
#check SK.gram_off
#print axioms SK.gram_off
#check SK.frame_meas
#print axioms SK.frame_meas
#check SK.frame_regular
#print axioms SK.frame_regular
#check SK.gram_radius_return
#print axioms SK.gram_radius_return
