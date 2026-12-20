module
public import SKRPhysicalEvent
public import SKCloneFiniteTauUpper
public import SKClonePowerRecursion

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

variable {l : Fin m → Fin d} {B : PinPanel d} {z : ↥Band}

theorem split_terminal (hb : 0 < β) (D : Kern) (s : ℝ) (d : ℕ) :
    splitPanel hb D s d = cloneGroupTerminal d (probeMark hb 0) D s := rfl

theorem split_fiber_nonempty (h : retainedAlong hg hb N i ρ) (g : retainedGood Γ hb ρ x)
    (a : dualRegular hb x j) (b : markedNeighbors hb x j) (l : Fin m → Fin d) :
    (empiricalFiber ρ l (physicalSplit hb x j d)).Nonempty := by
  let r := fun n => hitScan hb j d n x.1
  let u := fun n => (x.2 (cloneGlobalMomentKey (r n) l)).2
  obtain ⟨v,φ,t,w⟩ := CompactSpace.tendsto_subseq u
  exact ⟨v,fiber_closed (fun n => empirical_point h (r (φ n)) l g.1)
    ((hits_converge g a b d).comp t.tendsto_atTop) w⟩

theorem empirical_gram (h : retainedAlong hg hb N i ρ)
    (p : z ∈ empiricalFiber ρ l B) (a b : Fin d) (u : ClockVector) :
    2*|inner ℝ (clockRank u u) (B (a,b))| ≤
      inner ℝ (clockRank u u) (B (a,a)) + inner ℝ (clockRank u u) (B (b,b)) := by
  let F := fun j (y : PinPanel d × ↥Band) => inner ℝ (clockRank u u) (y.1 j)
  have c (j) : Continuous (F j) := continuous_const.inner ((continuous_apply j).comp continuous_fst)
  have o := isClosed_le (continuous_const.mul (c (a,b)).abs)
    ((c (a,a)).add (c (b,b))) (f:=fun y => 2*|F (a,b) y|)
  exact fiber_closed_rule h p o (fun _ p => rank_gram β (p a) (p b) u)

theorem physical_split_positive (h : retainedAlong hg hb N i ρ) (g : retainedGood Γ hb ρ x)
    (a : dualRegular hb x j) (b : markedNeighbors hb x j) :
    positiveClock (x.1 (j,j) - cloneActualDualRadius hb x j • probeMark hb 0) := by
  obtain ⟨w,t⟩ := (g.2.2.2.2 j).1
  have e := contact_positive hg hb t.2.2.1
  refine ⟨fun u v => ?_,fun u => ?_⟩
  · rw [inner_sub_right,inner_sub_right,e.1,real_inner_smul_right,real_inner_smul_right,
      static_projector,static_projector,mul_comm (∫ t, u t ∂clock)]
  obtain ⟨v,f⟩ := split_fiber_nonempty h g a b (id : Fin 2 → Fin 2)
  have z := empirical_gram h f 0 1 u
  simp only [physicalSplit,splitPanel,zero_ne_one,↓reduceIte] at z
  rw [inner_sub_right]
  linarith [le_abs_self (inner ℝ (clockRank u u) (cloneActualDualRadius hb x j • probeMark hb 0))]

theorem pair_fiber (h : retainedAlong hg hb N i ρ) {v : Fin 2 → Fin d}
    (p : z ∈ empiricalFiber ρ v B) :
    z.val = inner ℝ (probeMark hb 0) (B (v 0,v 1)) := by
  have c : Continuous (fun y : PinPanel d × ↥Band => y.2.val) := continuous_subtype_val.comp continuous_snd
  have u : Continuous (fun y : PinPanel d × ↥Band => inner ℝ (probeMark hb 0) (y.1 (v 0,v 1))) :=
    continuous_const.inner ((continuous_apply _).comp continuous_fst)
  apply fiber_closed_rule h p (isClosed_eq c u)
  intro k q
  change clone_original_actual_empirical_moment β v q =
    inner ℝ (probeMark hb 0) (Rblock β (q (v 0)) (q (v 1)))
  rw [static_project,static_formula]
  simp [clone_original_actual_empirical_moment,cloneOriginalSiteMoment,Fin.prod_univ_two]

theorem split_pair_exact (h : retainedAlong hg hb N i ρ) {v : Fin 2 → Fin d} (r : v 0 ≠ v 1)
    (p : z ∈ empiricalFiber ρ v (splitPanel hb D s d)) : z.val = s := by
  rw [pair_fiber h p]
  simp only [splitPanel,r,↓reduceIte,real_inner_smul_right,real_inner_self_eq_norm_sq,static_length,mul_one]

-- REPORTS
end SK
end
end
#check SK.split_terminal
#print axioms SK.split_terminal
#check SK.split_fiber_nonempty
#print axioms SK.split_fiber_nonempty
#check SK.empirical_gram
#print axioms SK.empirical_gram
#check SK.physical_split_positive
#print axioms SK.physical_split_positive
#check SK.pair_fiber
#print axioms SK.pair_fiber
#check SK.split_pair_exact
#print axioms SK.split_pair_exact
