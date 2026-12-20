module
public import SKRMarkedReturn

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

def markedNeighbors (hb : 0 < β) (x : CloneRetained) (j : ℕ) :=
  ∃ p, rowReturn x.1 j p ∧
    Tendsto (fun n => cloneActualDualRadius hb x (p n)) atTop (𝓝 (cloneActualDualRadius hb x j)) ∧
    Tendsto (fun n => cloneRetainedScalar hb x j (p n)) atTop (𝓝 (cloneActualDualRadius hb x j))

def pinError (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

theorem pinError_pos (n : ℕ) : 0 < pinError n := by unfold pinError; positivity

theorem pinError_limit : Tendsto pinError atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem marked_neighbors (h : retainedAlong hg hb N i ρ) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, markedNeighbors hb x j := by
  apply ae_all_iff.mpr
  intro a
  filter_upwards [fine_return h a,dual_regular h] with x hx d
  obtain ⟨U,u⟩ := (𝓝 x.1).exists_antitone_basis
  choose k g hk w using fun n => hx n _ (u.mem n) _ (pinError_pos n)
  have z := tendsto_pi_nhds.mp (u.tendsto hk)
  let p := fun n => (movePin a n)^[k n] a
  have r : rowReturn x.1 a p := by
    refine ⟨tendsto_atTop.2 fun l => ?_,?_,fun j v => ?_⟩
    · filter_upwards [eventually_ge_atTop l] with n hn
      have b := pin_escapes a n (k n) (g n)
      unfold p
      omega
    · exact (z (a,a)).congr fun n => block_iterate _ _ _ _ _
    · apply (z (a,j)).congr'
      filter_upwards [eventually_ge_atTop j] with n hn
      rw [block_iterate,pin_fixes a n _ j hn v]
  refine ⟨p,r,Metric.tendsto_nhds.mpr fun ε l => ?_,neighbor_radius (d a) r⟩
  filter_upwards [pinError_limit.eventually (gt_mem_nhds l)] with n hn
  exact (w n).trans hn

def nearPin (hb : 0 < β) (x : CloneRetained) (j : ℕ) (ε : ℝ) (a : ℕ) :=
  j ≠ a ∧ dist (x.1 (a,a)) (x.1 (j,j)) < ε ∧
    dist (cloneActualDualRadius hb x a) (cloneActualDualRadius hb x j) < ε ∧
    dist (cloneRetainedScalar hb x j a) (cloneActualDualRadius hb x j) < ε

def nearTuple (hb : 0 < β) (x : CloneRetained) (j : ℕ) (ε : ℝ) (r : Fin d ↪ ℕ) :=
  (∀ i, nearPin hb x j ε (r i)) ∧
    ∀ i k, i ≠ k → dist (cloneRetainedScalar hb x (r i) (r k)) (cloneActualDualRadius hb x j) < ε

theorem nearby_tuples (h : dualRegular hb x j) (u : markedNeighbors hb x j)
    (ε : ℝ) (l : 0 < ε) (d : ℕ) : ∃ r : Fin d ↪ ℕ, nearTuple hb x j ε r := by
  induction d with
  | zero => exact ⟨initialPins 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨r,a,b⟩ := ih
    obtain ⟨p,e,f,g⟩ := u
    have w : ∀ᶠ k in atTop, ∀ i, r i < p k ∧
        dist (cloneRetainedScalar hb x (p k) (r i)) (cloneActualDualRadius hb x j) < ε := by
      apply eventually_all.mpr
      intro i
      exact (e.1.eventually (eventually_gt_atTop _)).and
        ((row_scalar hb e (a i).1.symm).eventually
          (Metric.isOpen_ball.mem_nhds (show cloneRetainedScalar hb x j (r i) ∈
            Metric.ball (cloneActualDualRadius hb x j) ε from (a i).2.2.2)))
    obtain ⟨k,t,v,z,y,o⟩ := (w.and ((e.1.eventually (eventually_gt_atTop j)).and
      ((Metric.tendsto_nhds.mp e.2.1 ε l).and ((Metric.tendsto_nhds.mp f ε l).and
        (Metric.tendsto_nhds.mp g ε l))))).exists
    have c : p k ∉ Set.range r := by rintro ⟨i,z'⟩; exact (t i).1.ne z'
    refine ⟨⟨Fin.cons (p k) r,Fin.cons_injective_of_injective c r.injective⟩,?_,?_⟩
    · exact Fin.cases ⟨v.ne,z,y,o⟩ a
    · intro i i' n
      cases i using Fin.cases <;> cases i' using Fin.cases with
      | zero =>
        first | exact (n rfl).elim
              | rename_i u'; exact (h.1 (p k) (r u')) ▸ (t u').2
      | succ v' =>
        first | exact (t v').2
              | exact b _ v' (fun g' => n (congrArg Fin.succ g'))

-- REPORTS
end SK
end
end
#check SK.pinError_pos
#print axioms SK.pinError_pos
#check SK.pinError_limit
#print axioms SK.pinError_limit
#check SK.marked_neighbors
#print axioms SK.marked_neighbors
#check SK.nearby_tuples
#print axioms SK.nearby_tuples
