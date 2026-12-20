module
public import SKRShift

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

def movePin (a n : ℕ) : ℕ ↪ ℕ where
  toFun j := if j = a then a+n+1 else if a+n < j then j+1 else j
  inj' := by
    intro j k e
    dsimp only at e
    split_ifs at e <;> omega

theorem pin_escapes (a n k : ℕ) (p : 0 < k) :
    a + n < (movePin a n)^[k] a := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases e : k = 0
    · simp [e,movePin]
    have v := ih (by omega)
    change a+n < if (movePin a n)^[k] a = a then _ else _
    split_ifs <;> omega

theorem pin_fixes (a n k b : ℕ) (v : b ≤ n) (e : b ≠ a) :
    (movePin a n)^[k] b = b := by
  have u : movePin a n b = b := by
    simp [movePin,e,show ¬a+n<b by omega]
  exact Function.iterate_fixed u k

theorem block_iterate (A : FullBlocks) (r : ℕ ↪ ℕ) (k a b : ℕ) :
    (shiftBlocks r)^[k] A (a,b) = A (r^[k] a,r^[k] b) := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih (r a) (r b)

def rowReturn (A : FullBlocks) (a : ℕ) (p : ℕ → ℕ) :=
    Tendsto p atTop atTop ∧ Tendsto (fun k => A (p k,p k)) atTop (𝓝 (A (a,a))) ∧
      ∀ b, b ≠ a → Tendsto (fun k => A (p k,b)) atTop (𝓝 (A (a,b)))

theorem retained_returns (h : retainedAlong hg hb N i ρ) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ a, ∃ p, rowReturn x.1 a p := by
  apply ae_all_iff.mpr
  intro a
  have b := fun n => (block_preserving h (movePin a n)).conservative.ae_frequently_mem_of_mem_nhds
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (ae_all_iff.mpr b)] with x hx
  obtain ⟨U,u⟩ := (𝓝 x.1).exists_antitone_basis
  choose k hk g using fun n => ((hx n _ (u.mem n)).and_eventually (eventually_gt_atTop 0)).exists
  have z := tendsto_pi_nhds.mp (u.tendsto hk)
  refine ⟨fun n => (movePin a n)^[k n] a, tendsto_atTop.2 fun l => ?_,?_,fun j v => ?_⟩
  · filter_upwards [eventually_ge_atTop l] with n hn
    have w := pin_escapes a n (k n) (g n)
    change l ≤ (movePin a n)^[k n] a
    omega
  · exact (z (a,a)).congr fun n => block_iterate _ _ _ _ _
  · apply (z (a,j)).congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [block_iterate,pin_fixes a n _ j hn v]

-- REPORTS
end SK
end
end
#check SK.pin_escapes
#print axioms SK.pin_escapes
#check SK.pin_fixes
#print axioms SK.pin_fixes
#check SK.block_iterate
#print axioms SK.block_iterate
#check SK.retained_returns
#print axioms SK.retained_returns
