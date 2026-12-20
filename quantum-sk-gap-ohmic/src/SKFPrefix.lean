module
public import SKFSpatialKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def suffix (F : ℝ → ℝ) (w : ℕ → ℝ) (s : ℝ) (n i : ℕ) :=
  heatTower (fun j => w (j+i)) (fun _ => s) (n-i) F

theorem suffix_zero (F : ℝ → ℝ) (w : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    suffix F w s n 0 = heatTower w (fun _ => s) n F := by simp [suffix]

theorem suffix_step (F : ℝ → ℝ) (w : ℕ → ℝ) (s : ℝ) {i n : ℕ} (e : i < n) :
    suffix F w s n i = massStep (w i) s (suffix F w s n (i+1)) := by
  unfold suffix
  rw [show n-i = n-(i+1)+1 by omega,heat_from_left]
  unfold shiftSeq
  simp only [Nat.zero_add,show ∀ j : ℕ, j+1+i=j+(i+1) by intro;omega]

theorem suffix_full (F : ℝ → ℝ) (w : ℕ → ℝ) (s : ℝ) {i n : ℕ} (e : i ≤ n) :
    heatTower w (fun _ => s) i (suffix F w s n i) = heatTower w (fun _ => s) n F := by
  induction i with
  | zero => exact suffix_zero ..
  | succ i ih =>
    rw [←ih (by omega),suffix_step F w s (show i < n by omega)]
    rfl

def pull (s : ℝ) (w : ℕ → ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ :=
  Nat.rec (motive:=fun _ => (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ) (fun _ G => G)
    fun i prev F G => prev (massStep (w i) s F) (transportCell F (w i) s G)

theorem pull_left (s : ℝ) (w : ℕ → ℝ) (i : ℕ) (F G : ℝ → ℝ) :
    pull s w (i+1) F G = transportCell (heatTower (shiftSeq w) (fun _ => s) i F)
      (w 0) s (pull s (shiftSeq w) i F G) := by
  induction i generalizing F G with
  | zero => rfl
  | succ i ih => exact ih (massStep (w (i+1)) s F) (transportCell F (w (i+1)) s G)

theorem transport_tame (h : controlledLog C F) (p : 0 ≤ d) (s : ℝ) (g : Tame G) :
    Tame (transportCell F d s G) := by
  obtain ⟨m,b,v⟩ := g
  refine ⟨heat_test_meas h m p s,b,fun x => ?_⟩
  have := heat_draw_prob h d s x
  rw [transportCell,←Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C:=b) (Eventually.of_forall fun _ =>
    (Real.norm_eq_abs _).trans_le (v _))).trans_eq (by simp)

theorem march_pull (h : controlledLog C F) (p : ∀ j, 0 ≤ w j) (s : ℝ) (i : ℕ)
    (g : Tame G) :
    (∫ y, G y ∂march w s i F) = pull s w i F G 0 := by
  induction i generalizing F C G with
  | zero => exact integral_dirac G (0:ℝ)
  | succ i ih =>
    have v := heat_step_bound h s (p i)
    have := march_prob v p s i
    rw [march_succ,(advance_facts h (p i) s _).2 G g]
    exact ih v (transport_tame h (p i) s g)

theorem carried_pull (F : ℝ → ℝ) (w : ℕ → ℝ) (s : ℝ) (i n : ℕ) (e : i < n) :
    carried F s n w i = pull s w i (suffix F w s n i)
      (fun x => deriv (suffix F w s n (i+1)) x ^ 2) := by
  induction i generalizing n w with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have a (j) : suffix F w s (n+1) (j+1) = suffix F (shiftSeq w) s n j := by
        simp [suffix,shiftSeq,Nat.add_assoc]
      rw [pull_left,a,a,←ih (shiftSeq w) n (by omega),suffix_full F (shiftSeq w) s (by omega : i ≤ n)]
      rfl
-- REPORTS
end SK
end
end
#check SK.suffix_zero
#print axioms SK.suffix_zero
#check SK.suffix_step
#print axioms SK.suffix_step
#check SK.suffix_full
#print axioms SK.suffix_full
#check SK.pull_left
#print axioms SK.pull_left
#check SK.transport_tame
#print axioms SK.transport_tame
#check SK.march_pull
#print axioms SK.march_pull
#check SK.carried_pull
#print axioms SK.carried_pull
