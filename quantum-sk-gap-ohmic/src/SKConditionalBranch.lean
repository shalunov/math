module
public import SKBranchWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}
variable {α : Measure ↥Band} {z : ↥Band} {r : ↥Band}

def below (ρ : ProbabilityMeasure ReplicaTape) (t : ℝ) :=
  (overlapMarginal ρ).real {z | z.val < t}

theorem branch_balance {m K A B C R : ℝ}
    (p : 0 < m) (x : m*A = K*R) (y : m*B = C*R) : K*B = C*A := by
  apply mul_left_cancel₀ p.ne'
  rw [mul_left_comm m K,mul_left_comm m C,y,x,mul_left_comm]

theorem conditional_branch (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (e : Fin m) {A : Set (ReplicaPanel m)} (a : MeasurableSet A)
    {b t : ℝ} (h : b ≤ t) (I : Finset (Fin m)) (c : Fin m → ℕ)
    (f : ∀ p ∈ A, (meetClass e b p).card = k)
    (g : ∀ p ∈ A, ∀ i ∈ I, (meetClass i t p).card = c i)
    (j : ∀ p ∈ A, ∀ i ∈ I, i ∈ meetClass e b p)
    (r : ∀ p ∈ A, ∀ i ∈ I, ∀ l ∈ I, i ≠ l → l ∉ meetClass i t p)
    (u : ∑ i ∈ I, c i = k) :
    let a₀ := below ρ b
    let d := below ρ t
    let P := ρ.toMeasure.real (joins m A e {z | b ≤ z.val})
    ((k-a₀)*ρ.toMeasure.real (newChild A e b t I) = (I.card*d-a₀)*P) ∧
    (∀ i ∈ I, (k-a₀)*ρ.toMeasure.real (joins m A i {z | t ≤ z.val}) = (c i-d)*P) := by
  intro a₀ d P
  have y := cluster_weight hg hb s e a b (k:=k)
    (fun p l => (meet_size e b p).symm.trans (f _ l))
  have p : (0:ℝ) < m := Nat.cast_pos.mpr (Fin.pos e)
  exact ⟨branch_balance p y (branch_weight hg hb s e a h I c f g j r u),fun i w =>
    branch_balance p y (cluster_weight hg hb s i a t (k:=c i)
      (fun p l => (meet_size i t p).symm.trans (g _ l i w)))⟩

-- REPORTS
end SK
end
end
#check SK.branch_balance
#print axioms SK.branch_balance
#check SK.conditional_branch
#print axioms SK.conditional_branch
