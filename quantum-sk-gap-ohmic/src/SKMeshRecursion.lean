module
public import SKSlabPenalty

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

def heatTower (w r : ℕ → ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ) :=
  Nat.rec (motive:=fun _ => (ℝ → ℝ) → (ℝ → ℝ)) id
    (fun j F f => F (massStep (w j) (r j) f))

def numeratorSteps (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (k : ℕ) :=
  heatTower (slabMass α k) (fun _ => β/Real.sqrt ((k:ℝ)+1)) (k+1) (terminalLog Γ β X 1) 0

def denominatorSteps (β : ℝ) (α : Measure ↥Band) (k : ℕ) :=
  heatTower (slabMass α k) (fun j => Real.sqrt (β^2/2*squareStep k j)) (k+1)
    (fun u => u+ -β^2/4) 0

def scalarPrice (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (k : ℕ) :=
  numeratorSteps Γ β X α k - denominatorSteps β α k

theorem tower_affine {w : ℕ → ℝ} (a : ∀ j, 0 ≤ w j) (r : ℕ → ℝ) (l : ℕ) (b u : ℝ) :
    heatTower w r l (fun x => x+b) u = u+b+∑ i ∈ Finset.range l, w i * r i^2/2 := by
  induction l generalizing b with
  | zero => simp [heatTower]
  | succ j ih =>
    change heatTower w r j (massStep (w j) (r j) (fun x => x+b)) u = _
    have f : massStep (w j) (r j) (fun x => x+b) =
        fun x => x+(b+w j*r j^2/2) := by
      funext t
      rw [affine_all (a j)]
      ring
    rw [f,ih,Finset.sum_range_succ]
    ring

theorem denominator_steps [IsProbabilityMeasure α] (β : ℝ) (k : ℕ) :
    denominatorSteps β α k = -β^2/4 * (∫ z, z.val^2 ∂α.map (rounded k)) := by
  rw [denominatorSteps,tower_affine (w:=slabMass α k) (fun i => measureReal_nonneg),zero_add,
    ← denominator_penalty]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Real.sq_sqrt (mul_nonneg (by positivity : 0 ≤ β^2/2) (slab_nonneg k i))]

theorem scalar_price [IsProbabilityMeasure α] (Γ β : ℝ) (X : Kern) (k : ℕ) :
    scalarPrice Γ β X α k =
    numeratorSteps Γ β X α k + β^2/4 * (∫ z, z.val^2 ∂α.map (rounded k)) := by
  rw [scalarPrice,denominator_steps];ring

theorem mass_one_step (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (k j : ℕ) :
    massStep 1 (β/Real.sqrt ((k:ℝ)+1)) (terminalLog Γ β X (level k (j+1))) =
      terminalLog Γ β X (level k j) := by
  funext u
  apply spin_heat hg hb
  rw [div_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1),level,level,Nat.cast_add,Nat.cast_one]
  ring

theorem extend_steps (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (k : ℕ)
    {w : ℕ → ℝ} (a : l ≤ m) (v : ∀ j, l ≤ j → j < m → w j = 1) :
    heatTower w (fun _ => β/Real.sqrt ((k:ℝ)+1)) m (terminalLog Γ β X (level k m)) =
    heatTower w (fun _ => β/Real.sqrt ((k:ℝ)+1)) l (terminalLog Γ β X (level k l)) := by
  induction m, a using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    change heatTower w _ j (massStep (w j) (β/Real.sqrt ((k:ℝ)+1))
      (terminalLog Γ β X (level k (j+1)))) = _
    rw [v j h (Nat.lt_succ_self _),mass_one_step hg hb]
    exact ih fun i f g => v i f (g.trans (Nat.lt_succ_self j))

-- REPORTS
end SK
end
end
#check SK.tower_affine
#print axioms SK.tower_affine
#check SK.denominator_steps
#print axioms SK.denominator_steps
#check SK.scalar_price
#print axioms SK.scalar_price
#check SK.mass_one_step
#print axioms SK.mass_one_step
#check SK.extend_steps
#print axioms SK.extend_steps
