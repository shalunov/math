module
public import SKIsolation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}

theorem isolation_diverges {p : ℝ} {g : ℕ → ℝ} (a : 1 < m) (h : 0 < p) (z : 0 < g m)
    (u : ∀ i, 0 ≤ g i) (w : Antitone g)
    (r : ∀ i, m ≤ i → i * g (i+1) = ((i:ℝ)-1+p)*g i) (C : ℝ) :
    ∃ n, m ≤ n ∧ C < ((n:ℝ)-1)*g n := by
  let v := fun i : ℕ => ((i:ℝ)-1)*g i
  have t (i : ℕ) (l : m ≤ i) : v (i+1) = v i + p*g i := by
    unfold v
    push_cast
    linarith [r i l]
  have y (i : ℕ) (l : m ≤ i) : v m ≤ v i := by
    induction i,l using Nat.le_induction with
    | base => exact le_rfl
    | succ i b ih => rw [t i b];exact ih.trans (le_add_of_nonneg_right (mul_nonneg h.le (u i)))
  have q (i : ℕ) (l : m ≤ i) : v i + p*(v m/2) ≤ v (i+i) := by
    have j (k : ℕ) (b : k ≤ i) : v i + k*(p*g (i+i)) ≤ v (i+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc,t _ (by omega)]
        push_cast
        linarith [ih (by omega),mul_le_mul_of_nonneg_left (w (show i+k ≤ i+i by omega)) h.le]
    have f := y (i+i) (by omega)
    change v m ≤ ((↑(i+i:ℕ):ℝ)-1)*g (i+i) at f
    push_cast at f
    have b : v m / 2 ≤ i*g (i+i) := by linarith [u (i+i)]
    linarith [j i le_rfl,mul_le_mul_of_nonneg_left b h.le]
  have o : 0 < v m := mul_pos (sub_pos.mpr (by exact_mod_cast a)) z
  obtain ⟨k,b⟩ := exists_nat_gt (C / (p*(v m/2)))
  have d (k : ℕ) : ∃ n, m ≤ n ∧ k*(p*(v m/2)) ≤ v n := by
    induction k with
    | zero => exact ⟨m,le_rfl,by simpa using o.le⟩
    | succ k ih =>
      obtain ⟨n,l,e⟩ := ih
      refine ⟨n+n,by omega,?_⟩
      push_cast
      linarith [q n l]
  obtain ⟨n,l,e⟩ := d k
  exact ⟨n,l,lt_of_lt_of_le ((div_lt_iff₀ (by positivity)).mp b) e⟩

theorem edge_marginal (s : SelectedArray Γ β γ X N v ρ) (h : i ≠ j) (b : MeasurableSet B) :
    ρ.toMeasure.real {x | x (i,j) ∈ B} = (overlapMarginal ρ).real B := by
  let f : Fin 2 → ℕ := ![i,j]
  have a : Function.Injective f := by
    intro u t
    fin_cases u <;> fin_cases t <;> simp [f,h,Ne.symm h]
  let A : Set (ReplicaPanel 2) := {x | x (0,1) ∈ B}
  have mA : MeasurableSet A := measurable_pi_apply _ b
  have r := congrArg (fun μ : Measure (ReplicaPanel 2) => μ A) (panel_exchange s f a)
  change (ρ.toMeasure.map _) A = (ρ.toMeasure.map _) A at r
  rw [Measure.map_apply (sub_panel_cont _).measurable mA,Measure.map_apply (first_panel_cont _).measurable mA] at r
  rw [overlapMarginal,measureReal_def,measureReal_def,Measure.map_apply
    (show Measurable (fun x : ReplicaTape => x (0,1)) from measurable_pi_apply _) b]
  exact congrArg ENNReal.toReal r

-- REPORTS
end SK
end
end
#check SK.isolation_diverges
#print axioms SK.isolation_diverges
#check SK.edge_marginal
#print axioms SK.edge_marginal
