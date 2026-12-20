module
public import SKMEmbed

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}

abbrev Pattern (m l : ℕ) := Fin m → Code m l
def keys (k l m : ℕ) (x : ReplicaTape) := keyAt (firstPanel m x) k l
def shape (k : ℕ) (c : Pattern m l) := {p : ReplicaPanel m | keyAt p k l = c}

theorem shape_meas (k : ℕ) (c : Pattern m l) : MeasurableSet (shape k c) := by
  have e : shape k c =
      ⋂ (i : Fin m) (j : Fin (l+1)) (a : Fin m),
        {p : ReplicaPanel m | (a = i ∨ level k (j.val+1) ≤ (p (i,a)).val) ↔ a ∈ c i j} := by
    ext p
    simp only [shape,Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨fun h i j a => by rw [← h,keyAt,meet_mem],
      fun h => funext fun i => funext fun j => Finset.ext fun a => by rw [keyAt,meet_mem];exact h i j a⟩
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun a => ?_
  have u : MeasurableSet {p : ReplicaPanel m | level k (j.val+1) ≤ (p (i,a)).val} :=
    measurableSet_le measurable_const (measurable_subtype_coe.comp (measurable_pi_apply _))
  by_cases b : a = i <;> by_cases h : a ∈ c i j <;> simp [b,h]
  · exact measurableSet_setOfPred.mp u
  simpa [Set.compl_ofPred] using u.compl

theorem shape_expand {P : Type} [MeasurableSpace P] (μ : Measure P) [IsFiniteMeasure μ]
    {w : P → Pattern m l} (h : ∀ c, MeasurableSet {x | w x = c})
    (A : Set P) (a : MeasurableSet A) (f : Pattern m l → ℝ) :
    (∫ x, A.indicator (fun y => f (w y)) x ∂μ) =
      ∑ c, μ.real ({x | w x = c} ∩ A) * f c := by
  let S := fun c => {x | w x = c} ∩ A
  have b (c) : MeasurableSet (S c) := (h c).inter a
  have z (x) : A.indicator (fun y => f (w y)) x =
      ∑ c, (S c).indicator (fun _ => f c) x := by
    rw [Finset.sum_eq_single (w x)]
    · simp [S,Set.indicator]
    · intro c _ e
      exact Set.indicator_of_notMem (fun p : x ∈ S c => e p.1.symm) _
    simp
  simp_rw [z]
  rw [integral_finsetSum _ fun c _ => (integrable_const _).indicator (b c)]
  simp_rw [integral_indicator (b _),setIntegral_const,smul_eq_mul]
  rfl

theorem shape_tame {P : Type} [MeasurableSpace P] {w : P → Pattern m l}
    (h : ∀ c, MeasurableSet {x | w x = c}) (f : Pattern m l → ℝ) :
    Tame (fun x => f (w x)) := by
  let : MeasurableSpace (Pattern m l) := ⊤
  have a : Measurable w := measurable_to_countable' h
  have b : Measurable f := fun _ _ => trivial
  exact ⟨b.comp a,∑ c, |f c|,fun x => Finset.single_le_sum (f:=fun c => |f c|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (w x))⟩

theorem keys_meas (k : ℕ) (c : Pattern m l) : MeasurableSet {x | keys k l m x = c} :=
  (first_panel_cont m).measurable (shape_meas k c)

def mixKeys (ρ : ProbabilityMeasure ReplicaTape) (k : ℕ) (f : Pattern m l → ℝ) :=
  ∫ x, f (keys k l m x) ∂ρ.toMeasure

theorem mix_expand (ρ : ProbabilityMeasure ReplicaTape) (k : ℕ) (f : Pattern m l → ℝ) :
    mixKeys ρ k f = ∑ c, ρ.toMeasure.real {x | keys k l m x = c} * f c := by
  simpa [mixKeys] using shape_expand ρ.toMeasure (keys_meas k) Set.univ MeasurableSet.univ f

-- REPORTS
end SK
end
end
#check SK.shape_meas
#print axioms SK.shape_meas
#check SK.shape_expand
#print axioms SK.shape_expand
#check SK.shape_tame
#print axioms SK.shape_tame
#check SK.keys_meas
#print axioms SK.keys_meas
#check SK.mix_expand
#print axioms SK.mix_expand
