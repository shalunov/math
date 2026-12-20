module
public import SKScalarSample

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

def observed (β : ℝ) (p : Fin m → History n) := edgeOf m (overlapPanel β p)

def goodFrame (hb : 0 < β) (D : Kern) (ε : ℝ) (p : Fin m → History n) :=
  ∀ i j, ‖Rblock β (p i) (p j) - scalarBlock hb D (observed β p) (i,j)‖ ≤ ε

theorem observed_pair (p : Fin m → History n) {i j : Fin m} (h : i ≠ j) (β : ℝ) :
    symEdge (observed β p) (i,j) = staticCoord β (p i,p j) := by
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun t => h (Fin.ext t)) with a|a
  · rw [symEdge,dif_pos a];rfl
  rw [symEdge,dif_neg a.not_gt,dif_pos a]
  change staticCoord β (p j,p i) = _
  rw [static_formula,static_formula]
  simp [mul_comm]

theorem good_outside (hb : 0 < β) (e : 0 < ε) {r : ℝ} (l : Suppressed β ε r D μ)
    (m : ℕ) :
    ∃ A : Set (Fin m → History n), (iidPaths μ m).real A ≤ m^2*Real.exp (-(n*r)) ∧
      ∀ p ∉ A, goodFrame hb D ε p := by
  let f := fun t : Fin m × Fin m =>
    if t.1 = t.2 then (fun x : Fin m → History n => x t.1) ⁻¹' farBath β ε D n
    else (fun x : Fin m → History n => (x t.1,x t.2)) ⁻¹' nonstaticEvent β ε n
  have z (t : Fin m × Fin m) : (iidPaths μ m).real (f t) ≤ Real.exp (-(n*r)) := by
    unfold f
    split_ifs with h
    · have w : MeasurePreserving (fun x : Fin m → History n => x t.1) (iidPaths μ m) μ :=
        measurePreserving_eval (fun _ : Fin m => μ) t.1
      rw [measureReal_def,w.measure_preimage (far_bath_meas β ε D n).nullMeasurableSet]
      exact l.1
    rw [measureReal_def,(iid_pair μ h).measure_preimage (nonstatic_event_meas β ε n).nullMeasurableSet]
    exact l.2
  refine ⟨⋃ t, f t,(measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun i _ => z i)).trans_eq ?_),?_⟩
  · simp [sq]
  intro p v i j
  have h : p ∉ f (i,j) := fun a => v (Set.mem_iUnion.mpr ⟨_,a⟩)
  rw [scalarBlock]
  by_cases d : i = j
  · subst j
    simp only [f,if_true,Set.mem_preimage,farBath,Set.mem_ofPred_eq,not_lt] at h
    rw [if_pos rfl,norm_sub_rev]
    change ‖D - Qblock β (p i)‖ ≤ ε
    nlinarith
  simp only [f,if_neg d,Set.mem_preimage,nonstaticEvent,Set.mem_ofPred_eq,not_lt] at h
  rw [if_neg d,observed_pair _ d]
  rw [← static_norm hb] at h
  nlinarith

-- REPORTS
end SK
end
end
#check SK.observed_pair
#print axioms SK.observed_pair
#check SK.good_outside
#print axioms SK.good_outside
