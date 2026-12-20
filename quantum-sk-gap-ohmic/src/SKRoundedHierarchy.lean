module
public import SKMeshCut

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

theorem rounded_update (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (k m : ℕ) (T : GridCut) :
    ρ.toMeasure.real (upperRect (m+1) (recut k T)) =
    cascadeStep ((overlapMarginal ρ).map (rounded k)) m (fun S => ρ.toMeasure.real (upperRect m (recut k S))) T := by
  unfold cascadeStep
  split_ifs with p
  · let e := (pivot_exists T p).choose
    simp only [recut_step,recut_star,gate_tail]
    let S := starCut (recut k T) e (fun j => gate k (T j m))
    let B : Set ↥Band := {z | gate k (T e m) ≤ z.val}
    obtain ⟨C,h,l⟩ := rect_view S m
    have g := event_gg hg hb s e h (show MeasurableSet B from
      measurableSet_le measurable_const measurable_subtype_coe)
    have u : ρ.toMeasure.real (upperRect (m+1) (recut k T)) =
        ρ.toMeasure.real {x | firstPanel m x ∈ C ∧ x (e,m) ∈ B} := by
      apply measureReal_congr
      filter_upwards [Measure.support_mem_ae] with x hx
      apply propext
      have a := star_join hg hb s hx e.isLt (recut k T)
        (fun i b => gate_mono k ((pivot_exists T p).choose_spec i b))
      change _ ↔ x ∈ upperRect m S ∧ _ at a
      rw [l] at a
      exact a
    have w (i : Fin m) (b : i ∈ Finset.univ.erase e) :
        ρ.toMeasure.real (steppedCut S e i (gate k (T e m)) |> upperRect m) =
        ρ.toMeasure.real {x | firstPanel m x ∈ C ∧ x (e,i.val) ∈ B} := by
      apply measureReal_congr
      filter_upwards [Measure.support_mem_ae] with x hx
      apply propext
      have a := step_rect s hx e.isLt i.isLt
        (fun v => (Finset.mem_erase.mp b).1 (Fin.ext v)) S (gate k (T e m))
      rw [l] at a
      exact a
    change _ = (ρ.toMeasure.real (upperRect m S) * (overlapMarginal ρ).real B +
      ∑ i ∈ Finset.univ.erase e, ρ.toMeasure.real (upperRect m (steppedCut S e i (gate k (T e m))))) / m
    rw [u,l,Finset.sum_congr rfl w,eq_div_iff (by positivity),mul_comm]
    exact g
  have y : upperRect (m+1) (recut k T) = Set.univ := Set.eq_univ_of_forall fun _ j b i f => by omega
  rw [y,probReal_univ]


theorem rounded_law (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (k m : ℕ) (T : GridCut) :
    ρ.toMeasure.real (upperRect m (recut k T)) =
    cascadeRead ((overlapMarginal ρ).map (rounded k)) m T := by
  induction m generalizing T with
  | zero =>
    have y : upperRect 0 (recut k T) = Set.univ := Set.eq_univ_of_forall fun _ j b => by omega
    rw [y,probReal_univ];rfl
  | succ m ih =>
    rw [rounded_update hg hb s]
    exact congrArg (fun g => cascadeStep ((overlapMarginal ρ).map (rounded k)) m g T) (funext ih)

theorem coarse_event (u : Edges m) (k : ℕ) :
    (fun x => edgeOf m (firstPanel m x)) ⁻¹' (coarse k ⁻¹' Set.Ici u) =
    upperRect m (recut k (gridOf u)) := by
  ext x
  change (∀ e, u e ≤ rounded k (edgeOf m (firstPanel m x) e)) ↔ _
  constructor
  · intro a j h i t
    rw [recut,gridOf,dif_pos (show i < j ∧ j < m from ⟨t,h⟩)]
    exact (gate_test k _ (x (i,j))).mp (a ⟨(⟨i,t.trans h⟩,⟨j,h⟩),t⟩)
  intro a e
  have r := a e.val.2 e.val.2.isLt e.val.1 e.property
  rw [recut,gridOf,dif_pos (show e.val.1.val < e.val.2.val ∧ e.val.2.val < m from
    ⟨e.property,e.val.2.isLt⟩)] at r
  exact (gate_test k _ _).mpr r

theorem rounded_hierarchy (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (k : ℕ) {ξ : Measure (Edges m)} (h : Hierarchy (overlapMarginal ρ) m ξ) :
    Hierarchy ((overlapMarginal ρ).map (rounded k)) m (ξ.map (coarse k)) := by
  rw [hierarchy_unique h (selected_hierarchy hg hb s m)]
  refine ⟨((Measure.isProbabilityMeasure_map_iff (coarse_meas k m).aemeasurable).2 inferInstance),fun u => ?_⟩
  rw [measureReal_def,Measure.map_apply (coarse_meas k m) isClosed_Ici.measurableSet,jointOverlaps,
    Measure.map_apply (show Measurable (fun x => edgeOf m (firstPanel m x)) from
      ((edge_cont m).comp (first_panel_cont m)).measurable)
      (coarse_meas k m isClosed_Ici.measurableSet),coarse_event]
  exact rounded_law hg hb s k m _

-- REPORTS
end SK
end
end
#check SK.rounded_update
#print axioms SK.rounded_update
#check SK.rounded_law
#print axioms SK.rounded_law
#check SK.coarse_event
#print axioms SK.coarse_event
#check SK.rounded_hierarchy
#print axioms SK.rounded_hierarchy
