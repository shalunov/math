module
public import SKCascadeCut

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

theorem pivot_exists (T : GridCut) (p : 0 < m) :
    ∃ e : Fin m, ∀ i, i < m → T i m ≤ T e m := by
  obtain ⟨e,_,r⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun i => T i.val m) ⟨⟨0,p⟩,Finset.mem_univ _⟩
  exact ⟨e,fun i h => r ⟨i,h⟩ (Finset.mem_univ _)⟩

def cascadeStep (α : Measure ↥Band) (m : ℕ) (old : GridCut → ℝ) (T : GridCut) : ℝ :=
  if p : 0 < m then
    let e := (pivot_exists T p).choose
    let S := starCut T e (fun j => T j m)
    (old S * α.real {z | T e m ≤ z.val} +
      ∑ i ∈ Finset.univ.erase e, old (steppedCut S e i (T e m))) / m
  else 1

def cascadeRead (α : Measure ↥Band) : ℕ → GridCut → ℝ :=
  Nat.rec (motive:=fun _ => GridCut → ℝ) (fun _ => 1) (cascadeStep α)

theorem cascade_update (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (m : ℕ) (T : GridCut) :
    ρ.toMeasure.real (upperRect (m+1) T) =
    cascadeStep (overlapMarginal ρ) m (fun S => ρ.toMeasure.real (upperRect m S)) T := by
  unfold cascadeStep
  split_ifs with p
  · let e := (pivot_exists T p).choose
    let S := starCut T e (fun j => T j m)
    let B : Set ↥Band := {z | T e m ≤ z.val}
    obtain ⟨C,h,l⟩ := rect_view S m
    have g := event_gg hg hb s e h (show MeasurableSet B from
      measurableSet_le measurable_const measurable_subtype_coe)
    have u : ρ.toMeasure.real (upperRect (m+1) T) =
        ρ.toMeasure.real {x | firstPanel m x ∈ C ∧ x (e,m) ∈ B} := by
      apply measureReal_congr
      filter_upwards [Measure.support_mem_ae] with x hx
      apply propext
      have a := star_join hg hb s hx e.isLt T (pivot_exists T p).choose_spec
      change _ ↔ x ∈ upperRect m S ∧ _ at a
      rw [l] at a
      exact a
    have w (i : Fin m) (b : i ∈ Finset.univ.erase e) :
        ρ.toMeasure.real (steppedCut S e i (T e m) |> upperRect m) =
        ρ.toMeasure.real {x | firstPanel m x ∈ C ∧ x (e,i.val) ∈ B} := by
      apply measureReal_congr
      filter_upwards [Measure.support_mem_ae] with x hx
      apply propext
      have a := step_rect s hx e.isLt i.isLt
        (fun v => (Finset.mem_erase.mp b).1 (Fin.ext v)) S (T e m)
      rw [l] at a
      exact a
    change _ = (ρ.toMeasure.real (upperRect m S) * (overlapMarginal ρ).real B +
      ∑ i ∈ Finset.univ.erase e, ρ.toMeasure.real (upperRect m (steppedCut S e i (T e m)))) / m
    rw [u,l,Finset.sum_congr rfl w,eq_div_iff (by positivity),mul_comm]
    exact g
  have y : upperRect (m+1) T = Set.univ := Set.eq_univ_of_forall fun _ j b i f => by omega
  rw [y,probReal_univ]

theorem hierarchy_law (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (m : ℕ) (T : GridCut) :
    ρ.toMeasure.real (upperRect m T) = cascadeRead (overlapMarginal ρ) m T := by
  induction m generalizing T with
  | zero =>
    have y : upperRect 0 T = Set.univ := Set.eq_univ_of_forall fun _ j b => by omega
    rw [y,probReal_univ];rfl
  | succ m ih =>
    rw [cascade_update hg hb s]
    exact congrArg (fun g => cascadeStep (overlapMarginal ρ) m g T) (funext ih)

-- REPORTS
end SK
end
end
#check SK.pivot_exists
#print axioms SK.pivot_exists
#check SK.cascade_update
#print axioms SK.cascade_update
#check SK.hierarchy_law
#print axioms SK.hierarchy_law
