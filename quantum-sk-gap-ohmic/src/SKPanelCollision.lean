module
public import SKIsolationGrowth

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}

theorem panel_collision (ρ : ProbabilityMeasure ReplicaTape) (U : Finset ℕ)
    (P : ℕ → Set ReplicaTape) (a : ∀ i ∈ U, MeasurableSet (P i))
    (h : 1 < ∑ i ∈ U, ρ.toMeasure.real (P i)) :
    ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ 0 < ρ.toMeasure.real (P i ∩ P j) := by
  by_contra! b
  suffices g : ∀ V : Finset ℕ, V ⊆ U →
      ρ.toMeasure.real (⋃ i ∈ V, P i) = ∑ i ∈ V, ρ.toMeasure.real (P i) by
    rw [← g U (Finset.Subset.refl _)] at h
    exact h.not_ge ((measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  intro V
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    intro l
    have g : V ⊆ U := fun j hj => l (Finset.mem_insert_of_mem hj)
    have t : ρ.toMeasure.real ((⋃ j ∈ V, P j) ∩ P i) ≤ 0 := by
      have u : (⋃ j ∈ V, P j) ∩ P i ⊆ ⋃ j ∈ V, P j ∩ P i := by
        intro x hx
        obtain ⟨j,d,e⟩ := Set.mem_iUnion₂.mp hx.1
        exact Set.mem_iUnion₂.mpr ⟨j,d,e,hx.2⟩
      exact (measureReal_mono u (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le V
        (fun j => P j ∩ P i)).trans (Finset.sum_nonpos fun j hj => b j (g hj) i
          (l (Finset.mem_insert_self ..)) (fun y => hi (y ▸ hj))))
    have q := measureReal_union_add_inter (μ:=ρ.toMeasure) (s:=(⋃ j ∈ V, P j)) (a i (l (Finset.mem_insert_self ..))) (measure_ne_top _ _) (measure_ne_top _ _)
    rw [le_antisymm t measureReal_nonneg,add_zero,ih g] at q
    rw [Finset.sum_insert hi,Finset.set_biUnion_insert,Set.union_comm,q,add_comm]

theorem many_copies (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (a : Seen m A) (u : 0 < ρ.toMeasure.real A) (l : e < m) (h : 1 < m) (b : MeasurableSet B)
    (r : ∀ x ∈ A, ∀ j, j < m → j ≠ e → x (e,j) ∈ B) :
    ∃ n, m ≤ n ∧ 1 < ((n:ℝ)-m)*ρ.toMeasure.real (guardRow A e n B) := by
  let g := fun n => ρ.toMeasure.real (guardRow A e n B)
  obtain ⟨j,d,y⟩ : ∃ j, j < m ∧ j ≠ e := by
    by_cases c : e = 0
    · exact ⟨1,h,by omega⟩
    exact ⟨0,by omega,by omega⟩
  have p : 0 < (overlapMarginal ρ).real B := by
    rw [← edge_marginal s y.symm b]
    exact u.trans_le (measureReal_mono (fun x z => r x z j d y) (measure_ne_top _ _))
  have z : 0 < g m := by unfold g;rwa [guard_start r]
  have w : Antitone g := fun _ _ f => measureReal_mono
    (fun _ t => ⟨t.1,fun k v => t.2 k (v.trans_le f)⟩) (measure_ne_top _ _)
  obtain ⟨n,f,v⟩ := isolation_diverges h p z (fun _ => measureReal_nonneg) w
    (fun i t => guard_rec hg hb s (lt_of_lt_of_le l t) (guard_view l a b r t) b) (m+1)
  have t : g n ≤ 1 := (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  have y : 0 ≤ g n := measureReal_nonneg
  refine ⟨n,f,?_⟩
  change 1 < ((n:ℝ)-m)*g n
  nlinarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg m)]

-- REPORTS
end SK
end
end
#check SK.panel_collision
#print axioms SK.panel_collision
#check SK.many_copies
#print axioms SK.many_copies
