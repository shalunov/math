module
public import SKSupportLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

def capped (x : ReplicaTape) (m : ℕ) (q : ℝ) :=
  ∀ i, i < m → ∀ j, j < m → i ≠ j → pairRead x i j ≤ q

theorem copy_capped (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (l : e < m) (h : 1 < m) (r : capped x m q) :
    ∃ y ∈ ρ.toMeasure.support, capped y (m+1) q ∧
      (∀ i, i < m → ∀ j, j < m → pairRead y i j = pairRead x i j) ∧
      (∀ i, i < m → i ≠ e → pairRead y i m = pairRead x i e) := by
  obtain ⟨y,hy,t,u,b,_⟩ := support_clone hg hb s hx l h
    (fun j d g => r e l j d g.symm)
  have v (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) : pairRead y i j = pairRead x i j :=
    congrArg (fun p : ReplicaPanel m => (p (⟨i,hi⟩,⟨j,hj⟩)).val) t
  have w (i : ℕ) (hi : i < m) (g : i ≠ e) : pairRead y i m = pairRead x i e := by
    have f : pairRead y (Equiv.swap e m i) (Equiv.swap e m e) = pairRead x i e :=
      congrArg (fun p : ReplicaPanel m => (p (⟨i,hi⟩,⟨e,l⟩)).val) u
    rwa [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne g hi.ne] at f
  have z (i : ℕ) (hi : i < m) : pairRead y i m ≤ q := by
    by_cases g : i = e
    · exact g.symm ▸ b
    rw [w i hi g]
    exact r i hi e l g
  refine ⟨y,hy,?_,v,w⟩
  intro i a j c d
  by_cases f : i = m
  · subst i;rw [support_symmetry s hy];exact z j (by omega)
  by_cases g : j = m
  · subst j;exact z i (by omega)
  rw [v i (by omega) j (by omega)]
  exact r _ (by omega) _ (by omega) d

theorem panel_on_support (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) {f : Fin m → ℕ} (hf : Function.Injective f) :
    ∃ y ∈ ρ.toMeasure.support, firstPanel m y = subPanel f x := by
  let S := firstPanel m '' ρ.toMeasure.support
  have r : IsClosed S := (Measure.isClosed_support.isCompact.image (first_panel_cont m)).isClosed
  have h : ρ.toMeasure (firstPanel m ⁻¹' Sᶜ) = 0 :=
    measure_mono_null (fun z p g => p ⟨z,g,rfl⟩) Measure.measure_compl_support
  have g := congrArg (fun μ : Measure (ReplicaPanel m) => μ Sᶜ) (panel_exchange s _ hf)
  change (ρ.toMeasure.map _) Sᶜ = (ρ.toMeasure.map _) Sᶜ at g
  rw [Measure.map_apply (sub_panel_cont _).measurable r.measurableSet.compl,
    Measure.map_apply (first_panel_cont _).measurable r.measurableSet.compl,h] at g
  exact Measure.support_subset_of_isClosed (r.preimage (sub_panel_cont f)) g hx

theorem reorder_three (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (u : i ≠ j) (w : j ≠ k) (z : i ≠ k) :
    ∃ y ∈ ρ.toMeasure.support, pairRead y 0 1 = pairRead x i j ∧
      pairRead y 0 2 = pairRead x i k ∧ pairRead y 1 2 = pairRead x j k := by
  have h : Function.Injective (![i,j,k] : Fin 3 → ℕ) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [u,w,z,Ne.symm u,Ne.symm w,Ne.symm z]
  obtain ⟨y,t,r⟩ := panel_on_support s hx h
  exact ⟨y,t,congrArg (fun p : ReplicaPanel 3 => (p (0,1)).val) r,
    congrArg (fun p : ReplicaPanel 3 => (p (0,2)).val) r,
    congrArg (fun p : ReplicaPanel 3 => (p (1,2)).val) r⟩

-- REPORTS
end SK
end
end
#check SK.copy_capped
#print axioms SK.copy_capped
#check SK.panel_on_support
#print axioms SK.panel_on_support
#check SK.reorder_three
#print axioms SK.reorder_three
