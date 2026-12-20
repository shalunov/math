module
public import SKPanelCollision

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}

theorem seen_same (a : Seen m A) {x y : ReplicaTape}
    (h : ∀ i, i < m → ∀ j, j < m → x (i,j) = y (i,j)) (u : x ∈ A) : y ∈ A := by
  obtain ⟨S,_,rfl⟩ := a
  have l : firstPanel m x = firstPanel m y := funext fun t => h t.1 t.1.isLt t.2 t.2.isLt
  exact (Set.mem_preimage.mpr (l ▸ (show firstPanel m x ∈ S from u) : firstPanel m y ∈ S))

def duplicate (A : Set ReplicaTape) (e m : ℕ) (B : Set ↥Band) :=
  A ∩ shiftTape (Equiv.swap e m) ⁻¹' A ∩ {x : ReplicaTape | x (e,m) ∈ B} ∩ {x | x (m,e) ∈ B}

theorem dup_view (a : Seen m A) (l : e < m) (b : MeasurableSet B) :
    Seen (m+1) (duplicate A e m B) :=
  seen_inter (seen_inter (seen_inter (seen_more a (by omega))
    (seen_swap a (by omega) (by omega) (by omega))) (seen_pair (by omega) (by omega) b))
      (seen_pair (by omega) (by omega) b)

theorem duplicate_positive (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (a : Seen m A) (u : 0 < ρ.toMeasure.real A) (l : e < m) (h : 1 < m) (b : MeasurableSet B)
    (r : ∀ x ∈ A, ∀ j, j < m → j ≠ e → x (e,j) ∈ B) :
    0 < ρ.toMeasure.real (duplicate A e m B) := by
  obtain ⟨n,t,k⟩ := many_copies hg hb s a u l h b r
  let P := fun i => shiftTape (Equiv.swap e i) ⁻¹' guardRow A e n B
  have v := guard_view l a b r t
  have w : 1 < ∑ i ∈ Finset.Ico m n, ρ.toMeasure.real (P i) := by
    have y (i : ℕ) : ρ.toMeasure.real (P i) = ρ.toMeasure.real (guardRow A e n B) :=
      seen_exchange s v (Equiv.swap e i).injective
    simp_rw [y]
    rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub t]
    exact k
  obtain ⟨i,hi,j,hj,ne,p⟩ := panel_collision ρ _ P (fun i hi =>
    seen_meas (seen_swap v (l.trans_le t) (Finset.mem_Ico.mp hi).2 le_rfl)) w
  obtain ⟨fi,gi⟩ := Finset.mem_Ico.mp hi
  obtain ⟨fj,gj⟩ := Finset.mem_Ico.mp hj
  let f := (Equiv.swap e i) ∘ (Equiv.swap m j)
  have x : f m = j := by
    unfold f
    rw [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have z (k : ℕ) (q : k < m) : f k = Equiv.swap e i k := by
    rw [show f k = Equiv.swap e i (Equiv.swap m j k) by rfl,
      Equiv.swap_apply_of_ne_of_ne (show k ≠ m by omega) (show k ≠ j by omega)]
  have y (k : ℕ) (q : k < m) : f (Equiv.swap e m k) = Equiv.swap e j k := by
    by_cases d : k = e
    · subst k;rw [Equiv.swap_apply_left,x,Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne d (by omega),z k q,Equiv.swap_apply_of_ne_of_ne d (by omega),
      Equiv.swap_apply_of_ne_of_ne d (by omega)]
  rw [← seen_exchange s (dup_view a l b) (show Function.Injective f from
    (Equiv.swap e i).injective.comp (Equiv.swap m j).injective)]
  refine p.trans_le (measureReal_mono ?_ (measure_ne_top _ _))
  intro c d
  obtain ⟨⟨u₁,g₁⟩,⟨u₂,g₂⟩⟩ := d
  refine ⟨⟨⟨seen_same a ?_ u₁,seen_same a ?_ u₂⟩,?_⟩,?_⟩
  · intro k q o o'
    simp only [shiftTape,z _ q,z _ o']
  · intro k q o o'
    simp only [shiftTape,y _ q,y _ o']
  · have t := g₁ j gj (by omega)
    change c (f e,f m) ∈ B
    simp only [shiftTape,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne
      (show j ≠ e by omega) ne.symm] at t
    rwa [z e l,Equiv.swap_apply_left,x]
  have t := g₂ i gi (by omega)
  change c (f m,f e) ∈ B
  simp only [shiftTape,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne
    (show i ≠ e by omega) ne] at t
  rwa [z e l,Equiv.swap_apply_left,x]

-- REPORTS
end SK
end
end
#check SK.seen_same
#print axioms SK.seen_same
#check SK.dup_view
#print axioms SK.dup_view
#check SK.duplicate_positive
#print axioms SK.duplicate_positive
