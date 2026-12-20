module
public import SKTwinContrast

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

theorem across_value (r : ∀ i ∈ U, ∀ j ∈ V, pairRead x i j = q) :
    across x U V = U.card*(V.card*q) := by
  unfold across
  calc
    _ = ∑ _i ∈ U, ∑ _j ∈ V, q := Finset.sum_congr rfl fun i h =>
      Finset.sum_congr rfl fun j u => r i h j u
    _ = _ := by simp

theorem twin_distance (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (r : Twin x m U V c d q) (h : U.card = k) (g : V.card = k) (l : -1 ≤ q) (p : 0 < k) :
    k*(c-d)^2 ≤ 4 := by
  have f := across_cap r.cap (U:=U) (fun i a => (r.left i a).2.1) l
  have w := across_cap r.cap (U:=V) (fun j b => (r.right j b).2.1) l
  let z := (k:ℝ)*(d-c)
  have t := twin_contrast s hx U V z
  rw [across_value (q:=q) (fun i a j b => (r.between i a j b).2),
    across_value (x:=x) (U:={0}) (V:=U) (q:=c) (fun i a j b => by
      rw [Finset.mem_singleton.mp a];exact (r.left j b).2.2),
    across_value (x:=x) (U:={0}) (V:=V) (q:=d) (fun i a j b => by
      rw [Finset.mem_singleton.mp a];exact (r.right j b).2.2),
    Finset.card_singleton,h,g,Nat.cast_one] at t
  rw [h] at f
  rw [g] at w
  have u := mul_le_mul_of_nonneg_left
    (show pairRead x 0 0 ≤ 1 from (x (0,0)).property.2) (sq_nonneg z)
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by exact_mod_cast p)
  unfold z at *
  linarith

theorem largest_tie (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (r : capped x 3 (pairRead x 1 2)) :
    pairRead x 0 1 = pairRead x 0 2 := by
  by_contra h
  have u := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  obtain ⟨k,v⟩ := exists_nat_gt (4 / (pairRead x 0 1 - pairRead x 0 2)^2)
  obtain ⟨m,U,V,y,a,b,t,j⟩ := twin_groups hg hb s hx r k
  have f := twin_distance s a b t j (x (1,2)).property.1 (by omega)
  push_cast at f
  linarith [(div_lt_iff₀ u).mp v]

theorem largest_anchored (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (u : i ≠ j) (w : j ≠ k) (z : i ≠ k)
    (a : pairRead x i j ≤ pairRead x j k) (b : pairRead x i k ≤ pairRead x j k) :
    pairRead x i j = pairRead x i k := by
  obtain ⟨y,t,d,f,g⟩ := reorder_three s hx u w z
  rw [← d,← f]
  apply largest_tie hg hb s t
  have h₁ : pairRead y 0 1 ≤ pairRead y 1 2 := by rwa [d,g]
  have h₂ : pairRead y 0 2 ≤ pairRead y 1 2 := by rwa [f,g]
  intro i hi j hj h
  interval_cases i <;> interval_cases j <;> (first | exact False.elim (h rfl) | exact h₁ | exact h₂ | exact le_rfl | (rw [support_symmetry s t];assumption) | exact (support_symmetry s t _ _).le)

theorem selected_ultrametric (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (u : i ≠ j) (w : j ≠ k) (z : i ≠ k) :
    min (pairRead x i k) (pairRead x j k) ≤ pairRead x i j := by
  by_contra! h
  replace h := lt_min_iff.mp h
  rcases le_total (pairRead x i k) (pairRead x j k) with a|a
  · exact h.1.ne (largest_anchored hg hb s hx u w z h.2.le a)
  have f := largest_anchored hg hb s hx u.symm z w ((support_symmetry s hx j i).le.trans h.1.le) a
  exact h.2.ne ((support_symmetry s hx i j).trans f)

-- REPORTS
end SK
end
end
#check SK.across_value
#print axioms SK.across_value
#check SK.twin_distance
#print axioms SK.twin_distance
#check SK.largest_tie
#print axioms SK.largest_tie
#check SK.largest_anchored
#print axioms SK.largest_anchored
#check SK.selected_ultrametric
#print axioms SK.selected_ultrametric
