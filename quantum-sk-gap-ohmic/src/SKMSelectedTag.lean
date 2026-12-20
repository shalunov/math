module
public import SKMPinGG

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}

def markPin (ρ : ProbabilityMeasure ReplicaTape) (k l : ℕ) (r : ℕ → ℝ)
    (M A : BTable) (n : ℕ) :=
  mixKeys ρ k (fun c : Pattern (n+1) l => tagged c r M (lowerT A) (Fin.last n))

theorem tag_zero (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (k l : ℕ) (r : ℕ → ℝ)
    (u : niceCell M) (a : niceCell A) (z : ∀ y, A 0 y = 0) :
    markPin ρ k l r M A 0 = 0 := by
  rw [markPin,mixKeys,← integral_zero ReplicaTape ℝ (μ:=ρ.toMeasure)]
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with x hx
  rw [tag_advance hg hb s hx _ _ _ _ u a z]
  simp

theorem selected_tag (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (k l : ℕ) (r : ℕ → ℝ)
    (u : niceCell M) (a : niceCell A) (z : ∀ y, A 0 y = 0) (j : Fin m) :
    mixKeys ρ k (fun c : Pattern m l => tagged c r M (payT (slabMass (overlapMarginal ρ) k l) A) j) =
      markPin ρ k l r M A m := by
  let d := slabMass (overlapMarginal ρ) k l
  let f := fun i (c : Pattern m l) => tagged c r M (shareT A) i
  let g := fun i (c : Pattern m l) => tagged c r M (payT d A) i
  let b := fun i => (closeTo k l i).indicator (fun y => f i (keys k l m y))
  have w : markPin ρ k l r M A m = ∑ i : Fin m, ∫ x, b i x ∂ρ.toMeasure := by
    rw [← integral_finsetSum _ (fun i _ => (tame_int (shape_tame (keys_meas k)
      (f i))).indicator (close_meas k l i))]
    apply integral_congr_ae
    filter_upwards [Measure.support_mem_ae] with x hx
    exact tag_advance hg hb s hx _ _ _ _ u a z
  have h (i) : m * (∫ x, b i x ∂ρ.toMeasure) = mixKeys ρ k (g j) := by
    rw [show mixKeys ρ k (g j) = mixKeys ρ k (g i) from tag_exchange hg hb s k l u (pay_nice a d) r j i]
    simp only [g,tag_payment]
    exact weighted_join hg hb s k i (f i)
  apply mul_left_cancel₀ (show (m:ℝ) ≠ 0 from (Nat.cast_pos.mpr (Fin.pos j)).ne')
  rw [w,Finset.mul_sum]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem mark_expect_bound {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
    {f : P → ℝ} (h : ∀ᵐ x ∂μ, |f x| ≤ L) : |∫ x, f x ∂μ| ≤ L := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=L) ?_).trans_eq (by simp)
  simpa only [Real.norm_eq_abs] using h

theorem pin_bound (ρ : ProbabilityMeasure ReplicaTape) (k l n : ℕ) (r : ℕ → ℝ)
    (b : ∀ j y, 0 < j → |M j y| ≤ q^j) (a : ∀ j y, |A j y| ≤ L*q^j) :
    |markPin ρ k l r M A n| ≤ L*q^n := by
  unfold markPin mixKeys tagged
  apply mark_expect_bound
  filter_upwards with x
  apply mark_expect_bound
  filter_upwards with g
  exact pin_norm (keys k l (n+1) x) (M:=plug r M g) (D:=plug r (lowerT A) g) (q:=q) (L:=L) (fun _ _ h => b _ _ h) (fun _ _ _ => a _ _) (Fin.last n)

-- REPORTS
end SK
end
end
#check SK.tag_zero
#print axioms SK.tag_zero
#check SK.selected_tag
#print axioms SK.selected_tag
#check SK.mark_expect_bound
#print axioms SK.mark_expect_bound
#check SK.pin_bound
#print axioms SK.pin_bound
