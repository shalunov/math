module
public import SKUltrametric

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

theorem capped_extend (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (u : i ≠ j) (h : 2 ≤ m) :
    ∃ y ∈ ρ.toMeasure.support, capped y m (pairRead x i j) := by
  induction m,h using Nat.le_induction with
  | base =>
    have l : Function.Injective (![i,j] : Fin 2 → ℕ) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [u,Ne.symm u]
    obtain ⟨y,t,r⟩ := panel_on_support s hx l
    have g : pairRead y 0 1 = pairRead x i j :=
      congrArg (fun p : ReplicaPanel 2 => (p (0,1)).val) r
    refine ⟨y,t,?_⟩
    intro i hi j hj d
    interval_cases i <;> interval_cases j <;>
      (first | exact False.elim (d rfl) | exact g.le | exact (support_symmetry s t 1 0).le.trans g.le)
  | succ m h ih =>
    obtain ⟨y,t,r⟩ := ih
    obtain ⟨z,p,l,_⟩ := copy_capped hg hb s t (e:=0) (by omega) (by omega) r
    exact ⟨z,p,l⟩

theorem selected_nonnegative (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (u : i ≠ j) : 0 ≤ pairRead x i j := by
  by_contra! b
  obtain ⟨k,t⟩ := exists_nat_gt (2 / -pairRead x i j)
  obtain ⟨y,p,l⟩ := capped_extend hg hb s hx u (m:=k+2) (by omega)
  have z := twin_contrast s p (Finset.range (k+2)) ∅ 0
  have h := across_cap (U:=Finset.range (k+2)) l (fun _ h => Finset.mem_range.mp h)
    (x (i,j)).property.1
  have v : 0 ≤ across y (Finset.range (k+2)) (Finset.range (k+2)) := by
    simpa [across] using z
  rw [Finset.card_range] at h
  have w : 0 ≤ (↑(k+2:ℕ):ℝ)*pairRead x i j + 2 :=
    nonneg_of_mul_nonneg_right (v.trans h) (by positivity)
  push_cast at w
  linarith [(div_lt_iff₀ (neg_pos.mpr b)).mp t]

theorem marginal_positive (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ) :
    ∀ᵐ z ∂overlapMarginal ρ, 0 ≤ z.val := by
  refine ae_map_iff (show Measurable (fun x : ReplicaTape => x (0,1)) from
    measurable_pi_apply _).aemeasurable (measurableSet_le measurable_const measurable_subtype_coe) |>.mpr ?_
  filter_upwards [Measure.support_mem_ae] with x h
  exact selected_nonnegative hg hb s h (show (0:ℕ) ≠ 1 by decide)

-- REPORTS
end SK
end
end
#check SK.capped_extend
#print axioms SK.capped_extend
#check SK.selected_nonnegative
#print axioms SK.selected_nonnegative
#check SK.marginal_positive
#print axioms SK.marginal_positive
