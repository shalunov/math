module
public import SKPredictiveLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

def rowClass (e : Fin m) (B : Set ↥Band) (x : ReplicaPanel m) :=
  (Finset.univ.erase e).filter fun i => x (e,i) ∈ B

def joins (m : ℕ) (A : Set (ReplicaPanel m)) (e : Fin m) (B : Set ↥Band) :=
  {x : ReplicaTape | firstPanel m x ∈ A ∧ x (e,m) ∈ B}

theorem row_count (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (e : Fin m) {A : Set (ReplicaPanel m)} (a : MeasurableSet A)
    {B : Set ↥Band} (b : MeasurableSet B)
    (r : ∀ x ∈ A, (rowClass e B x).card = k) :
    m * ρ.toMeasure.real (joins m A e B) =
      ((overlapMarginal ρ).real B + k) * ρ.toMeasure.real (firstPanel m ⁻¹' A) := by
  rw [joins,event_gg hg hb s e a b,add_mul,mul_comm _ ((overlapMarginal ρ).real B)]
  congr 1
  let f := fun i : Fin m => {x : ReplicaTape | firstPanel m x ∈ A ∧ x (e,i.val) ∈ B}
  let g := firstPanel m ⁻¹' A
  have t (i : Fin m) : MeasurableSet (f i) :=
    ((first_panel_cont m).measurable a).inter (measurable_pi_apply (e.val,i.val) b)
  have y : MeasurableSet g := (first_panel_cont m).measurable a
  have u (x : ReplicaTape) : (∑ i ∈ Finset.univ.erase e, (f i).indicator (fun _ => (1:ℝ)) x) =
      k * g.indicator (fun _ => (1:ℝ)) x := by
    by_cases h : firstPanel m x ∈ A
    · rw [Set.indicator_of_mem (show x ∈ g from h),mul_one]
      have l (i : Fin m) : (f i).indicator (fun _ => (1:ℝ)) x =
          if firstPanel m x (e,i) ∈ B then (1:ℝ) else 0 := by
        by_cases q : firstPanel m x (e,i) ∈ B
        · exact (Set.indicator_of_mem (show x ∈ f i from ⟨h,q⟩) _).trans (if_pos q).symm
        exact (Set.indicator_of_notMem (show x ∉ f i from fun w => q w.2) _).trans (if_neg q).symm
      simp_rw [l]
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact congrArg Nat.cast (r _ h)
    simp [g,f,Set.indicator,h]
  calc
    _ = ∫ x, (∑ i ∈ Finset.univ.erase e, (f i).indicator (fun _ => (1:ℝ)) x) ∂ρ.toMeasure := by
      rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator (t i)]
      simp_rw [integral_indicator (t _),setIntegral_const,smul_eq_mul,mul_one]
      rfl
    _ = _ := by simp_rw [u,integral_const_mul,integral_indicator y,setIntegral_const,smul_eq_mul,mul_one];rfl

theorem cluster_weight (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (e : Fin m) {A : Set (ReplicaPanel m)} (a : MeasurableSet A)
    (t : ℝ) (r : ∀ x ∈ A, (rowClass e {z | t ≤ z.val} x).card + 1 = k) :
    m * ρ.toMeasure.real (joins m A e {z | t ≤ z.val}) =
      (k - (overlapMarginal ρ).real {z | z.val < t}) * ρ.toMeasure.real (firstPanel m ⁻¹' A) := by
  by_cases h : A.Nonempty
  · obtain ⟨x,hx⟩ := h
    rw [← r x hx,row_count hg hb s e a (measurableSet_le measurable_const measurable_subtype_coe)
      (k:=(rowClass e {z | t ≤ z.val} x).card) (fun y hy => Nat.succ.inj ((r y hy).trans (r x hx).symm))]
    have b : {z : ↥Band | t ≤ z.val} = {z : ↥Band | z.val < t}ᶜ := by ext;simp
    rw [b,probReal_compl_eq_one_sub (measurableSet_lt measurable_subtype_coe measurable_const)]
    push_cast
    ring
  simp [Set.not_nonempty_iff_eq_empty.mp h,joins]

-- REPORTS
end SK
end
end
#check SK.row_count
#print axioms SK.row_count
#check SK.cluster_weight
#print axioms SK.cluster_weight
