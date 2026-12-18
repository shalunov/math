module

public import Paper3.Narrow
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {A : Spin n → Prop} {R : ℕ}
def incident (A : Spin n → Prop) (x : Spin n) (i : Fin n) := A x ∨ A (flip i x)
def down (A : Spin n → Prop) (x : Spin n) (i : Fin n) :=
  incident A x i ∧ x i ≠ root A x i

theorem one_step (x : Spin n) (i : Fin n) : d x (flip i x) = 1 := by
  have he : univ.filter (fun j => x j ≠ flip i x j) = {i} := by
    ext j
    by_cases h : j = i
    · subst j; simp [flip]
    simp [flip,h]
  rw [High.dist,he,card_singleton]

theorem flip_root (x : Spin n) (i : Fin n) (h : incident A x i) :
    root A (flip i x) = root A x := by
  rcases h with h|h
  · exact root_eq h (one_step x i).le
  exact (root_eq h (by rw [d_sym,one_step])).symm

theorem down_or (x : Spin n) (i : Fin n) (h : incident A x i) :
    down A x i ∨ down A (flip i x) i := by
  by_cases hh : x i = root A x i
  · right
    refine ⟨by simpa only [incident,flip_flip i x,or_comm] using h,?_⟩
    rw [flip_root x i h]
    simp [flip,hh]
  exact Or.inl ⟨h,hh⟩

theorem incident_shell (h : narrow A R) (x : Spin n) (i : Fin n) (he : incident A x i) :
    shell A x ≤ R := by
  rcases he with hx|hx
  · exact shell_bound h hx (by simp [d_self])
  exact shell_bound h hx (by rw [d_sym,one_step])

theorem down_degree (h : narrow A R) (x : Spin n) : #{i | down A x i} ≤ R := by
  by_cases he : ∃ i, down A x i
  · obtain ⟨i,hi⟩ := he
    apply le_trans _ (incident_shell h x i hi.1)
    rw [shell,d_sym,High.dist]
    exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.2⟩
  simp [show ∀ i, ¬down A x i from not_exists.mp he]

theorem switch (F : Spin n → Fin n → ℝ) :
    (∑ x, ∑ i, F (flip i x) i) = ∑ x, ∑ i, F x i := by
  rw [sum_comm,sum_comm (f:=F)]
  apply sum_congr rfl
  intro i _
  exact Fintype.sum_equiv (Equiv.ofBijective _ (flip_flip i).bijective) _ _ (fun _ => rfl)

def energy (u : Spin n → ℝ) := ∑ x, (u x)^2
theorem energy_nn (u : Spin n → ℝ) : 0 ≤ energy u := sum_nonneg fun _ _ => sq_nonneg _

theorem down_energy (h : narrow A R) (u : Spin n → ℝ) :
    ∑ x, ∑ i, (if down A x i then |u x| else 0)^2 ≤ R*energy u := by
  rw [energy,mul_sum]
  apply sum_le_sum
  intro x _
  simp only [ite_pow,sq_abs,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    ← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast down_degree h x) (sq_nonneg _)

theorem reverse_energy (v : Spin n → ℝ) :
    ∑ x, ∑ i, |v (flip i x)|^2 = n*energy v := by
  rw [switch (fun x _ => |v x|^2)]
  simp only [sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,energy]
end Paper3.Cut
