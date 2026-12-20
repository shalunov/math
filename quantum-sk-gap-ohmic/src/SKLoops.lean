module
public import SKTrace

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}
abbrev Edge (n : ℕ) := Cube n → Cube n → ℝ

def edge (g : Sample n) (Γ β h : ℝ) (x y : Cube n) :=
  Real.exp (h * (-β * energy g x)) * free (β*Γ) h x y univ

def walk (E : Edge n) : (k : ℕ) → (Fin k → Cube n) → Cube n → Cube n → ℝ :=
  Nat.rec (motive := fun k => (Fin k → Cube n) → Cube n → Cube n → ℝ)
    (fun _ x y => if x = y then 1 else 0)
    (fun _ W z x y => E x (z 0) * W (Fin.tail z) (z 0) y)

def link (E : Edge n) (k : ℕ) (x y : Cube n) :=
  ∑ z, walk E k z x y

theorem link_succ (E : Edge n) (k : ℕ) (x y : Cube n) :
    link E (k+1) x y = ∑ u, E x u * link E k u y := by
  unfold link
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Cube n)).sum_comp,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  change walk E (k+1) (Fin.cons u z) x y = _
  simp only [walk, Fin.cons_zero,Fin.tail_cons]

theorem path_sum (g : Sample n) (Γ β h : ℝ) (k : ℕ) (x y : Cube n) :
    (step g Γ β h ^ k) x y = (link (edge g Γ β h) k x y : ℂ) := by
  induction k generalizing x with
  | zero => simp [link,walk,Matrix.one_apply,apply_ite]
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply,link_succ,Complex.ofReal_sum]
    apply sum_congr rfl
    intro u _
    rw [ih,Complex.ofReal_mul]
    rfl

theorem pair_nn {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (x y : Bool) :
    0 ≤ pair a h x y := by
  unfold pair
  split
  · positivity
  · have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_self ha) hh)
    linarith

theorem edge_nn (g : Sample n) {Γ β h : ℝ} (ha : 0 ≤ Γ) (hb : 0 ≤ β) (hh : 0 ≤ h)
    (x y : Cube n) : 0 ≤ edge g Γ β h x y :=
  mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => pair_nn (mul_nonneg hb ha) hh _ _)

theorem edge_pos (g : Sample n) (Γ β h : ℝ) (x : Cube n) : 0 < edge g Γ β h x x := by
  refine mul_pos (Real.exp_pos _) (prod_pos fun i _ => ?_)
  simp only [pair,↓reduceIte]
  positivity

theorem link_nn {E : Edge n} (u : ∀ x y, 0 ≤ E x y) (k : ℕ) (x y : Cube n) :
    0 ≤ link E k x y := by
  induction k generalizing x with
  | zero => simp [link,walk];split <;> simp
  | succ k ih => rw [link_succ];exact sum_nonneg fun i _ => mul_nonneg (u x i) (ih i)

theorem link_pos {E : Edge n} (u : ∀ x y, 0 ≤ E x y) (v : ∀ x, 0 < E x x)
    (k : ℕ) (x : Cube n) : 0 < link E k x x := by
  induction k with
  | zero => simp [link,walk]
  | succ k ih =>
    rw [link_succ]
    exact (mul_pos (v x) ih).trans_le (single_le_sum
      (f := fun i => E x i * link E k i x) (fun i _ =>
        mul_nonneg (u _ _) (link_nn u _ _ _)) (mem_univ x))

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

open Matrix
variable {n : ℕ}
def kernel (g : Sample n) (Γ β : ℝ) (k : ℕ) :=
  link (edge g Γ β (k : ℝ)⁻¹) k

def loop (g : Sample n) (Γ β t : ℝ) (k : ℕ) (p : Cube n × Cube n) :=
  kernel g Γ (β-t) k p.1 p.2 * kernel g Γ t k p.2 p.1

def mass (g : Sample n) (Γ β t : ℝ) (k : ℕ) := ∑ p, loop g Γ β t k p

def prob (g : Sample n) (Γ β t : ℝ) (k : ℕ) (p : Cube n × Cube n) :=
  loop g Γ β t k p / mass g Γ β t k

theorem loop_nn (g : Sample n) {Γ β t : ℝ} (ha : 0 ≤ Γ) (ht : 0 ≤ t) (hu : t ≤ β)
    (k : ℕ) (p : Cube n × Cube n) : 0 ≤ loop g Γ β t k p :=
  mul_nonneg (link_nn (edge_nn g ha (sub_nonneg.mpr hu) (by positivity)) _ _ _)
    (link_nn (edge_nn g ha ht (by positivity)) _ _ _)

theorem mass_pos (g : Sample n) {Γ β t : ℝ} (ha : 0 ≤ Γ) (ht : 0 ≤ t) (hu : t ≤ β)
    (k : ℕ) : 0 < mass g Γ β t k := by
  let x : Cube n := fun _ => true
  have h : 0 < loop g Γ β t k (x,x) :=
    mul_pos (link_pos (edge_nn g ha (sub_nonneg.mpr hu) (by positivity)) (edge_pos _ _ _ _) _ _)
      (link_pos (edge_nn g ha ht (by positivity)) (edge_pos _ _ _ _) _ _)
  exact h.trans_le (single_le_sum (f := loop g Γ β t k)
    (fun i _ => loop_nn g ha ht hu k i) (mem_univ (x,x)))

theorem probability (g : Sample n) {Γ β t : ℝ} (ha : 0 ≤ Γ) (ht : 0 ≤ t) (hu : t ≤ β)
    (k : ℕ) : (∀ p, 0 ≤ prob g Γ β t k p) ∧ ∑ p, prob g Γ β t k p = 1 := by
  have m := mass_pos g ha ht hu k
  refine ⟨fun p => div_nonneg (loop_nn g ha ht hu k p) m.le,?_⟩
  unfold prob
  rw [← sum_div]
  exact div_self m.ne'

theorem loop_trace (g : Sample n) (Γ β t : ℝ) (k : ℕ) :
    trace (slices g Γ (β-t) k * slices g Γ t k) = (mass g Γ β t k : ℂ) := by
  unfold mass
  rw [Fintype.sum_prod_type]
  simp only [trace,Matrix.diag_apply,Matrix.mul_apply,loop,kernel,slices,path_sum,
    Complex.ofReal_sum,Complex.ofReal_mul]

theorem site_identity (g : Sample n) (Γ β t : ℝ) (k : ℕ) (i : Fin n) :
    twoArc g Γ β t k i = ((∑ p, prob g Γ β t k p * (s p.1 i * s p.2 i) : ℝ) : ℂ) := by
  unfold twoArc
  rw [loop_trace,Fintype.sum_prod_type]
  simp only [trace,Matrix.diag_apply,Z,Matrix.mul_diagonal]
  rw [sum_div,Complex.ofReal_sum]
  apply sum_congr rfl
  intro x _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,
    slices,path_sum,prob,loop,kernel,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_div,sign_eq, sum_mul,sum_div]
  apply sum_congr rfl
  intro y _
  ring

theorem spin_identity (g : Sample n) (Γ β t : ℝ) (k : ℕ) :
    (∑ i, twoArc g Γ β t k i) / (n : ℂ) =
    ((∑ p, prob g Γ β t k p * overlap p.1 p.2 : ℝ) : ℂ) := by
  simp only [site_identity,← Complex.ofReal_sum,← Complex.ofReal_natCast,
    ← Complex.ofReal_div]
  congr 1
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro p _
  rw [← mul_sum,overlap,mul_div_assoc]

theorem loop_to_spectrum (hn : 0 < n) (g : Sample n) {Γ : ℝ} (hΓ : 0 < Γ) (β t : ℝ) :
    Tendsto (fun k => ((∑ p, prob g Γ β t k p * overlap p.1 p.2 : ℝ) : ℂ))
      atTop (𝓝 (∫ x, kms β t x ∂response g Γ β)) := by
  simp_rw [← spin_identity]
  exact sliced_response hn g hΓ β t

end SK
end
end

#check SK.link_succ
#print axioms SK.link_succ
#check SK.path_sum
#print axioms SK.path_sum
#check SK.pair_nn
#print axioms SK.pair_nn
#check SK.edge_nn
#print axioms SK.edge_nn
#check SK.edge_pos
#print axioms SK.edge_pos
#check SK.link_nn
#print axioms SK.link_nn
#check SK.link_pos
#print axioms SK.link_pos
#check SK.loop_nn
#print axioms SK.loop_nn
#check SK.mass_pos
#print axioms SK.mass_pos
#check SK.probability
#print axioms SK.probability
#check SK.loop_trace
#print axioms SK.loop_trace
#check SK.site_identity
#print axioms SK.site_identity
#check SK.spin_identity
#print axioms SK.spin_identity
#check SK.loop_to_spectrum
#print axioms SK.loop_to_spectrum
