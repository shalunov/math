module
public import SKOriginal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

open Matrix Unitary
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mat I}
def weight (F : Frame A) (G : Frame B) (a b : I) :=
  ‖(star (G.U : Mat I) * (F.U : Mat I)) b a‖ ^ 2

theorem diag_cross (F : Frame A) (G : Frame B) (a : I) (v : I → ℝ) :
    F.entry (G.change (diagonal fun i => (v i : ℂ))) a a =
      ((∑ b, weight F G a b * v b : ℝ) : ℂ) := by
  let U := (F.U : Mat I)
  let V := (G.U : Mat I)
  let M := star V * U
  let D := diagonal fun i => (v i : ℂ)
  change (star U * (V * D * star V) * U) a a = _
  rw [show star U * (V * D * star V) * U = star M * D * M by
        unfold M; rw [star_mul,star_star]; simp only [Matrix.mul_assoc],
    Matrix.mul_apply,Complex.ofReal_sum]
  apply sum_congr rfl
  intro b _
  rw [Matrix.mul_diagonal,Matrix.star_apply,Complex.ofReal_mul,weight,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,Complex.star_def]
  change starRingEnd ℂ (M b a) * (v b : ℂ) * M b a =
    starRingEnd ℂ (M b a) * M b a * (v b : ℂ)
  ring

theorem total_row (F : Frame A) (G : Frame B) (a : I) :
    ∑ b, weight F G a b = 1 := by
  have h := diag_cross F G a (fun _ => 1)
  simp [Frame.entry] at h
  exact_mod_cast h.symm

theorem total_col (F : Frame A) (G : Frame B) (b : I) :
    ∑ a, weight F G a b = 1 := by
  rw [← total_row G F b]
  apply sum_congr rfl
  intro a _
  have h := Matrix.star_apply (star (G.U : Mat I) * (F.U : Mat I)) a b
  rw [star_mul,star_star] at h
  unfold weight
  rw [h,norm_star]

theorem entry_E (F : Frame A) (a : I) : F.entry A a a = (F.E a : ℂ) := by
  have h : F.change (diagonal fun i => (F.E i : ℂ)) = A := F.spec.symm
  have e := F.change.symm_apply_apply (diagonal fun i => (F.E i : ℂ))
  rw [h] at e
  rw [Frame.entry,e,diagonal_apply_eq]

theorem energy_cross (F : Frame A) (G : Frame B) (a : I) :
    (F.entry B a a).re = ∑ b, weight F G a b * G.E b := by
  have h := diag_cross F G a G.E
  rw [show G.change (diagonal fun i => (G.E i : ℂ)) = B from G.spec.symm] at h
  rw [h,Complex.ofReal_re]

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

open Matrix
variable {n : ℕ} {A : Mat (Cube n)}
theorem X_bound (F : Frame A) (a : Cube n) (i : Fin n) :
    (F.entry (X i) a a).re ≤ 1 := by
  have h : star (F.entry (X i)) * F.entry (X i) = 1 := by
    rw [Frame.entry,← map_star,X_star,← map_mul,X_sq,map_one]
  have e := congrArg (fun M : Mat (Cube n) => M a a) h
  simp only [Matrix.mul_apply,Matrix.star_apply,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,one_apply_eq,
    ← Complex.ofReal_sum] at e
  have q : ∑ b, ‖F.entry (X i) b a‖^2 = 1 := by exact_mod_cast e
  have l := (single_le_sum (f := fun b => ‖F.entry (X i) b a‖^2)
    (fun b _ => sq_nonneg _) (mem_univ a)).trans q.le
  exact (Complex.re_le_norm _).trans (by nlinarith)

theorem K_bound (F : Frame A) (a : Cube n) : (F.entry (K n) a a).re ≤ n := by
  rw [K,Frame.entry,map_sum,Matrix.sum_apply,Complex.re_sum]
  simpa [Frame.entry] using sum_le_sum (s := univ) (fun i _ => X_bound F a i)

theorem upper_energy (d : Cube n → ℝ) {Γ Λ : ℝ} (h : Γ ≤ Λ) (a : Cube n) :
    (∑ b, weight (basis d Λ) (basis d Γ) a b * (basis d Γ).E b) ≤
      (basis d Λ).E a + (Λ-Γ)*n := by
  let F := basis d Λ
  have e : ham d Γ = ham d Λ + ((Λ-Γ : ℝ) : ℂ) • K n := by
    rw [ham,ham,Complex.ofReal_sub,sub_smul]
    abel
  have t : F.entry (ham d Γ) a a =
      (F.E a : ℂ) + ((Λ-Γ : ℝ) : ℂ) * F.entry (K n) a a := by
    calc
      _ = F.entry (ham d Λ + ((Λ-Γ : ℝ) : ℂ) • K n) a a :=
        congrArg (fun M => F.entry M a a) e
      _ = _ := by
        rw [Frame.entry,map_add,map_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
        exact congrArg (· + ((Λ-Γ : ℝ) : ℂ) * F.entry (K n) a a) (entry_E F a)
  rw [← energy_cross,t,Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (K_bound F _) (sub_nonneg.mpr h))

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ} {I : Type} [Fintype I]
theorem exp_average (w y : I → ℝ) (hw : ∀ b, 0 ≤ w b) (hs : ∑ b, w b = 1)
    (x : ℝ) (h : x ≤ ∑ b, w b*y b) :
    Real.exp x ≤ ∑ b, w b * Real.exp (y b) := by
  calc
    _ ≤ Real.exp x * ((∑ b, w b * y b) - x + 1) :=
      le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)
    _ = ∑ b, w b * (Real.exp x * (y b - x + 1)) := by
      simp only [mul_add,mul_sub,← mul_assoc, sum_add_distrib,sum_sub_distrib,
        ← sum_mul,hs,one_mul]
      simp_rw [mul_right_comm (w _) (Real.exp x)]
      rw [← sum_mul]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_left _ (hw b)
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos x).le).trans ?_
      rw [← Real.exp_add,add_sub_cancel]

theorem variation (d : Cube n → ℝ) {Γ Λ β : ℝ} (h : Γ ≤ Λ) (hb : 0 ≤ β) :
    partition (basis d Λ) β ≤ Real.exp (β*((Λ-Γ)*n)) * partition (basis d Γ) β := by
  let F := basis d Λ
  let G := basis d Γ
  let c := (Λ-Γ)*n
  have av (a : Cube n) : Real.exp (-β * F.E a) ≤
      ∑ b, weight F G a b * Real.exp (β*c + -β * G.E b) := by
    apply exp_average (weight F G a) (fun b => β*c + -β * G.E b) (fun _ => sq_nonneg _) (total_row F G a)
    simp only [mul_add,sum_add_distrib,← sum_mul,total_row,one_mul]
    simp_rw [mul_left_comm (weight F G a _) (-β)]
    rw [← mul_sum]
    have t : (∑ b, weight F G a b * G.E b) ≤ F.E a + c := upper_energy d h a
    linarith [mul_le_mul_of_nonneg_left t hb]
  apply (sum_le_sum (s := univ) (fun a _ => av a)).trans
  rw [sum_comm,partition,mul_sum]
  apply sum_le_sum
  intro b _
  rw [← sum_mul,total_col,one_mul,Real.exp_add]

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mat I}
theorem mixed_expansion (F : Frame A) (G : Frame B) (s t : ℝ) :
    trace (energyExp A (-(s:ℂ)) * energyExp B (-(t:ℂ))) =
      ((∑ a, ∑ b, weight F G a b *
        Real.exp (-s * F.E a + -t * G.E b) : ℝ) : ℂ) := by
  let p := fun a => Real.exp (-s * F.E a)
  let q := fun b => Real.exp (-t * G.E b)
  have hx : energyExp A (-(s:ℂ)) = density F p := by
    rw [exp_diag F,Frame.fc,density]
    simp only [p,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  have hy : energyExp B (-(t:ℂ)) = G.change (diagonal fun i => (q i : ℂ)) := by
    rw [exp_diag G,Frame.fc]
    simp only [q,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [hx,hy,← Micro.expect,expect_diag,Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  rw [diag_cross,← Complex.ofReal_mul,mul_sum]
  apply congrArg Complex.ofReal
  apply sum_congr rfl
  intro b _
  rw [Real.exp_add]
  exact mul_left_comm _ _ _

theorem two_point_convex (x y p : ℝ) (l : 0 ≤ p) (u : p ≤ 1) :
    Real.exp ((1-p)*x+p*y) ≤ (1-p)*Real.exp x + p*Real.exp y := by
  simpa [add_comm] using exp_average (I := Bool) (fun b => if b then p else 1-p)
    (fun b => if b then y else x)
    (by intro b;split <;> linarith) (by simp) ((1-p)*x+p*y) (by simp [add_comm])

theorem slice_convex (x y β t D : ℝ) (hb : 0 < β) (ht : 0 ≤ t) (hu : t ≤ β) :
    Real.exp (-(β-t)*x + -t*y) ≤
      (1-t/β)*(Real.exp (t*D) * Real.exp (-β*x)) +
      (t/β)*(Real.exp (-(β-t)*D) * Real.exp (-β*y)) := by
  rw [← Real.exp_add,← Real.exp_add,show -(β-t)*x + -t*y =
    (1-t/β)*(t*D + -β*x)+(t/β)*(-(β-t)*D + -β*y) by field_simp;ring]
  exact two_point_convex _ _ _ (div_nonneg ht hb.le) ((div_le_one hb).mpr hu)

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

open Matrix
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {A B : Mat I}
theorem marginals (F : Frame A) (G : Frame B) (x y : I → ℝ) :
    (∑ a, ∑ b, weight F G a b * (x a + y b)) = (∑ a, x a) + ∑ b, y b := by
  simp only [mul_add, sum_add_distrib,← sum_mul,total_row,one_mul]
  congr 1
  rw [sum_comm]
  simp only [← sum_mul,total_col,one_mul]

theorem trace_comparison (F : Frame A) (G : Frame B)
    {β t D : ℝ} (hb : 0 < β) (ht : 0 ≤ t) (hu : t ≤ β)
    (bound : partition G β ≤ Real.exp (β*D) * partition F β) :
    (trace (energyExp A (-((β-t:ℝ):ℂ)) * energyExp B (-(t:ℂ)))).re ≤
      Real.exp (t*D) * partition F β := by
  rw [mixed_expansion F G,Complex.ofReal_re]
  refine le_trans (sum_le_sum (fun a _ => sum_le_sum (fun b _ =>
    mul_le_mul_of_nonneg_left (slice_convex (F.E a) (G.E b) β t D hb ht hu)
      (show 0 ≤ weight F G a b from sq_nonneg _)))) ?_
  rw [marginals F G (fun a => (1-t/β)*(Real.exp (t*D) * Real.exp (-β*F.E a)))
    (fun b => (t/β)*(Real.exp (-(β-t)*D) * Real.exp (-β*G.E b)))]
  simp only [← mul_sum]
  have l := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
    (Real.exp_pos (-(β-t)*D)).le) (div_nonneg ht hb.le)
  apply le_trans (add_le_add le_rfl l)
  rw [← mul_assoc (Real.exp (-(β-t)*D)),← Real.exp_add,show -(β-t)*D+β*D=t*D by ring]
  unfold partition
  exact le_of_eq (by ring)

theorem activity (d : Cube n → ℝ) {Γ β t u : ℝ}
    (hΓ : 0 ≤ Γ) (hb : 0 < β) (ht : 0 ≤ t) (hu : t ≤ β) (hv : 0 ≤ u) :
    (trace (energyExp (ham d Γ) (-((β-t:ℝ):ℂ)) *
      energyExp (ham d (Γ * Real.exp u)) (-(t:ℂ)))).re / partition (basis d Γ) β ≤
      Real.exp (n*Γ*t*(Real.exp u - 1)) := by
  have h := le_mul_of_one_le_right hΓ (Real.one_le_exp hv)
  have z := trace_comparison (basis d Γ) (basis d (Γ*Real.exp u)) hb ht hu (variation d h hb.le)
  rw [show (n:ℝ)*Γ*t*(Real.exp u-1) = t*((Γ*Real.exp u-Γ)*n) by ring]
  exact (div_le_iff₀ (partition_pos _ _)).mpr z

end SK
end
end

#check SK.diag_cross
#print axioms SK.diag_cross
#check SK.total_row
#print axioms SK.total_row
#check SK.total_col
#print axioms SK.total_col
#check SK.entry_E
#print axioms SK.entry_E
#check SK.energy_cross
#print axioms SK.energy_cross
#check SK.X_bound
#print axioms SK.X_bound
#check SK.K_bound
#print axioms SK.K_bound
#check SK.upper_energy
#print axioms SK.upper_energy
#check SK.exp_average
#print axioms SK.exp_average
#check SK.variation
#print axioms SK.variation
#check SK.mixed_expansion
#print axioms SK.mixed_expansion
#check SK.two_point_convex
#print axioms SK.two_point_convex
#check SK.slice_convex
#print axioms SK.slice_convex
#check SK.marginals
#print axioms SK.marginals
#check SK.trace_comparison
#print axioms SK.trace_comparison
#check SK.activity
#print axioms SK.activity
