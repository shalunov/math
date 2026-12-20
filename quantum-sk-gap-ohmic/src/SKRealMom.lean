module
public import SKStages

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Complex
def realMom (Γ β x : ℝ) (n : ℕ) (alt : Bool) (r s t : ℝ) : Moments := fun a b c =>
  mean2 fun i j : Fin n => siteCurve Γ β x i (if alt then j else i) (if alt then i else j) j r s t a b c

theorem real_origin (Γ β x : ℝ) (n : ℕ) (alt : Bool) :
    realMom Γ β x n alt 0 0 0 = mom Γ β n alt := by
  funext a b c
  simp only [realMom,mom,siteCurve,rot_zero]

theorem mean_deriv {u : ℝ} {F : ℝ → Fin n → Fin n → ℂ} {G : Fin n → Fin n → ℂ}
    (h : ∀ i j, HasDerivAt (fun v => F v i j) (G i j) u) :
    HasDerivAt (fun v => mean2 (F v)) (mean2 G) u :=
  ((HasDerivAt.fun_sum (u := univ) (fun i _ => HasDerivAt.fun_sum (u := univ)
    (fun j _ => h i j))).const_mul (n:ℂ)⁻¹).const_mul (n:ℂ)⁻¹

theorem two_card_le (i j : Fin n) : ({i,j} : Finset (Fin n)).card ≤ 2 :=
  (card_insert_le i {j}).trans (by simp)

variable {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) (x : ℝ) (n : ℕ) (alt : Bool)
include hg hb

theorem realA (u : ℝ) (a b c : ℕ) :
    HasDerivAt (fun v => realMom Γ β x n alt v v v a b c)
      (I*x*(realMom Γ β x n alt u u u (a+1) b c +
        realMom Γ β x n alt u u u a (b+1) c +
        realMom Γ β x n alt u u u a b (c+1))) u := by
  simp only [realMom,mean_add,←mean_mul]
  exact mean_deriv (fun i j => siteA x i _ _ j (by split <;> simp) (by split <;> simp) hg hb u a b c)

theorem capA (u : ℝ) (a b c : ℕ) {N : ℕ} (hn : admissible Γ β N n) (he : a+b+c = N) :
    ‖realMom Γ β x n alt u u u a b c‖ ≤ 3*scaleK Γ β N := by
  apply mean_uniform hn.1
  intro i j
  rw [stageA x i _ _ j (by split <;> simp) (by split <;> simp)]
  exact evolve_bound hg hb hn x _ _ (two_card_le i j) (by simp only [Word.order,slot_order,he]) _

theorem realB (r u : ℝ) (b c : ℕ) :
    HasDerivAt (fun v => realMom Γ β x n alt r v v 0 b c)
      (I*x*(realMom Γ β x n alt r u u 0 (b+1) c +
        realMom Γ β x n alt r u u 0 b (c+1))) u := by
  simp only [realMom,mean_add,←mean_mul]
  exact mean_deriv (fun i j => siteB x i _ _ j (by split <;> simp) hg hb r u b c)

theorem capB (r u : ℝ) (b c : ℕ) {N : ℕ} (hn : admissible Γ β N n) (he : b+c = N) :
    ‖realMom Γ β x n alt r u u 0 b c‖ ≤ 3*scaleK Γ β N := by
  apply mean_uniform hn.1
  intro i j
  rw [stageB x i _ _ j (by split <;> simp)]
  exact evolve_bound hg hb hn x _ _ (two_card_le i j) (by simp only [Word.order,slot_order,he]) _

theorem realC (r s u : ℝ) (c : ℕ) :
    HasDerivAt (fun v => realMom Γ β x n alt r s v 0 0 c)
      (I*x*(realMom Γ β x n alt r s u 0 0 (c+1))) u := by
  simp only [realMom,←mean_mul]
  exact mean_deriv (fun i j => siteC x i _ _ j hg hb r s u c)

theorem capC (r s u : ℝ) (c : ℕ) {N : ℕ} (hn : admissible Γ β N n) (he : c = N) :
    ‖realMom Γ β x n alt r s u 0 0 c‖ ≤ 3*scaleK Γ β N := by
  apply mean_uniform hn.1
  intro i j
  rw [stageC x i _ _ j]
  exact evolve_bound hg hb hn x _ _ (two_card_le i j) (by simp only [slot_order,he]) _

-- REPORTS
end SK
end
end
#check SK.real_origin
#print axioms SK.real_origin
#check SK.mean_deriv
#print axioms SK.mean_deriv
#check SK.two_card_le
#print axioms SK.two_card_le
#check SK.realA
#print axioms SK.realA
#check SK.capA
#print axioms SK.capA
#check SK.realB
#print axioms SK.realB
#check SK.capB
#print axioms SK.capB
#check SK.realC
#print axioms SK.realC
#check SK.capC
#print axioms SK.capC
