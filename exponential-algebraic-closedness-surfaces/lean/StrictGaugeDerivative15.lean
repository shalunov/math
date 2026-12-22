module
public import StrictCrossingCurrent15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n k r : ℕ}

def gauge (A : Rows n k) (h : Fin k → Vec d → ℂ) (g : Fin n → Vec d → ℂ) (i : Fin n) (t : Vec d) :=
  g i t * monMap A (fun j => h j t) i

theorem analytic_monMap_at (A : Rows n k) (i : Fin n) (t : Vec k) (ht : Torus t) :
    AnalyticAt ℂ (fun z => monMap A z i) t := by
  change AnalyticAt ℂ (fun z : Vec k => ∏ j, (z j)^(A i j)) t
  apply Finset.analyticAt_fun_prod
  intro j _
  exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin k => ℂ) j).analyticAt _).fun_zpow (ht j)

theorem monMap_log_differential (A : Rows n k) (i : Fin n) (t v : Vec k) (ht : Torus t) :
    fderiv ℂ (fun z => monMap A z i) t v / monMap A t i =
      ∑ a, (A i a : ℂ) * (v a / t a) := by
  let w : Vec k := fun a => v a / t a
  have eq : t * w = v := by ext a; change t a * (v a / t a) = v a; field_simp [ht a]
  have h := (analytic_monMap_at A i t ht).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_toricLine t w) (toricLine_zero _ _).symm
  have b : (fun z => monMap A (toricLine t w z) i) =
    (fun z : ℂ => monMap A t i * Complex.exp (z * integralRows A w i)) :=
    funext (fun z => monMap_toricLine A t w z i)
  have dl := ((((hasDerivAt_id (0:ℂ)).mul_const (integralRows A w i)).cexp).const_mul (monMap A t i)).deriv
  simp only [id_eq,zero_mul,Complex.exp_zero,one_mul] at dl
  have d1 := h.deriv
  change deriv (fun s => monMap A (toricLine t w s) i) 0 = _ at d1
  rw [eq,b,dl] at d1
  rw [←d1]
  rw [mul_div_cancel_left₀ _ (mon_torus A ht i)]
  simp [integralRows_apply,addMap,lin,w]

theorem gauge_log_differential (A : Rows n k) (h : Fin k → Vec d → ℂ) (g : Fin n → Vec d → ℂ)
    (i : Fin n) (t v : Vec d) (hg : DifferentiableAt ℂ (g i) t)
    (hh : ∀ a, DifferentiableAt ℂ (h a) t) (gn : g i t ≠ 0) (hn : ∀ a, h a t ≠ 0) :
    fderiv ℂ (gauge A h g i) t v / gauge A h g i t =
      fderiv ℂ (g i) t v / g i t + ∑ a, (A i a : ℂ) * (fderiv ℂ (h a) t v / h a t) := by
  let H (z : Vec d) (j : Fin k) := h j z
  let m (z : Vec k) := monMap A z i
  have dh : HasFDerivAt H (ContinuousLinearMap.pi fun a => fderiv ℂ (h a) t) t :=
    hasFDerivAt_pi.mpr fun a => (hh a).hasFDerivAt
  have dm := (analytic_monMap_at A i (H t) hn).differentiableAt.hasFDerivAt.comp t dh
  have dg := hg.hasFDerivAt.fun_mul dm
  change fderiv ℂ (fun z => g i z * (m ∘ H) z) t v / (g i t * m (H t)) = _
  rw [dg.fderiv]
  let w : Vec k := fun a => fderiv ℂ (h a) t v
  have l := monMap_log_differential A i (H t) w hn
  change fderiv ℂ m (H t) w / m (H t) = _ at l
  rw [←l]
  change (g i t * (fderiv ℂ m (H t) w) + m (H t) * fderiv ℂ (g i) t v) / _ = _
  have mn : m (H t) ≠ 0 := mon_torus A hn i
  field_simp
  ring

theorem gauge_row_derivative (P : Matrix (Fin r) (Fin n) ℂ) (A : Rows n k)
    (kill : P * castOrders A = 0) (h : Fin k → Vec d → ℂ) (g : Fin n → Vec d → ℂ)
    (b : Fin r) (t v : Vec d) (hg : ∀ i, DifferentiableAt ℂ (g i) t)
    (hh : ∀ a, DifferentiableAt ℂ (h a) t) (gn : ∀ i, g i t ≠ 0) (hn : ∀ a, h a t ≠ 0) :
    (∑ i, P b i * (fderiv ℂ (gauge A h g i) t v / gauge A h g i t)) =
      ∑ i, P b i * (fderiv ℂ (g i) t v / g i t) := by
  simp_rw [gauge_log_differential A h g _ t v (hg _) hh (gn _) hn,mul_add]
  rw [Finset.sum_add_distrib,add_eq_left]
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [← Finset.sum_mul]
  have eq : (∑ i, P b i * (A i a : ℂ)) = 0 := congrFun (congrFun kill b) a
  rw [eq,zero_mul]

end EAC.ResultI.StrictCone
end
