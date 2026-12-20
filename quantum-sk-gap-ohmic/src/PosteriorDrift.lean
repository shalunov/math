module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PosteriorStep


/-! Penalty -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

def upX (x : ℝ) := x + x^2

def penaltyX (k x : ℝ) := (1+2*k) * (x-k)

theorem penaltyPoint {k : ℝ} (u : |k| ≤ 1) (r x : ℝ) :
    r * penaltyX k x ≤ upX x - upX k + 3 * (r-1)^2 := by
  have h := abs_le.mp u
  have d : (1+2*k)^2 ≤ 9 := by nlinarith [h.1,h.2]
  unfold penaltyX upX
  nlinarith only [sq_nonneg (2*(x-k) - (1+2*k)*(r-1)),
    mul_le_mul_of_nonneg_right d (sq_nonneg (r-1)),sq_nonneg (r-1)]

theorem penaltyUp {x : ℝ} (h : |x| ≤ 1) : |upX x| ≤ 2 := by
  unfold upX
  exact (abs_add_le _ _).trans (by rw [abs_pow]; nlinarith [abs_nonneg x])

theorem tiltPenalty {k : ℝ} (u : |k| ≤ 1) {f : Field n → ℝ} (m : Measurable f)
    (b : ∀ z, |f z| ≤ 1) {R : Field n → ℝ} (a : Integrable R (gaussian n))
    (i : Integrable (fun z => (R z - 1)^2) (gaussian n))
    (p : ∫ z, R z ∂gaussian n = 1) :
    (1+2*k) * ((∫ z, R z * f z ∂gaussian n)-k) ≤
      (∫ z, upX (f z) ∂gaussian n) - upX k + 3 * ∫ z, (R z - 1)^2 ∂gaussian n := by
  have := gaussian_prob n
  have e : Integrable (fun z => upX (f z)) (gaussian n) :=
    boundInt (by unfold upX; fun_prop) (fun z => penaltyUp (b z))
  have g : Integrable (fun z => R z * f z) (gaussian n) := by
    refine a.norm.mono' (a.aestronglyMeasurable.mul m.aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (b z)
  have l := (g.sub' (a.mul_const k)).const_mul (1+2*k)
  have w := e.sub' (integrable_const (upX k))
  have z := integral_mono l (w.fun_add (i.const_mul 3)) (fun z => by
    apply le_trans (le_of_eq _) (penaltyPoint u (R z) (f z))
    unfold penaltyX
    ring)
  rw [integral_const_mul,integral_sub g (a.mul_const _),integral_mul_const,p,one_mul,
    integral_add w (i.const_mul _),integral_sub e (integrable_const _),integral_const_mul] at z
  simpa using z

end Marked
end
end

/-! PenaltyShift -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

theorem singlePenalty {k : ℝ} (u : |k| ≤ 1) {f : Field n → ℝ} (m : Measurable f)
    (b : ∀ z, |f z| ≤ 1) (s : Field n) :
    (1+2*k) * ((∫ z, f (z+s) ∂gaussian n)-k) ≤
      (∫ z, upX (f z) ∂gaussian n) - upX k + 6 * ∑ i, s i^2 := by
  have := gaussian_prob n
  by_cases h : ∑ i, s i^2 ≤ 1
  · have i : Integrable (fun z => (tiltX s z - 1)^2) (gaussian n) := by
      simpa [mixTilt] using (mixTiltVar (fun _ : Unit => (1:ℝ)) (fun _ => s) (by simp)).1
    rw [shiftWhite]
    exact (tiltPenalty u m b (tiltInt _) i (tiltOne _)).trans (by linarith [singleCost s h])
  · have t := abs_le.mp (boundAvg (μ:=gaussian n) (f:=fun z => f (z+s)) fun _ => b _)
    have q := abs_le.mp (boundAvg (μ:=gaussian n) (f:=fun z => upX (f z))
      fun _ => penaltyUp (b _))
    unfold upX at q ⊢
    have r := abs_le.mp u
    nlinarith [t.1,t.2,q.1,r.1,r.2,sq_nonneg ((∫ z, f (z+s) ∂gaussian n)-k),
      sq_nonneg (1-(∫ z, f (z+s) ∂gaussian n))]

theorem mixEval {I : Type} [Fintype I] (w : I → ℝ) (s : I → Field n)
    {f : Field n → ℝ} (m : Measurable f) (b : ∀ z, |f z| ≤ 1) :
    (∫ z, mixTilt w s z * f z ∂gaussian n) = ∑ a, w a * ∫ z, f (z+s a) ∂gaussian n := by
  have i (a : I) : Integrable (fun z => tiltX (s a) z * f z) (gaussian n) := by
    simp_rw [mul_comm _ (f _)]
    exact (tiltInt _).bdd_mul m.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (b z))
  simp only [mixTilt,Finset.sum_mul,mul_assoc,shiftWhite]
  rw [integral_finsetSum _ (fun a _ => (i a).const_mul (w a))]
  simp only [integral_const_mul]

theorem centeredPenalty {I : Type} [Fintype I] {w : I → ℝ} {s : I → Field n}
    (hw : ∑ b, w b = 1) (p : ∀ b, 0 ≤ w b)
    (z : ∀ i, ∑ a, w a * s a i = 0) {L : ℝ} (l : L ≤ 1)
    (u : ∀ b a, |∑ i, s b i * s a i| ≤ L)
    {f : Field n → ℝ} (m : Measurable f) (b : ∀ z, |f z| ≤ 1) :
    upX (∑ a, w a * ∫ z, f (z+s a) ∂gaussian n) ≤
      (∫ z, upX (f z) ∂gaussian n) + 3 * L^2 := by
  have := gaussian_prob n
  rw [← mixEval w s m b]
  have r : |∫ z, mixTilt w s z * f z ∂gaussian n| ≤ 1 := by
    rw [mixEval w s m b]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← hw]
    refine sum_le_sum fun a _ => ?_
    rw [abs_mul,abs_of_nonneg (p a)]
    exact mul_le_of_le_one_right (p a) (boundAvg fun _ => b _)
  have t := tiltPenalty r m b (mixTiltInt w s) (mixTiltVar w s hw).1 (mixTiltOne w s hw)
  linarith [centeredCost hw p z l u]

end Marked
end
end

/-! Mean -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def sqX (x : Field n) := x ⬝ᵥ x
theorem sqExpand (x : Field n) : sqX x = ∑ i, x i^2 := by simp only [sqX,dotProduct,sq]
theorem sqNN (x : Field n) : 0 ≤ sqX x := by rw [sqExpand]; exact sum_nonneg fun _ _ => sq_nonneg _
theorem sqSub (x y : Field n) : sqX (x-y) = sqX x + sqX y - 2*(x ⬝ᵥ y) := by
  simp only [sqX,sub_dotProduct,dotProduct_sub,dotProduct_comm y x]
  ring

def centerX (u : Field n) := (root D.x D.δ D.K)ᵀ.mulVec
  (force D.Γ D.δ D.h (fieldOf (root D.x D.δ D.K) u))
def gainX (u : Field n) : Sq n :=
  let W := root D.x D.δ D.K
  Wᵀ * responseAt D.Γ D.δ D.h (fieldOf W u) * W

structure FineX : Prop where
  m : regular D.δ D.x
  hi : Integrable D.K
  fine : eu D.Γ D.δ * bu D.K D.δ < 1

def thetaX := eu D.Γ D.δ * bu D.K D.δ

theorem centerAvg (u : Field n) (i : Fin (n+1)) :
    centerX D u i = ∑ b, draw D u b * atomX D b i :=
  force_mean _ _ _ _ _ _

theorem centerMeas : Measurable (centerX D) := by
  apply Measurable.of_eval
  intro i
  simp_rw [centerAvg]
  exact Finset.measurable_fun_sum _ fun b _ => (draw_meas D b).mul_const _

theorem gainSymm (u : Field n) : (gainX D u)ᵀ = gainX D u := by
  let W := root D.x D.δ D.K
  let C := responseAt D.Γ D.δ D.h (fieldOf W u)
  have h : Cᵀ = C := by ext i j; exact congrArg (D.δ * ·) (cov_symm _ j i)
  change (Wᵀ * C * W)ᵀ = _
  rw [transpose_mul,transpose_mul,transpose_transpose,h,← Matrix.mul_assoc]
  rfl

theorem responsePSD (u v : Field n) :
    0 ≤ v ⬝ᵥ (responseAt D.Γ D.δ D.h (fieldOf (root D.x D.δ D.K) u)).mulVec v := by
  let p := draw D u
  have h : 0 ≤ ∑ b, D.δ * p b * (∑ i, v i * centered p b i)^2 :=
    sum_nonneg fun b _ => mul_nonneg (mul_nonneg D.d.le (draw_pos D u b).le) (sq_nonneg _)
  apply h.trans_eq
  change _ = ∑ i, v i * ∑ j, D.δ * cov p i j * v j
  simp only [sq,cov,av,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro b _
  ring

theorem gainPSD (u v : Field n) : 0 ≤ v ⬝ᵥ (gainX D u).mulVec v := by
  unfold gainX
  dsimp only
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
  exact responsePSD _ _ _

theorem gainUpper (H : FineX D) (u v : Field n) :
    v ⬝ᵥ (gainX D u).mulVec v ≤ thetaX D * sqX v := by
  have a := posterior_curvature D.a D.d H.m D.h D.sk H.hi H.fine u v
  change (1-thetaX D)*sqX v ≤ v ⬝ᵥ (1-gainX D u).mulVec v at a
  rw [sub_mulVec,one_mulVec,dotProduct_sub] at a
  unfold sqX at *
  linarith

theorem gainPair (H : FineX D) (u v w : Field n) :
    2 * (v ⬝ᵥ (gainX D u).mulVec w) ≤ thetaX D * (sqX v + sqX w) := by
  have a := gainPSD D u (v-w)
  have b : w ⬝ᵥ (gainX D u).mulVec v = v ⬝ᵥ (gainX D u).mulVec w := by
    rw [dotProduct_mulVec,← mulVec_transpose,gainSymm,dotProduct_comm]
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,b] at a
  linarith [gainUpper D H u v,gainUpper D H u w]

end Marked
end
end

/-! Contract -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)

theorem matrixAlongX (A : Sq n) {v : ℝ → Field n} {w : Field n} {t : ℝ}
    (l : HasDerivAt v w t) : HasDerivAt (fun s => A.mulVec (v s)) (A.mulVec w) t := by
  apply hasDerivAt_pi.mpr
  intro i
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (hasDerivAt_pi.mp l j).const_mul (A i j))

theorem centerAlong {v : ℝ → Field n} {w : Field n} {t : ℝ}
    (l : HasDerivAt v w t) :
    HasDerivAt (fun r => centerX D (v r)) ((gainX D (v t)).mulVec w) t := by
  let W := root D.x D.δ D.K
  have e : HasDerivAt (fun r => fieldOf W (v r)) (W.mulVec w) t := matrixAlongX W l
  have a : HasDerivAt (fun r => force D.Γ D.δ D.h (fieldOf W (v r)))
      ((responseAt D.Γ D.δ D.h (fieldOf W (v t))).mulVec (W.mulVec w)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    have d := along (force_diff D.a D.d D.h i) e
    simp_rw [force_partial D.a D.d] at d
    exact d
  have b := matrixAlongX Wᵀ a
  rw [mulVec_mulVec,mulVec_mulVec] at b
  exact b

theorem centerPair (H : FineX D) (u v w : Field n) :
    2 * (w ⬝ᵥ (centerX D u - centerX D v)) ≤ thetaX D * (sqX w + sqX (u-v)) := by
  let x := fun t : ℝ => v + t • (u-v)
  let f := fun t => w ⬝ᵥ centerX D (x t)
  let g := fun t => w ⬝ᵥ (gainX D (x t)).mulVec (u-v)
  have a (t : ℝ) : HasDerivAt f (g t) t := by
    have b : HasDerivAt x (u-v) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (u-v)).const_add v
    exact HasDerivAt.fun_sum (u:=Finset.univ)
      (fun j _ => (hasDerivAt_pi.mp (centerAlong D b) j).const_mul (w j))
  obtain ⟨t,_,e⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (continuous_iff_continuousAt.mpr (fun r => (a r).continuousAt)).continuousOn (fun r _ => a r)
  have b : g t = w ⬝ᵥ (centerX D u - centerX D v) := by
    rw [e,dotProduct_sub]
    simp [f,x]
  rw [← b]
  exact gainPair D H (x t) _ _

theorem centerContract (H : FineX D) (u v : Field n) :
    sqX (centerX D u - centerX D v) ≤ thetaX D * sqX (u-v) := by
  have a := centerPair D H u v (centerX D u - centerX D v)
  have e : thetaX D < 1 := H.fine
  change 2 * sqX _ ≤ _ at a
  nlinarith [sqNN (centerX D u - centerX D v)]

theorem centerShort (H : FineX D) (u v : Field n) :
    sqX (centerX D u - centerX D v) ≤ sqX (u-v) :=
  (centerContract D H u v).trans (mul_le_of_le_one_left (sqNN _) H.fine.le)

theorem sqConvex {c : ℝ} (a : c ∈ Set.Icc (0:ℝ) 1) (x y : Field n) :
    sqX (c • x + (1-c) • y) ≤ c * sqX x + (1-c) * sqX y := by
  rw [sqExpand,sqExpand,sqExpand,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  nlinarith only [mul_nonneg (mul_nonneg a.1 (sub_nonneg.mpr a.2)) (sq_nonneg (x i-y i))]

end Marked
end
end

#print Marked.FineX
#check Marked.penaltyPoint
#print axioms Marked.penaltyPoint
#check Marked.penaltyUp
#print axioms Marked.penaltyUp
#check Marked.tiltPenalty
#print axioms Marked.tiltPenalty
#check Marked.singlePenalty
#print axioms Marked.singlePenalty
#check Marked.mixEval
#print axioms Marked.mixEval
#check Marked.centeredPenalty
#print axioms Marked.centeredPenalty
#check Marked.sqExpand
#print axioms Marked.sqExpand
#check Marked.sqNN
#print axioms Marked.sqNN
#check Marked.sqSub
#print axioms Marked.sqSub
#check Marked.centerAvg
#print axioms Marked.centerAvg
#check Marked.centerMeas
#print axioms Marked.centerMeas
#check Marked.gainSymm
#print axioms Marked.gainSymm
#check Marked.responsePSD
#print axioms Marked.responsePSD
#check Marked.gainPSD
#print axioms Marked.gainPSD
#check Marked.gainUpper
#print axioms Marked.gainUpper
#check Marked.gainPair
#print axioms Marked.gainPair
#check Marked.matrixAlongX
#print axioms Marked.matrixAlongX
#check Marked.centerAlong
#print axioms Marked.centerAlong
#check Marked.centerPair
#print axioms Marked.centerPair
#check Marked.centerContract
#print axioms Marked.centerContract
#check Marked.centerShort
#print axioms Marked.centerShort
#check Marked.sqConvex
#print axioms Marked.sqConvex
