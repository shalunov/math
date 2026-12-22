module
public import PfaffSigns14
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
def weight (P : ℝ[X]) : ℕ := if P=0 then 0 else P.natDegree+1
def drift (P : ℝ[X]) (a : ℝ) : ℝ[X] := P.derivative+C a*P

theorem weight_drift (P : ℝ[X]) (a : ℝ) : weight (drift P a) ≤ weight P := by
  by_cases h : P=0
  · simp [h,weight,drift]
  by_cases z : drift P a=0
  · simp [weight,z]
  simp only [weight,dite_eq_ite,z,ite_false,h]
  apply Nat.add_le_add_right
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_derivative_le P).trans (by omega)
  exact natDegree_mul_le.trans (by simp)

theorem weight_bare (P : ℝ[X]) (h : P≠0) : weight (drift P 0)<weight P := by
  simp only [drift,map_zero,zero_mul,add_zero]
  by_cases e : P.derivative=0
  · simp [weight,h,e]
  have hd := Polynomial.derivative_ne_zero.mp e
  have le := natDegree_derivative_le P
  simp [weight,h,e];omega

def epoly {n : ℕ} (c : Fin n→ℝ[X]) (a : Fin n→ℝ) (t : ℝ) :=
  ∑i,(c i).eval t*Real.exp (a i*t)

theorem epoly_deriv {n : ℕ} (c : Fin n→ℝ[X]) (a : Fin n→ℝ) (t : ℝ) :
    HasDerivAt (epoly c a) (epoly (fun i => drift (c i) (a i)) a t) t := by
  unfold epoly
  apply HasDerivAt.fun_sum
  intro i _
  convert! ((c i).hasDerivAt t).mul (((hasDerivAt_id t).const_mul (a i)).exp) using 1
  simp [drift];ring

/-- Extended Chebyshev bound with multiplicities allowed within any one
exponential frequency; no restrictions on frequency collisions. The uniform
dimension bound is the sum of (1+degree) over nonzero coefficients. -/
theorem epoly_zeros {n : ℕ} (c : Fin n→ℝ[X]) (a : Fin n→ℝ) (hn : ∃t,epoly c a t≠0) :
    Size (fun t => epoly c a t=0) ((∑i,weight (c i))-1) := by
  classical
  generalize hb : (∑i,weight (c i))=N
  induction N using Nat.strong_induction_on generalizing c a with
  | h N ih =>
    obtain ⟨t,ht⟩ := hn
    obtain ⟨j,hj⟩ : ∃ j, c j≠0 := by
      by_contra! bad
      simp [epoly,bad] at ht
    let b := fun i => a i-a j
    let d := fun i => drift (c i) (b i)
    have low : (∑i,weight (d i)) < N := by
      rw [←hb]
      apply Finset.sum_lt_sum (fun i _ => weight_drift _ _)
      exact ⟨j,Finset.mem_univ _,by simpa [d,b] using weight_bare (c j) hj⟩
    have fac (u : ℝ) : epoly c a u=Real.exp (a j*u)*epoly c b u := by
      unfold epoly;rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i _
      rw [mul_left_comm,←Real.exp_add];congr 2;dsimp [b];ring
    have same (u : ℝ) : epoly c a u=0 ↔ epoly c b u=0 := by rw [fac];simp
    have hd (u : ℝ) := epoly_deriv c b u
    by_cases nonc : ∃t,epoly d b t≠0
    · have hbpos : 0<(∑i,weight (d i)) := by
        obtain ⟨u,hu⟩ := nonc
        by_contra! zero
        have hzero : ∀i,d i=0 := by
          intro i;by_contra e
          have hle := Finset.single_le_sum (f := fun i => weight (d i)) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
          have pos : 0<weight (d i) := by simp [weight,e]
          omega
        simp [epoly,hzero] at hu
      have sz := ih _ low d b nonc rfl
      intro s hs
      exact (rolle_size hd sz s (fun u hu => (same u).mp (hs u hu))).trans (by omega)
    push Not at nonc
    have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv.trans (nonc u))
    intro s hs
    have em : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
      ht ((same t).mpr ((hc t u).trans ((same u).mp (hs u hu))))
    simp [em]

theorem epoly_uniform (n d : ℕ) (c : Fin n→ℝ[X]) (a : Fin n→ℝ) (hc : ∀i,(c i).natDegree≤d)
    (hn : ∃t,epoly c a t≠0) : Size (fun t => epoly c a t=0) (n*(d+1)-1) := by
  apply (epoly_zeros c a hn).mono
  apply Nat.sub_le_sub_right
  calc
    _ ≤ ∑ _ : Fin n,(d+1) := Finset.sum_le_sum fun i _ => by
      by_cases he : c i=0 <;> simp [weight,he,hc i]
    _ = _ := by simp
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
