module
public import StrictNewtonWeights16
@[expose] public section
noncomputable section
open Set Filter Topology Finset MvPolynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Newton
variable {d:ℕ}

theorem monom_analytic (a:Fin d→ℕ) (z:Vec d): AnalyticAt ℂ (monom a) z :=
  Finset.univ.analyticAt_fun_prod fun i _=>
    ((analyticAt_pi_iff.mp (show AnalyticAt ℂ (id : Vec d→Vec d) z from analyticAt_id) i).pow (a i))

theorem monom_sub {a b:Fin d→ℕ} (le:∀j,a j≤b j) (z:Vec d):
    monom a z*monom (fun j=>b j-a j) z=monom b z := by
  rw [monom,monom,monom,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _=>by rw [←pow_add,Nat.add_sub_of_le (le j)])

theorem choose_range (S:Finset (Fin d→ℕ)):
    ∃w:Fin d→ℕ,∃B:ℕ,(∀i,0<w i) ∧ 0<B ∧ Set.InjOn (weight w) S ∧
      ∀a∈S,∀b∈S,weight w a<weight w b→∀j,exponent w B a j<exponent w B b j := by
  obtain ⟨w,p,h⟩:=separate S
  let B:=S.sup (fun a=>Finset.univ.sup a)+1
  refine ⟨w,B,p,Nat.zero_lt_succ _,h,?_⟩
  intro a ha b _ lt j
  have bound:a j<B:=Nat.lt_succ_of_le ((Finset.le_sup (f:=a) (Finset.mem_univ j)).trans
    (Finset.le_sup (f:=fun a=>Finset.univ.sup a) ha))
  have inc:=Nat.mul_le_mul_left B (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at inc
  unfold exponent;omega

/-- One integral monomial reparametrization, surjective on the torus, puts
each of an arbitrary finite list of polynomials into monomial times analytic
unit form simultaneously at the same origin. Includes discriminants, leading
coefficients, denominators and arbitrary additional nonzero tests. -/
theorem simultaneous_units {I:Type*} [Fintype I] (P:I→MvPolynomial (Fin d) ℂ) (nz:∀i,P i≠0):
    ∃w:Fin d→ℕ,∃B:ℕ,(∀i,0<w i) ∧ 0<B ∧
      (∀x:Vec d,Torus x→∃z,Torus z ∧ change w B z=x) ∧
      ∀i,∃a:Fin d→ℕ,∃u:Vec d→ℂ,(∀z,AnalyticAt ℂ u z) ∧ u 0≠0 ∧
        ∀z,eval (change w B z) (P i)=monom a z*u z := by
  classical
  let S:Finset (Fin d→ℕ):=Finset.univ.biUnion (fun i=>(P i).support.image DFunLike.coe)
  have incl {i:I} {a:Fin d→₀ℕ} (ha:a∈(P i).support) : (a:Fin d→ℕ)∈S:=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_image_of_mem _ ha⟩
  obtain ⟨w,B,p,pos,inj,sep⟩:=choose_range S
  refine ⟨w,B,p,pos,fun _=>finite_power_solve w B,?_⟩
  intro i
  obtain ⟨m,hm,small⟩:=(P i).support.exists_min_image (fun a=>weight w (a:Fin d→ℕ))
    (support_nonempty.mpr (nz i))
  let v (a:Fin d→₀ℕ):=exponent w B (a:Fin d→ℕ)
  let rest (a:Fin d→₀ℕ) (j:Fin d):=v a j-v m j
  let u (z:Vec d):=∑a∈(P i).support,(P i).coeff a*monom (rest a) z
  have strict {a:Fin d→₀ℕ} (ha:a∈(P i).support) (ne:a≠m): ∀j,v m j<v a j:=by
    apply sep _ (incl hm) _ (incl ha)
    refine lt_of_le_of_ne (small a ha) ?_
    intro eq;exact ne (DFunLike.coe_injective (inj (incl ha) (incl hm) eq.symm))
  refine ⟨v m,u,fun z=>(P i).support.analyticAt_fun_sum
    (fun a _=>analyticAt_const.mul (monom_analytic _ z)),?_,?_⟩
  · change ∑a∈(P i).support, _ ≠0
    rw [Finset.sum_eq_single m]
    · simpa [rest,monom] using mem_support_iff.mp hm
    · intro a ha ne
      obtain ⟨j,_⟩:=Function.ne_iff.mp (show (a:Fin d→ℕ)≠m from fun e=>ne (DFunLike.coe_injective e))
      have pos':0<rest a j:=Nat.sub_pos_of_lt (strict ha ne j)
      have z:monom (rest a) 0=0:=Finset.prod_eq_zero (Finset.mem_univ j)
        (show (0:ℂ)^rest a j=0 from zero_pow pos'.ne')
      rw [z,mul_zero]
    · exact fun no=>(no hm).elim
  intro z;rw [eval_eq'];change ∑a∈(P i).support,(P i).coeff a*monom a (change w B z)=_
  simp_rw [monom_change]
  change _=monom (v m) z*∑a∈(P i).support,(P i).coeff a*monom (rest a) z
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro a ha
  have le (j):v m j≤v a j:=by
    by_cases e:a=m
    · rw [e]
    exact (strict ha e j).le
  rw [mul_left_comm,show monom (v m) z*monom (rest a) z=monom (v a) z from monom_sub le z]

end EAC.ResultI.Toric16.Newton
end
