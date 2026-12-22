module
public import OrdinaryThresholdGap16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14
variable {d:ℕ}
def lineHom (c:Vec d) (r:Fin d→ℕ):BP d→+*ℂ[X]:=
  MvPolynomial.eval₂Hom C (fun i=>C (c i)*X^(r i))
def pencil (c:Vec d) (r:Fin d→ℕ) (u:ℂ): Polynomial (BP d)→+*ℂ[X]:=eval₂RingHom (lineHom c r) (C u)
theorem line_eval (p:BP d) (c:Vec d) (r:Fin d→ℕ) (z:ℂ):
    (lineHom c r p).eval z=MvPolynomial.eval (fun i=>c i*z^(r i)) p:=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [lineHom]
  | add f g a b=>rw [map_add,eval_add,a,b,map_add]
  | mul_X f i a=>rw [map_mul,eval_mul,a,map_mul];simp [lineHom]
theorem pencil_eval (P:Polynomial (BP d)) (c:Vec d) (r:Fin d→ℕ) (u z:ℂ):
    (pencil c r u P).eval z=(spec P (fun i=>c i*z^(r i))).eval u:=by
  induction P using Polynomial.induction_on' with
  | add f g a b=>simp only [map_add,eval_add,spec,Polynomial.map_add] at *;rw [a,b]
  | monomial k b=>
    change ((monomial k b).eval₂ (lineHom c r) (C u)).eval z=(spec _ _).eval u
    rw [eval₂_monomial,eval_mul,line_eval,eval_pow,eval_C]
    simp [spec,Polynomial.map_monomial]
theorem line_deg (p:BP d) (r:Fin d→ℕ):∃m:ℕ,∀c:Vec d,(lineHom c r p).natDegree≤m:=by
  induction p using MvPolynomial.induction_on with
  | C a=>refine ⟨0,fun c=>?_⟩;simp [lineHom]
  | add f g a b=>
    obtain ⟨m,hm⟩:=a;obtain ⟨n,hn⟩:=b
    exact ⟨max m n,fun c=>by rw [map_add];exact (natDegree_add_le ..).trans (max_le_max (hm _) (hn _))⟩
  | mul_X f i a=>
    obtain ⟨m,hm⟩:=a
    refine ⟨m+r i,fun c=>?_⟩;rw [map_mul]
    apply natDegree_mul_le.trans (add_le_add (hm _) ?_)
    simp only [lineHom,MvPolynomial.eval₂Hom_X']
    simpa using natDegree_C_mul_le (c i) (X^(r i):ℂ[X])

/-- The transverse pencil for a fixed marked Newton polynomial has bounded
degree uniformly in the exponential centres AND in the testing radius. -/
theorem pencil_deg (P:Polynomial (BP d)) (r:Fin d→ℕ):
    ∃m:ℕ,∀(c:Vec d)(u:ℂ),(pencil c r u P).natDegree≤m:=by
  induction P using Polynomial.induction_on' with
  | add f g a b=>
    obtain ⟨m,hm⟩:=a;obtain ⟨n,hn⟩:=b
    exact ⟨max m n,fun c u=>by rw [map_add];exact (natDegree_add_le ..).trans (max_le_max (hm ..) (hn ..))⟩
  | monomial k b=>
    obtain ⟨m,hm⟩:=line_deg b r
    refine ⟨m,fun c u=>?_⟩
    change ((monomial k b).eval₂ (lineHom c r) (C u)).natDegree≤m
    rw [eval₂_monomial,←C_pow,mul_comm];exact (natDegree_C_mul_le ..).trans (hm _)
end EAC.ResultI.StrictCone.Newton16
end
