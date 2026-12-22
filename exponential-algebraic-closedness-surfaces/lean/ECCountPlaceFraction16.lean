module
public import WeightedNestedOriginal16
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {L:Type} [Field L] [Algebra ℂ L] {S:Subalgebra ℂ L}
variable (θ:S→ₐ[ℂ]ℂ)
/-- Equality as rational functions regular at this particular place, without
ever claiming that specialization extends to the ambient function field. -/
def Matched (v:L)(z:ℂ):Prop:=∃a b:S,θ b≠0 ∧ v*b.val=a.val ∧ z*θ b=θ a
theorem matched_reg (a:S):Matched θ a.val (θ a):=⟨a,1,by simp,by simp,by simp⟩
theorem matched_const (a:ℂ):Matched θ (algebraMap ℂ L a) a:=by
  simpa using matched_reg θ (algebraMap ℂ S a)
theorem Matched.add {v w:L}{x y:ℂ}(h:Matched θ v x)(g:Matched θ w y):Matched θ (v+w) (x+y):=by
  obtain ⟨a,b,ha,ea,fa⟩:=h;obtain ⟨c,d,hc,ec,fc⟩:=g
  refine ⟨a*d+c*b,b*d,by simp [ha,hc],?_,?_⟩
  · simp only [Subalgebra.coe_mul,Subalgebra.coe_add]
    linear_combination d.val*ea+b.val*ec
  · simp only [map_add,map_mul]
    linear_combination θ d*fa+θ b*fc
theorem Matched.mul {v w:L}{x y:ℂ}(h:Matched θ v x)(g:Matched θ w y):Matched θ (v*w) (x*y):=by
  obtain ⟨a,b,ha,ea,fa⟩:=h;obtain ⟨c,d,hc,ec,fc⟩:=g
  refine ⟨a*c,b*d,by simp [ha,hc],?_,?_⟩
  · change (v*w)*(b.val*d.val)=a.val*c.val
    rw [mul_mul_mul_comm,ea,ec]
  · simp only [map_mul];rw [mul_mul_mul_comm,fa,fc]
theorem Matched.inv {v:L}{x:ℂ}(hv:v≠0)(hx:x≠0)(h:Matched θ v x):Matched θ v⁻¹ x⁻¹:=by
  obtain ⟨a,b,hb,e,f⟩:=h
  exact ⟨b,a,by rw [←f];exact mul_ne_zero hx hb,by rw [←e,inv_mul_cancel_left₀ hv],by rw [←f,inv_mul_cancel_left₀ hx]⟩
theorem Matched.pow {v:L}{x:ℂ}(h:Matched θ v x)(r:ℕ):Matched θ (v^r) (x^r):=by
  induction r with
  | zero=>simpa using matched_reg θ 1
  | succ r ih=>simpa [pow_succ] using ih.mul θ h
theorem Matched.zpow {v:L}{x:ℂ}(hv:v≠0)(hx:x≠0)(h:Matched θ v x)(r:ℤ):Matched θ (v^r) (x^r):=by
  cases r with
  | ofNat r=>simpa only [Int.ofNat_eq_natCast,zpow_natCast] using h.pow θ r
  | negSucc r=>simpa only [zpow_negSucc] using (h.pow θ (r+1)).inv θ (pow_ne_zero _ hv) (pow_ne_zero _ hx)
theorem matched_prod {ι:Type}[Fintype ι]{v:ι→L}{z:ι→ℂ}(h:∀i,Matched θ (v i) (z i)):
    Matched θ (∏i,v i) (∏i,z i):=by
  generalize (Finset.univ:Finset ι)=s
  induction s using Finset.induction_on with
  | empty=>simpa using matched_reg θ 1
  | insert i s ni ih=>simpa [ni] using (h i).mul θ ih
theorem Matched.of_zero {v:L}{x:ℂ}(h:Matched θ v x)(e:v=0):x=0:=by
  obtain ⟨a,b,nb,ea,fa⟩:=h
  have aa:a=0:=Subtype.ext (by simpa [e] using ea.symm)
  exact (mul_eq_zero.mp (by simpa [aa] using fa)).resolve_right nb
theorem matched_eval {ι:Type}{u:ι→L}{z:ι→ℂ}(h:∀i,Matched θ (u i) (z i))(P:MvPolynomial ι ℂ):
    Matched θ (aeval u P) (eval z P):=by
  induction P using MvPolynomial.induction_on with
  | C a=>simpa using matched_const θ a
  | add _ _ a b=>simpa using a.add θ b
  | mul_X _ i hP=>simpa using hP.mul θ (h i)
theorem mem_of_matched {n:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]L}(hq:Generic V q)(hc:ClosedG V)
    {T:Subalgebra ℂ (totalField q)}(φ:T→ₐ[ℂ]ℂ)(p:Point n)(tor:Torus p.2)
    (h:∀i,Matched φ (genericCoord q i) (coords p i)):p∈V:=by
  apply hc.2 p tor
  intro f hf kill
  obtain ⟨P,e⟩:=as_polynomial hf
  rw [e]
  apply (matched_eval φ h P).of_zero
  apply (totalField q).val.injective
  change (totalField q).val (aeval (genericCoord q) P)=0
  rw [comp_aeval_apply]
  change aeval (fun i=>q (fun y=>coords y i)) P=0
  rw [←q_eval q coords P];exact hq.1 _ (fun y hy=>(e (coords y)).symm.trans (kill y hy))
end EAC.ResultI.Weighted15.Block16
end

