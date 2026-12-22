module
public import TropicalPhysicalFibre15
public import TropicalProjectionWalls15
public import StrictExponentialSheet15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.FlatSlice16
variable {n h:ℕ} {K:Type} [Field K] [Algebra ℂ K]
def bank (t:CharacterValue K n) (H:Rows h n) (P:MvPolynomial (Fin h) ℂ):K:=aeval (fun i=>t.val (H i)) P
def band (t:CharacterValue K n) (w:WeightCone n):Submodule ℂ K:=Submodule.span ℂ (NegSet t w)

theorem mul_translate (t:CharacterValue K n) (w:WeightCone n) (a:Row n) (ar:wt a w=0)
    {x:K} (hx:x∈band t w):t.val a*x∈band t w:=by
  induction hx using Submodule.span_induction with
  | mem y hy=>
    obtain ⟨b,rfl⟩:=hy
    apply Submodule.subset_span;refine ⟨⟨a+b.val,?_⟩,t.map_mul _ _⟩
    simpa only [wt,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib,show ∑i,(a i:ℝ)*w i=0 from ar,zero_add] using b.2
  | zero=>simp
  | add y z _ _ p q=>rw [mul_add];exact (band t w).add_mem p q
  | smul c y _ p=>rw [mul_smul_comm];exact (band t w).smul_mem c p

theorem mul_poly (t:CharacterValue K n) (H:Rows h n) (w:WeightCone n) (orth:realRows H w=0)
    (P:MvPolynomial (Fin h) ℂ) {x:K} (hx:x∈band t w):bank t H P*x∈band t w:=by
  induction P using MvPolynomial.induction_on generalizing x with
  | C c=>change (aeval _ (C c))*_∈_;rw [aeval_C];simpa only [Algebra.smul_def] using (band t w).smul_mem c hx
  | add P Q ip iq=>change (aeval _ (P+Q))*_∈_;rw [map_add,add_mul];exact (band t w).add_mem (ip hx) (iq hx)
  | mul_X P i ih=>
    change aeval _ (P*X i)*_∈_;rw [map_mul,aeval_X,mul_assoc];apply ih
    exact mul_translate t w (H i) ((realRows_coord H w i).symm.trans (congrFun orth i)) hx

/-- Clear all rational functions of the H-characters without changing the
strictly negative ambient character span at a weight orthogonal to H. -/
theorem clear_constant_field (t:CharacterValue K n) (H:Rows h n) (w:WeightCone n) (orth:realRows H w=0):
    let A:=IntermediateField.adjoin ℂ (range (fun j=>t.val (H j)))
    (1:K)∈Submodule.span A (NegSet t w)→
    ∃P:MvPolynomial (Fin h) ℂ, bank t H P≠0 ∧ bank t H P∈band t w:=by
  let A:=IntermediateField.adjoin ℂ (range (fun j=>t.val (H j)))
  have all {x:K} (hx:x∈Submodule.span A (NegSet t w)):
      ∃P:MvPolynomial (Fin h) ℂ,bank t H P≠0 ∧ bank t H P*x∈band t w:=by
    induction hx using Submodule.span_induction with
    | mem y hy=> exact ⟨1,by simp [bank],by rw [show bank t H 1=1 from map_one _,one_mul];exact Submodule.subset_span hy⟩
    | zero=>exact ⟨1,by simp [bank],by simp⟩
    | add x y _ _ hx hy=>
      obtain ⟨P,np,px⟩:=hx;obtain ⟨Q,nq,qy⟩:=hy
      refine ⟨P*Q,?_,?_⟩
      · change aeval _ (P*Q)≠0;rw [map_mul];exact mul_ne_zero np nq
      · have e:bank t H (P*Q)*(x+y)=bank t H Q*(bank t H P*x)+bank t H P*(bank t H Q*y):=by simp only [bank,map_mul];ring
        rw [e];exact (band t w).add_mem (mul_poly t H w orth Q px) (mul_poly t H w orth P qy)
    | smul c x _ hx=>
      obtain ⟨P,np,px⟩:=hx
      by_cases z:c=0
      · subst c;exact ⟨1,by simp [bank],by simp⟩
      obtain ⟨Q,D,repr⟩:=(IntermediateField.mem_adjoin_range_iff ℂ (fun j=>t.val (H j)) c.val).mp c.property
      have cn:c.val≠0:=Subtype.coe_injective.ne z
      change c.val=bank t H Q/bank t H D at repr
      have nd:bank t H D≠0:=fun bad=>cn (by rw [repr,bad,div_zero])
      refine ⟨D*P,?_,?_⟩
      · change aeval _ (D*P)≠0;rw [map_mul];exact mul_ne_zero nd np
      · have e:bank t H (D*P)*(c • x)=bank t H Q*(bank t H P*x):=by
          change aeval _ (D*P)*(c.val*x)=_;rw [map_mul];change (bank t H D * bank t H P)*((c:K)*x)=_
          rw [repr];field_simp
        rw [e];exact mul_poly t H w orth Q px
  dsimp only;intro mem;obtain ⟨P,np,inc⟩:=all mem;exact ⟨P,np,by simpa only [mul_one] using inc⟩
end EAC.ResultI.StrictCone.FlatSlice16
end
