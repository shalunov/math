module
public import StrictChowFreeze15
public import StrictFieldRosenlicht15
@[expose] public section
noncomputable section
open Set Matrix Module
namespace EAC.ResultI.StrictCone.Freeze15
open Count.HP.Path
variable {K:Type} [Field K] [CharZero K] [Algebra ℂ K]

/-- No nonconstant rational exact differential is a logarithmic derivative
in a characteristic-zero function field. The proof takes a residue at the
actual coefficient, and separately tests the nonconstant phase. -/
theorem not_all_log_exact (c z:K) (t:Transcendental ℂ z) :
    ¬∀D:Derivation ℂ K K,D c/c=D z := by
  intro h
  by_cases tr:Transcendental ℂ c
  · obtain ⟨D,ρ,dc,rv,dz,_⟩:=Residue.residue_field c z tr 0 (fun _=>1) (fun _=>one_ne_zero)
    apply rv;rw [←dz,←h D,dc,one_div]
  have ac:IsAlgebraic ℂ c:=not_not.mp tr
  obtain ⟨b,hb⟩:∃b:ℂ,c=algebraMap ℂ K b:=by
    have dg:=IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible ac.isIntegral)
    have eq:=minpoly.aeval ℂ c
    rw [Polynomial.eq_X_add_C_of_degree_eq_one dg,minpoly.monic ac.isIntegral,Polynomial.C_1,one_mul,
      map_add,Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg] at eq
    exact ⟨_,eq.trans (map_neg _ _).symm⟩
  obtain ⟨D,_,dv,_,_,_⟩:=Residue.residue_field z 0 t 0 (fun _=>1) (fun _=>one_ne_zero)
  have impossible:=h D
  rw [hb,Derivation.map_algebraMap,zero_div,dv] at impossible
  exact zero_ne_one impossible

variable {I E:Type} [Fintype I] [AddCommGroup E] [Module K E]

/-- Exact shortest-relation argument for exponential functions on a
smooth algebraic sheet: the only differential input is the Leibniz
identity for vanishing relations. Distinct rational phases modulo the
constants force linear independence over the rational function field. -/
theorem exponential_linear_independence (z:I→K) (y:I→E) (yn:∀i,y i≠0)
    (sep:∀i j,i≠j→Transcendental ℂ (z j-z i))
    (connection:∀c:I→K,(∑i,c i • y i)=0→∀D:Derivation ℂ K K,
      (∑i,(D (c i)+c i*D (z i)) • y i)=0) : LinearIndependent K y := by
  classical
  by_contra dependent
  obtain ⟨c,hc,cn⟩:=Fintype.not_linearIndependent_iff.mp dependent
  let support (a:I→K):Finset I:=Finset.univ.filter (fun i=>a i≠0)
  let Rel (a:I→K):Prop:=(∑i,a i • y i)=0
  have hx:∃m:ℕ,∃a:I→K,Rel a ∧ (∃i,a i≠0) ∧ (support a).card=m :=
    ⟨_,c,hc,cn,rfl⟩
  obtain ⟨a,ha,⟨p,np⟩,sz⟩:=Nat.find_spec hx
  let b (i:I):=(a p)⁻¹*a i
  have bp:b p=1:=inv_mul_cancel₀ np
  have br:Rel b:=by
    change (∑i,((a p)⁻¹*a i) • y i)=0
    simp_rw [mul_smul,←Finset.smul_sum,show (∑i,a i • y i)=0 from ha,smul_zero]
  have pair:∃i,i≠p ∧ b i≠0:=by
    by_contra! no
    have eq : (∑i,b i • y i)=b p • y p:=Finset.sum_eq_single p (fun j _ jp=>by simp [no j jp]) (by simp)
    have hb: b p • y p=0:=eq ▸ br
    exact yn p (by simpa [bp] using hb)
  obtain ⟨i,ip,bi⟩:=pair
  apply not_all_log_exact (b i) (z p-z i) (sep i p ip)
  intro D
  let v (j:I):=D (b j)+b j*(D (z j)-D (z p))
  have vr:Rel v:=by
    have eq (j:I):v j • y j=(D (b j)+b j*D (z j)) • y j - D (z p) • (b j • y j) := by
      rw [←mul_smul,←sub_smul];congr 1;dsimp [v];ring
    change (∑j,v j • y j)=0
    simp_rw [eq,Finset.sum_sub_distrib,connection b br D,←Finset.smul_sum,show (∑j,b j • y j)=0 from br,smul_zero,sub_zero]
  have vi:v i=0:=by
    by_contra nv
    have less:support v ⊂ support a:=by
      refine ⟨?_,fun le=>?_⟩
      · intro j; simp only [support,Finset.mem_filter,Finset.mem_univ,true_and];intro hn az
        exact hn (by simp [v,b,az])
      · have h:=le (show p∈support a from Finset.mem_filter.mpr ⟨Finset.mem_univ _,np⟩)
        exact (Finset.mem_filter.mp h).2 (by simp [v,bp,Derivation.map_one_eq_zero])
    exact (Finset.card_lt_card less).not_ge (sz.le.trans (Nat.find_min' hx ⟨v,vr,⟨i,nv⟩,rfl⟩))
  rw [map_sub,div_eq_iff bi];change D (b i)+b i*(D (z i)-D (z p))=0 at vi
  linear_combination vi

end EAC.ResultI.StrictCone.Freeze15
end
