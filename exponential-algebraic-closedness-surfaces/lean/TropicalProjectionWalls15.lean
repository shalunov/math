module
public import TropicalChamber15
public import StrictDistinctTops14
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
namespace EAC.ResultI.StrictCone
variable {k r n:ℕ}
def rowCompose (b:Row k) (P:Rows k n):Row n:=fun j=>∑i,b i*P i j
theorem rowCompose_wt (b:Row k) (P:Rows k n) (x:WeightCone n):
    wt (rowCompose b P) x=wt b (realRows P x) := by
  simp only [wt,rowCompose,Int.cast_sum,Int.cast_mul,Finset.sum_mul,realRows_coord,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;rw [mul_assoc]

private theorem linear_expansion (f:(Fin k→ℝ)→ₗ[ℝ]ℝ) (x:Fin k→ℝ):
   f x=∑i,x i*f (Pi.single i 1) := by
  classical
  conv_lhs=>rw [←Finset.univ_sum_single x,map_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [←smul_eq_mul,←f.map_smul]
  congr 1;ext j;by_cases e:i=j <;> simp [e]

/-- Every deficient projected kernel of a rational matrix has a NONZERO
integer annihilator in the target, not just a real supporting equation. -/
theorem projected_kernel_wall (P:Rows k n) (B:Rows r n)
    (defect:¬Function.Surjective (fun x:(realRows B).ker=>realRows P x.val)):
    ∃b:Row k,b≠0 ∧ ∀x∈(realRows B).ker, wt b (realRows P x)=0 := by
  classical
  obtain ⟨y,out⟩:=Classical.not_forall.mp defect
  let L:=(realRows P).comp (realRows B).ker.subtype
  have off:y∉L.range:=fun ⟨x,eq⟩=>out ⟨x,eq⟩
  obtain ⟨f,ny,ann⟩:=Submodule.exists_le_ker_of_notMem off
  have fker:(f.comp (realRows P))∈(realRows B).ker.dualAnnihilator:=by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv;exact ann ⟨⟨v,hv⟩,rfl⟩
  obtain ⟨g,fg⟩:=(show f.comp (realRows P)∈(realRows B).dualMap.range from
     by rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker];exact fker)
  let F (i:Fin k):=f (Pi.single i 1)
  let G (i:Fin r):=g (Pi.single i 1)
  obtain ⟨i,fi⟩:∃i,F i≠0:=by
    by_contra! h;apply ny;rw [linear_expansion];change (∑i,y i*F i)=0;simp [h]
  let E:Rows n (k+r):=fun j=>Fin.append (fun i=>P i j) (fun s=>-B s j)
  let v:WeightCone (k+r):=Fin.append (fun j=>F j/F i) (fun s=>G s/F i)
  have at' (j:Fin n) : (∑s,P s j*(F s):ℝ)=∑s,B s j*(G s):=by
    have eq:=LinearMap.congr_fun fg (Pi.single j 1)
    change g (realRows B (Pi.single j 1))=f (realRows P (Pi.single j 1)) at eq
    rw [linear_expansion g,linear_expansion f] at eq
    simpa [F,G,realRows_coord,wt,Pi.single_apply,mul_ite] using eq.symm
  have zero:realRows E v=0:=by
    funext j
    rw [realRows_coord,wt,Fin.sum_univ_add]
    simp only [v,E,Fin.append_left,Fin.append_right,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,
      ←mul_div_assoc,←Finset.sum_div,at']
    change _ = (0:ℝ);ring
  let a:Row (k+r):=Pi.single (i.castAdd r) 1
  have one:wt a v=1:=by simp [a,wt,Pi.single_apply,ite_mul,v,fi]
  obtain ⟨u,uz,sep⟩:=integral_separation E a v zero one
  let b:Row k:=fun j=>u (j.castAdd r)
  let c:Row r:=fun j=>u (j.natAdd k)
  have nz:b i≠0:=by simpa [a,b,Pi.single_apply,ite_mul] using sep
  have e:rowCompose b P=rowCompose c B:=by
    funext j
    have eq:=uz j
    rw [Fin.sum_univ_add] at eq
    simpa [E,Finset.sum_neg_distrib,←sub_eq_add_neg,sub_eq_zero,rowCompose,b,c,mul_comm] using eq
  refine ⟨b,fun h=>nz (congrFun h i),fun x hx=>?_⟩
  rw [←rowCompose_wt,e,rowCompose_wt,show realRows B x=0 from hx]
  simp [wt]

end EAC.ResultI.StrictCone
end
