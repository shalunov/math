module
public import WeightedComponentAction15
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Weighted15
open StrictInitial
variable {n:ℕ}

def homogeneousCoordinates (e:Fin n→ℕ) (z:Vec n):Vec n:=fun j=>z j^e j
def homogeneousPencil (e:Fin n→ℕ) (a:ℂ) (z:Vec n):ℂ:=weight a (homogeneousCoordinates e z)

theorem coordinates_nonzero (e:Fin n→ℕ) {z:Vec n} (nz:z≠0):homogeneousCoordinates e z≠0:=by
  intro h;apply nz;funext i
  by_contra ni
  exact pow_ne_zero (e i) ni (congrFun h i)

theorem homogeneous_pencil_scale (w e:Fin n→ℕ) (L:ℕ) (deg:∀i,w i*e i=L) (p t:ℂ)
    (z:Vec n):homogeneousPencil e p (weightScale w t z)=t^L*homogeneousPencil e p z := by
  simp only [homogeneousPencil,weight,homogeneousCoordinates,weightScale,mul_pow,←pow_mul,deg,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring

theorem separating_weighted_pencil (w e:Fin n→ℕ) (L:ℕ) (deg:∀i,w i*e i=L)
    (T:Set (Vec n)) (fin:T.Finite) (nz:∀z∈T,z≠0) :
    ∃p:ℕ,∀z∈weightedSat w T,homogeneousPencil e (p:ℂ) z≠0 := by
  classical
  let bad:=⋃z∈T,{a:ℂ|homogeneousPencil e a z=0}
  have fb:bad.Finite:=fin.biUnion (fun z hz=>finite_zero_weight _ (coordinates_nonzero e (nz z hz)))
  have inf:(Set.range (fun n:ℕ=>(n:ℂ))).Infinite:=Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨_,⟨m,rfl⟩,good⟩:=inf.exists_notMem_finite fb
  refine ⟨m,?_⟩
  rintro _ ⟨x,hx,t,tn,rfl⟩
  rw [homogeneous_pencil_scale w e L deg]
  exact mul_ne_zero (pow_ne_zero _ tn) (fun bad=>good (Set.mem_iUnion₂.mpr ⟨x,hx,bad⟩))
end EAC.ResultI.Weighted15
end
