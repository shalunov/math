module
public import StrictNormalizedLevel15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP
variable {n k:ℕ} {J:Type} [Fintype J]
def weights (f:Space n→ₗ[ℝ]ℝ):Space n:=fun i=>f (fun j=>if i=j then 1 else 0)
theorem eval_weights (f:Space n→ₗ[ℝ]ℝ) (v:Space n):∑i,weights f i*v i=f v:=by
  classical
  simpa only [weights,smul_eq_mul,mul_comm] using (LinearMap.pi_apply_eq_sum_univ f v).symm

theorem cell_constraints (P:Tropical.Cell (Space n)):
    ∃m:ℕ,∃A:Fin m→(Space n→ₗ[ℝ]ℝ),∃b:Fin m→ℝ,∀x,x∈P.carrier ↔∀i,A i x≤b i:=by
  classical
  obtain ⟨Q,comp⟩:=P.S.exists_isCompl
  let L:=Q.projection P.S comp.symm
  let h (i:Fin n):Space n→ₗ[ℝ]ℝ:=(LinearMap.proj i).comp L
  let f:Fin (P.m+(n+n))→Space n→ₗ[ℝ]ℝ:=Fin.append (fun i=>(P.a i).toLinearMap) (Fin.append h (fun i=> -(h i)))
  let c:Fin (P.m+(n+n))→ℝ:=Fin.append (fun i=>P.b i) 0
  refine ⟨_,f,fun i=>c i+f i P.o,fun x=>?_⟩
  have aux:(∀i,f i x≤c i+f i P.o) ↔ ∀i,f i (x-P.o)≤c i:=by
    simp_rw [map_sub,sub_le_iff_le_add]
  rw [aux]
  constructor
  · intro hit j
    have lim:L (x-P.o)=0:=(Submodule.projection_apply_eq_zero_iff ..).mpr hit.1
    cases j using Fin.addCases with
    | left j=>simpa [f,c] using hit.2 j
    | right j=>
      cases j using Fin.addCases with
      | left j=>simp [f,c,h,lim]
      | right j=>simp only [f,c,h,Fin.append_right,Pi.zero_apply,LinearMap.neg_apply,LinearMap.comp_apply,LinearMap.proj_apply,lim,neg_zero,le_refl]
  · intro hit
    refine ⟨?_,fun i=>by simpa [f,c] using hit (Fin.castAdd (n+n) i)⟩
    apply (Submodule.projection_apply_eq_zero_iff ..).mp
    change L (x-P.o)=0;funext i
    have p:=hit (Fin.natAdd P.m (Fin.castAdd n i))
    have q:=hit (Fin.natAdd P.m (Fin.natAdd n i))
    simp only [f,c,h,Fin.append_right,Fin.append_left,Pi.zero_apply,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.neg_apply] at p q
    change L (x-P.o) i=0
    exact le_antisymm p (by simpa only [neg_nonpos] using q)

theorem encoded_retained (P:J→Tropical.Cell (Space n)) (N:Space n→L[ℝ]Space k):
    ∃D:Cells n,∀l:ℝ,0<l→∀x,D.contains l x ↔x∈Tropical.scale l (Tropical.retained P N):=by
  classical
  let T:Type:={i:J//(P i).Good N}
  let e:Fin (Fintype.card T)≃T:=(Fintype.equivFin T).symm
  choose m h gap rep using fun i:Fin (Fintype.card T)=>cell_constraints (P (e i).val)
  let D:Cells n:=⟨_,m,fun i j=>weights (h i j),gap⟩
  refine ⟨D,fun l lp x=>?_⟩
  constructor
  · rintro ⟨i,ok⟩
    refine ⟨l⁻¹ • x,⟨(e i).val,(e i).property,(rep i _).2 (fun j=>?_)⟩,smul_inv_smul₀ lp.ne' x⟩
    have v:=ok j;change (∑u,weights (h i j) u*x u)≤l*gap i j at v
    rw [eval_weights] at v
    rw [map_smul,smul_eq_mul,←div_eq_inv_mul,div_le_iff₀ lp]
    simpa only [mul_comm] using v
  · rintro ⟨y,⟨i,good,here⟩,rfl⟩
    let j:=e.symm ⟨i,good⟩
    have je:e j=⟨i,good⟩:=e.apply_symm_apply _
    have mem:y∈(P (e j).val).carrier:=by rw [je];exact here
    refine ⟨j,fun t=>?_⟩
    change (∑u,weights (h j t) u*(l • y) u)≤l*gap j t
    rw [eval_weights,map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((rep j y).1 mem t) lp.le
end EAC.ResultI.Phase15
end
