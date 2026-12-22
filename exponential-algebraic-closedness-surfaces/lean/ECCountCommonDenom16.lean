module
public import ECCountEtaleSlope16
public import ECCountPrintedOldNormal16
@[expose] public section
noncomputable section
open Set Algebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
variable {I R S E:Type}[Fintype I][CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S][Field E][Algebra ℂ E]
    {d k:ℕ}{z:Fin d→R}{a:I→R}
namespace ImplicitSlot
variable (D:∀i,ImplicitSlot z (a i))
def denom:R:=∏i,(D i).coeff 0
def cofac (i:I):R:=∏j∈Finset.univ.erase i,(D j).coeff 0
theorem mul_cofac (i:I): (D i).coeff 0*cofac D i=denom D:=by
  classical
  unfold cofac denom
  exact Finset.mul_prod_erase Finset.univ (fun j=>(D j).coeff 0) (Finset.mem_univ i)
theorem denom_live [IsDomain R]:denom D≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>(D i).live
def slopeNum (i:I)(h:Fin d):R:=-(D i).coeff h.succ*cofac D i
theorem eval_denom_slope (φ:R→ₐ[ℂ]E)(live:∀i,φ ((D i).coeff 0)≠0)(i:I)(h:Fin d):
    φ (denom D)*(D i).slope φ h=φ (slopeNum D i h):=by
  rw [←mul_cofac D i,map_mul,slopeNum,map_mul,map_neg,slope];field_simp [live i]
end ImplicitSlot
variable {J:Type}[Fintype J]
def numeratorSlope (g:R→ₐ[ℂ]S)(a:J⊕Fin k→R)(D:∀i,ImplicitSlot z (a i))(m:J→S)(ν:J→Row k)(h:Fin d):S:=
  (∑i,m i*g (ImplicitSlot.slopeNum D (.inl i) h))+
    ∑j,linearNormal (fun i=>g (a (.inl i))) m ν j*g (ImplicitSlot.slopeNum D (.inr j) h)
/-- One common denominator for every actual coordinate, before taking any physical place. -/
theorem numerator_read (g:R→ₐ[ℂ]S)(a:J⊕Fin k→R)(D:∀i,ImplicitSlot z (a i))(m:J→S)(ν:J→Row k)
    (φ:S→ₐ[ℂ]E)(live:∀i,(φ.comp g) ((D i).coeff 0)≠0)(y:Fin k→E)(read:∀i,φ (m i)=StrictCone.toricMon (ν i) y)(h:Fin d):
    φ (numeratorSlope g a D m ν h) =
    (φ.comp g) (ImplicitSlot.denom D)*
      graphSlope (fun i=>(φ.comp g) (a (.inl i))) ν y (fun i=>(D (.inl i)).slope (φ.comp g)) (fun j=>(D (.inr j)).slope (φ.comp g)) h:=by
  have norm(j):φ (linearNormal (fun i=>g (a (.inl i))) m ν j)=torusSlope (fun i=>(φ.comp g) (a (.inl i))) ν y j:=by
    simp only [linearNormal,torusSlope,map_sum,map_mul,map_intCast,AlgHom.comp_apply,read]
  rw [numeratorSlope,map_add,map_sum,map_sum,graphSlope,mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl
  · intro i _;rw [map_mul,read,←AlgHom.comp_apply,←ImplicitSlot.eval_denom_slope D (φ.comp g) live];ring
  · intro j _;rw [map_mul,norm,←AlgHom.comp_apply,←ImplicitSlot.eval_denom_slope D (φ.comp g) live];ring
end EAC.ResultI.Weighted15.Block16
end
