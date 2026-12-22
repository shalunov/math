module
public import StrictChartDerivations15
@[expose] public section
noncomputable section
open Set Module MvPolynomial
namespace EAC.ResultI.StrictCone.Freeze15
open Count.HP.Path
variable {K E:Type} [Field K] [Field E] [CharZero K] [CharZero E] [Algebra ℂ K] [Algebra ℂ E]
  [Algebra K E] [IsScalarTower ℂ K E] {d h:ℕ}

def exponent (m:Fin h→₀ℕ):Row h:=fun i=>(m i:ℤ)
def phase (r:Row h) (z:Fin h→K):K:=∑j,r j • z j
theorem sub_phase (r s:Row h) (z:Fin h→K):phase r z-phase s z=phase (r-s) z:=by
  simp [phase,sub_smul,Finset.sum_sub_distrib]
theorem different {m n:Fin h→₀ℕ} (mn:m≠n):exponent m-exponent n≠0:=by
  intro e;apply mn;ext j
  have f:=congrFun (sub_eq_zero.mp e) j
  exact_mod_cast (show (m j:ℤ)=(n j:ℤ) from f)
theorem toricMon_exponent (m:Fin h→₀ℕ) (y:Fin h→E):toricMon (exponent m) y=∏i,y i^(m i):=by
  simp [toricMon,exponent]
/-- Every nonzero polynomial in the exponential coordinates with coefficients
rational on the algebraic sheet remains nonzero. The additive freeness
condition concerns integer directions, exactly as for the original base. -/
theorem sheet_algebraic_independence (q:Fin d→K)
    (span:∀x:K,x∈(geom K).closure (range q)) (δ:Fin d→Derivation ℂ E E)
    (coords:∀i j,δ i (algebraMap K E (q j))=if i=j then 1 else 0)
    (z:Fin h→K) (y:Fin h→E) (nz:∀j,y j≠0)
    (free:∀r:Row h,r≠0→Transcendental ℂ (phase r z))
    (chain:∀i j,δ i (y j)=y j*δ i (algebraMap K E (z j))) : AlgebraicIndependent K y := by
  classical
  apply algebraicIndependent_iff.mpr
  intro P vanish
  let I:Type:=↥P.support
  let r (i:I):=exponent i.val
  have li:=sheet_linear_independence q span δ coords (fun i:I=>phase (r i) z)
    (fun i:I=>toricMon (r i) y) (fun i=>toricMon_nz _ nz)
    (by intro i j ne;rw [sub_phase];exact free _ (different (fun e=>ne (Subtype.ext e.symm)))) (by
      intro i j
      rw [mul_comm,←div_eq_iff (toricMon_nz (r j) nz),field_dlog_mon _ _ nz]
      simp [phase,chain,nz])
  have eq:(∑i:I,P.coeff i.val • toricMon (r i) y)=0:=by
    rw [aeval_def,eval₂_eq'] at vanish
    change ∑i:↥P.support,P.coeff i.val • toricMon (exponent i.val) y=0
    simp only [toricMon_exponent,Algebra.smul_def]
    exact (Finset.sum_coe_sort P.support (fun m=>algebraMap K E (P.coeff m)*∏i,y i^m i)).trans vanish
  have all:=Fintype.linearIndependent_iff.mp li (fun i=>P.coeff i.val) eq
  ext m;change P.coeff m=0
  by_cases hm:m∈P.support
  · exact all ⟨m,hm⟩
  · exact notMem_support_iff.mp hm

end EAC.ResultI.StrictCone.Freeze15
end
