module
public import WeightedClockDisplays16
public import Mathlib.RingTheory.Localization.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock
variable {S K E:Type}[CommRing S][IsDomain S][Field K][Field E]
variable {g:S→+*K}
open BigOperators Finset
/-- One prior polynomial guard controls *all* rational entries simultaneously;
upper marks have no nonvanishing requirement. Its exponent is explicit. -/
theorem finite_read_bound {N:ℕ}(a:Fin N→K)(P:∀v:K,Display g v):
    ∃guard:S,guard≠0 ∧∃marks:Fin N→S×S,
      ∀(φ:S→+*ℂ)(T:ℝ),1≤T→1/T≤‖φ guard‖→
      (∀i,‖φ (marks i).1‖≤T ∧ ‖φ (marks i).2‖≤T)→∀i,‖(P (a i)).read φ‖≤T^(N+2):=by
  classical
  let d:Fin N→S:=fun i=>(P (a i)).den
  let h:=∏i,d i
  refine ⟨h,Finset.prod_ne_zero_iff.mpr (fun i _=>(P (a i)).den_ne),fun i=>((P (a i)).num,d i),?_⟩
  intro φ T tb lb caps i
  have tp:0<T:=lt_of_lt_of_le zero_lt_one tb
  have normprod:‖φ h‖=∏j,‖φ (d j)‖:=by rw [show φ h=∏j,φ (d j) from map_prod φ d _];exact norm_prod _ _
  have dp(j):0<‖φ (d j)‖:=by
    by_contra! z
    have nn:‖φ (d j)‖=0:=le_antisymm z (norm_nonneg _)
    have bad:‖φ h‖=0:=by rw [normprod];exact Finset.prod_eq_zero (Finset.mem_univ j) nn
    rw [bad] at lb;exact (one_div_pos.mpr tp).not_ge lb
  have bound:(∏j∈(Finset.univ.erase i),‖φ (d j)‖)≤T^N:=calc
    _≤∏_j∈(Finset.univ.erase i),T:=Finset.prod_le_prod₀ (fun j _=>norm_nonneg _) (fun j _=>(caps j).2)
    _≤T^N:=by simp only [Finset.prod_const];apply pow_le_pow_right₀ tb;exact (Finset.card_le_univ _).trans (by simp)
  rw [normprod,←Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at lb
  have hp:(1:ℝ)≤‖φ (d i)‖*T^(N+1):=by
    have hh:=((div_le_iff₀ tp).mp lb).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (norm_nonneg _)) tp.le)
    simpa only [pow_succ,mul_assoc] using hh
  rw [Display.read,norm_div];apply (div_le_iff₀ (dp i)).mpr
  calc _ ≤ T:=(caps i).1
       _ ≤ T*(‖φ (d i)‖*T^(N+1)):=by simpa using mul_le_mul_of_nonneg_left hp tp.le
       _ = T^(N+2)*‖φ (d i)‖:=by ring

end EAC.ResultI.Weighted15.Leaf16.Spread
end
