module
public import WeightedSingularStokes15
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped Classical BigOperators
namespace EAC.ResultI.Weighted15.Fan
variable {I V:Type*} [Fintype I] [Nonempty I] [NormedAddCommGroup V] [NormedSpace ℝ V]

def terms (A:I→V→L[ℝ]ℝ) (ε:ℝ) (x:V) (i:I):ℝ:=Real.exp (A i x/ε)
def partition (A:I→V→L[ℝ]ℝ) (ε:ℝ) (x:V):ℝ:=∑i,terms A ε x i
def weights (A:I→V→L[ℝ]ℝ) (ε:ℝ) (x:V) (i:I):ℝ:=terms A ε x i/partition A ε x
def potential (A:I→V→L[ℝ]ℝ) (ε:ℝ) (x:V):ℝ:=ε*Real.log (partition A ε x)
def mean (A:I→V→L[ℝ]ℝ) (ε:ℝ) (x:V):V→L[ℝ]ℝ:=∑i,weights A ε x i • A i

theorem partition_pos (A:I→V→L[ℝ]ℝ) (ε:ℝ) (x:V):0<partition A ε x:=by
  apply Finset.sum_pos; · exact fun i _=>Real.exp_pos _
  exact Finset.univ_nonempty
theorem weights_pos (A:I→V→L[ℝ]ℝ) (ε:ℝ) (x:V) (i:I):0<weights A ε x i:=
  div_pos (Real.exp_pos _) (partition_pos A ε x)
theorem weights_sum (A:I→V→L[ℝ]ℝ) (ε:ℝ) (x:V):∑i,weights A ε x i=1:=by
  simp only [weights,←Finset.sum_div];exact div_self (partition_pos A ε x).ne'
theorem weights_le_one (A:I→V→L[ℝ]ℝ) (ε:ℝ) (x:V) (i:I):weights A ε x i≤1:=by
  rw [←weights_sum A ε x];exact Finset.single_le_sum (fun j _=>(weights_pos A ε x j).le) (Finset.mem_univ _)

theorem potential_bounds (A:I→V→L[ℝ]ℝ) {ε:ℝ} (ep:0<ε) (x:V) (m:I) (maximal:∀j,A j x≤A m x):
    A m x≤potential A ε x ∧ potential A ε x≤A m x+ε*Real.log (Fintype.card I):=by
  have lo:terms A ε x m≤partition A ε x := by
    unfold partition;exact Finset.single_le_sum (fun j _=>show 0≤terms A ε x j from (Real.exp_pos _).le) (Finset.mem_univ m)
  have hi:partition A ε x≤(Fintype.card I:ℝ)*terms A ε x m:=by
    calc _≤∑j:I,terms A ε x m:=Finset.sum_le_sum fun j _=>Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (maximal j) ep.le)
         _=_:=by simp
  have low:=Real.log_le_log (Real.exp_pos _) lo
  have high:=Real.log_le_log (partition_pos A ε x) hi
  simp only [terms,Real.log_exp] at low
  rw [terms,Real.log_mul (by exact_mod_cast Fintype.card_ne_zero) (Real.exp_pos _).ne',Real.log_exp] at high
  constructor
  · exact (div_le_iff₀' ep).mp low
  · unfold potential
    calc _≤ε*(Real.log (Fintype.card I)+A m x/ε):=mul_le_mul_of_nonneg_left high ep.le
         _=_:=by field_simp;ring

theorem terms_d (A:I→V→L[ℝ]ℝ) (ε:ℝ) (x:V) (i:I):
    HasFDerivAt (fun y=>terms A ε y i) ((terms A ε x i/ε) • A i) x:=by
  have h:=((A i).hasFDerivAt (x:=x) |>.mul_const ε⁻¹).exp
  simpa [terms,div_eq_mul_inv,smul_smul,mul_comm,mul_left_comm,mul_assoc] using h

theorem partition_d (A:I→V→L[ℝ]ℝ) {ε:ℝ} (ep:0<ε) (x:V):
    HasFDerivAt (partition A ε) ((partition A ε x/ε) • mean A ε x) x:=by
  have h:=HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _=>terms_d A ε x i)
  convert h using 1 <;> try rfl
  dsimp [mean];rw [Finset.smul_sum];apply Finset.sum_congr rfl;intro i _
  rw [smul_smul,weights];congr 1;field_simp [(partition_pos A ε x).ne']

theorem potential_d (A:I→V→L[ℝ]ℝ) {ε:ℝ} (ep:0<ε) (x:V):
    HasFDerivAt (potential A ε) (mean A ε x) x:=by
  have h:=((partition_d A ep x).log (partition_pos A ε x).ne').const_mul ε
  convert h using 1 <;> try rfl
  rw [smul_smul,smul_smul,show ε*(partition A ε x)⁻¹*(partition A ε x/ε)=1 by field_simp [(partition_pos A ε x).ne',ep.ne'],one_smul]

theorem weights_d (A:I→V→L[ℝ]ℝ) {ε:ℝ} (ep:0<ε) (x:V) (i:I):
    HasFDerivAt (fun y=>weights A ε y i) ((weights A ε x i/ε) • (A i-mean A ε x)) x:=by
  have dh:=(hasDerivAt_inv (partition_pos A ε x).ne').comp_hasFDerivAt x (partition_d A ep x)
  have h:=(terms_d A ε x i).fun_mul dh
  convert h using 1 <;> try rfl
  ext v
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,Function.comp_apply,smul_eq_mul]
  dsimp [weights]
  field_simp [(partition_pos A ε x).ne',ep.ne']
  <;> ring
end EAC.ResultI.Weighted15.Fan
end
