module
public import WeightedJetContest16
public import WeightedJensenMonomial16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

def jetMass {J:ℕ}(p:Fin (J+1)→ℂ)(t:ℝ)(i:Fin (J+1)):ℝ:=‖p i‖*t^i.val
def heights {J:ℕ}(p:Fin (J+1)→ℂ)(D:ℝ)(i:Fin (J+1)):ℝ:=log ‖p i‖/D
theorem mass_eq_exp {J:ℕ}(p:Fin (J+1)→ℂ){D:ℝ}(hd:0<D)(e:ℝ)(i:Fin (J+1))(ne:p i≠0):
    jetMass p (exp (-e*D)) i=exp (D*score (heights p D) e i):=by
  unfold score heights jetMass;rw [mul_sub,mul_div_cancel₀ _ hd.ne',Real.exp_sub,Real.exp_log (norm_pos_iff.mpr ne)]
  rw [←Real.exp_nat_mul,div_eq_mul_inv,←Real.exp_neg];congr 2 <;> ring

theorem visible_jet (J N:ℕ)(p:Fin (J+1)→ℂ){D:ℝ}(hd:0<D)(a B:ℝ)(ha:0≤a)
    (high:∃j,exp (-B*D)≤‖p j‖)
    (low:∀j:Fin (J+1),j.val<N→‖p j‖<exp (-(B+(J:ℝ)*(a+1))*D)):
    ∃e∈Icc a (a+1),∃k:Fin (J+1),N≤k.val ∧p k≠0 ∧ exp (-B*D)*(exp (-e*D))^J≤jetMass p (exp (-e*D)) k ∧
      exp (-(B+(J:ℝ)*(a+1))*D)≤jetMass p (exp (-e*D)) k ∧
      ∀j,j≠k→jetMass p (exp (-e*D)) j≤exp (-gap J*D)*jetMass p (exp (-e*D)) k:=by
  classical
  obtain ⟨i,hi⟩:=high
  have ni:p i≠0:=norm_pos_iff.mp ((exp_pos _).trans_le hi)
  let A:Finset (Fin (J+1)):=Finset.univ.filter (fun j=>p j≠0)
  have mem(j):j∈A↔p j≠0:=by simp [A]
  obtain ⟨e,he,k,hk,win⟩:=separated_winner J A ⟨i,(mem _).mpr ni⟩ (heights p D) a
  let t:=exp (-e*D)
  have pt:0<t:=exp_pos _
  have small:t≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha.trans he.1)) hd.le)
  have bound (j)(ne:j≠k):jetMass p t j≤exp (-gap J*D)*jetMass p t k:=by
    by_cases jy:p j=0
    · simp [jetMass,jy];positivity
    have h:=win j ((mem _).mpr jy) ne
    rw [show jetMass p t j=_ from mass_eq_exp p hd e j jy,show jetMass p t k=_ from mass_eq_exp p hd e k ((mem _).mp hk),←Real.exp_add]
    apply Real.exp_le_exp.mpr;nlinarith [mul_le_mul_of_nonneg_left h hd.le]
  have top:jetMass p t i≤jetMass p t k:=by
    by_cases z:i=k
    · rw [z]
    exact (bound i z).trans (mul_le_of_le_one_left (by dsimp [jetMass];positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (gap_pos _).le) hd.le)))
  have big:exp (-(B+(J:ℝ)*(a+1))*D)≤jetMass p t k:=by
    apply LE.le.trans _ top
    have ju:(i.val:ℝ)≤J:=by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have pw:exp (-(J*(a+1))*D)≤t^i.val:=by
      dsimp [t];rw [←Real.exp_nat_mul];apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul ju he.2 (ha.trans he.1) (Nat.cast_nonneg J)) hd.le]
    unfold jetMass;calc
      _=exp (-B*D)*exp (-(J*(a+1))*D):=by rw [←Real.exp_add];congr 1;ring
      _≤_:=mul_le_mul hi pw (exp_pos _).le (norm_nonneg _)
  have nk:N≤k.val:=by
    by_contra! bad
    have less:=low k bad
    have m:jetMass p t k≤‖p k‖:=mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ pt.le small)
    linarith
  have frac:exp (-B*D)*t^J≤jetMass p t i:=mul_le_mul hi (pow_le_pow_of_le_one pt.le small (Nat.le_of_lt_succ i.isLt)) (pow_nonneg pt.le _) (norm_nonneg _)
  exact ⟨e,he,k,nk,(mem _).mp hk,frac.trans top,big,bound⟩
end EACJensen16
end
