module
public import ECCountOriginalResidualRegion16
public import ECCountCommonJetCharge16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem escape_degree {h ε:ℝ}(hn:0≤h)(ep:0<ε)(C cap d₀:ℕ):
    ∃d:ℕ,d₀≤d ∧ ∀N:ℕ,0<N→∃η:ℝ,0<η∧ (cap:ℝ)*(h*C*N/(d+1)+η)≤N*ε:=by
  obtain ⟨m,mb⟩:=exists_nat_gt (2*(cap:ℝ)*h*C/ε)
  let d:=max m d₀
  have dm:(m:ℝ)≤d:=by exact_mod_cast le_max_left m d₀
  have grade:(cap:ℝ)*(h*C)/(d+1)≤ε/2:=by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [(div_lt_iff₀ ep).mp mb, mul_le_mul_of_nonneg_right dm ep.le]
  refine ⟨d,le_max_right ..,?_⟩;intro N np
  let η:ℝ:=N*ε/(2*((cap:ℝ)+1))
  have qp:0<η:=by dsimp [η];positivity
  refine ⟨η,qp,?_⟩
  have cut:η*(2*((cap:ℝ)+1))=N*ε:=by dsimp [η];field_simp
  have w:(cap:ℝ)*(h*C*N/(d+1))≤(N:ℝ)*(ε/2):=by
    convert mul_le_mul_of_nonneg_left grade (Nat.cast_nonneg N) using 1 <;>ring
  nlinarith
theorem absorb_charge {N cap:ℕ}(np:0<N){bad res:ℝ≥0∞}{h ε η A:ℝ}(ap:0≤A)
    (good:(cap:ℝ)*(h+η)≤(N:ℝ)*ε)(pay:(N:ℝ≥0∞)*bad≤(cap:ℝ≥0∞)*res)
    (low:res≤ENNReal.ofReal ((h+η)*A)):bad≤ENNReal.ofReal (ε*A):=by
  have num:((cap:ℝ)*((h+η)*A))≤(N:ℝ)*(ε*A):=by simpa only [←mul_assoc] using mul_le_mul_of_nonneg_right good ap
  have en:=ENNReal.ofReal_le_ofReal num
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at en
  exact (ENNReal.mul_le_mul_iff_right (a:=(N:ℝ≥0∞)) (by exact_mod_cast np.ne') (by simp)).mp
    (pay.trans ((mul_le_mul_right low _).trans en))
end EAC.ResultI.Weighted15.Divisor16
end
