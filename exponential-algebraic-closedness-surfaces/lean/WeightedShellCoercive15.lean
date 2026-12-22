module
public import WeightedExceptionalDirections15
@[expose] public section
noncomputable section
namespace EAC.ResultI.Weighted15

def shellKappa (β a:ℝ):ℝ:=(β*a-2)/(1+a)

theorem shell_gap {β a:ℝ} (bp:0<β) (lb:2/β≤a) :
    0≤shellKappa β a ∧ shellKappa β a<β ∧
    β-shellKappa β a=(β+2)/(1+a) := by
  have low:0≤a:=(by positivity:0≤2/β).trans lb
  have nz:1+a≠0:=by linarith
  have e:β-shellKappa β a=(β+2)/(1+a):=by unfold shellKappa;field_simp;ring
  refine ⟨div_nonneg (by have := (div_le_iff₀ bp).mp lb;linarith) (by linarith),?_,e⟩
  have g:0<(β+2)/(1+a):=by positivity
  linarith

/-- Exact determinant of the radial scalar multiplier, and its UNIFORM
positive lower bound throughout the full allowed ramp. -/
theorem shell_det {β a d:ℝ} (bp:0<β) (lb:2/β≤a) (dp:0≤d) (du:d≤1/(4*(β+2))) :
    let k:=shellKappa β a
    (β-k)*(a*(1+k)-d)-(1+k+d/2)^2 = 1+k-(β+1)*d-d^2/4 ∧
      1/2 ≤ (β-k)*(a*(1+k)-d)-(1+k+d/2)^2 := by
  let k:=shellKappa β a
  obtain ⟨kp,kl,eg⟩:=shell_gap bp lb
  have low:0≤a:=(by positivity:0≤2/β).trans lb
  have ek:k*(1+a)=β*a-2:=div_mul_cancel₀ _ (by linarith)
  have x:(β-k)*a=2+k:=by linarith
  have eq:(β-k)*(a*(1+k)-d)-(1+k+d/2)^2=1+k-(β+1)*d-d^2/4:=by
    linarith [congrArg (fun h:ℝ=>h*(1+k)) x]
  have du':= (le_div_iff₀ (by positivity:0<4*(β+2))).mp du
  have h: (β+1)*d ≤ 1/4:=by nlinarith
  have d1:d≤1:=by nlinarith [mul_nonneg bp.le dp]
  have d2:d^2≤1:=by nlinarith [sq_nonneg (1-d),mul_nonneg (by linarith:0≤1-d) (by linarith:0≤1+d)]
  exact ⟨eq,eq ▸ (by change (1:ℝ)/2≤1+k-(β+1)*d-d^2/4;dsimp only [k] at *;linarith)⟩

theorem shell_psd_lower {β a d E C F:ℝ} (bp:0<β) (lb:2/β≤a)
    (dp:0≤d) (du:d≤1/(4*(β+2))) (en:0≤E) (fn:0≤F) (psd:C^2≤E*F) :
    let k:=shellKappa β a
    (1+a)/(2*(β+2))*F ≤ (β-k)*E+(2*(1+k)+d)*C+(a*(1+k)-d)*F := by
  let k:=shellKappa β a
  let B:=β-k
  let q:=1+k+d/2
  obtain ⟨kp,kl,eg⟩:=shell_gap bp lb
  have pos:0<B:=sub_pos.mpr kl
  have low:0≤a:=(by positivity:0≤2/β).trans lb
  have coef:(1+a)/(2*(β+2))=1/(2*B):=by
    change _=1/(2*(β-shellKappa β a));rw [eg];field_simp
  have det:1/2≤B*(a*(1+k)-d)-q^2:=(shell_det bp lb dp du).2
  have qpos:0≤B^2*E+2*B*q*C+q^2*F:=by
    rcases eq_or_lt_of_le fn with eq|fp
    · have cz:C=0:=by rw [←eq,mul_zero] at psd;nlinarith [sq_nonneg C]
      rw [←eq,cz];simp;positivity
    · apply nonneg_of_mul_nonneg_left (b:=F) _ fp
      nlinarith [sq_nonneg (B*C+q*F), mul_nonneg (sq_nonneg B) (sub_nonneg.mpr psd)]
  change _ ≤ B*E+(2*(1+k)+d)*C+(a*(1+k)-d)*F
  rw [coef,one_div_mul_eq_div,div_le_iff₀ (by positivity : 0<2*B)]
  dsimp only [q] at qpos det
  nlinarith [mul_nonneg (sub_nonneg.mpr det) fn]
end EAC.ResultI.Weighted15
end
