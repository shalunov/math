module
public import WeightedThinMap15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Classical
namespace EAC.ResultI.Weighted15

/-- Imaginary convolution of the delta current of a cone, in an orthogonal
normal/tangent splitting. The positive weight of the cone is a separate scalar. -/
def coneCoefficient {s d:ℕ} (σ:Set (Fin s→ℝ)) (ρ:(Fin s→ℝ)→(Fin d→ℝ)→ℝ≥0∞)
    (ε:ℝ) (t:Fin s→ℝ) (n:Fin d→ℝ):ℝ≥0∞:=((ENNReal.ofReal ε)⁻¹)^d*
      ∫⁻u,if (t-ε • u)∈σ then ρ u (ε⁻¹ • n) else 0

theorem coneCoefficient_le {s d:ℕ} (σ:Set (Fin s→ℝ)) (ρ:(Fin s→ℝ)→(Fin d→ℝ)→ℝ≥0∞)
    {R:ℝ} {M:ℝ≥0∞} (bound:∀u n,ρ u n≤M)
    (supp:∀u n,‖u‖>R → ρ u n=0) (ε:ℝ) (t:Fin s→ℝ) (n:Fin d→ℝ):
    coneCoefficient σ ρ ε t n≤((ENNReal.ofReal ε)⁻¹)^d*(M*volume (closedBall (0:Fin s→ℝ) R)):=by
  classical
  apply mul_le_mul' le_rfl
  calc
    _ ≤ ∫⁻u,(closedBall (0:Fin s→ℝ) R).indicator (fun _=>M) u:=by
      apply lintegral_mono;intro u
      by_cases b:u∈closedBall (0:Fin s→ℝ) R
      · rw [indicator_of_mem b];dsimp only;split <;>simp [bound]
      · rw [indicator_of_notMem b];have hu:R<‖u‖:=by simpa only [mem_closedBall,dist_zero_right,not_le] using b
        simp [supp _ _ hu]
    _ = _:=by simp [lintegral_indicator measurableSet_closedBall]

theorem coneCoefficient_normal_support {s d:ℕ} (σ:Set (Fin s→ℝ))
    (ρ:(Fin s→ℝ)→(Fin d→ℝ)→ℝ≥0∞) {R:ℝ}
    (supp:∀u n,‖n‖>R → ρ u n=0) {ε:ℝ} (ep:0<ε) (t:Fin s→ℝ) (n:Fin d→ℝ) (outside:R*ε<‖n‖):
    coneCoefficient σ ρ ε t n=0:=by
  have high:R<‖ε⁻¹ • n‖:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ep),←div_eq_inv_mul];exact (lt_div_iff₀ ep).mpr outside
  simp [coneCoefficient,supp _ _ high]

/-- True uniform lower bound even on a boundary face. The tangent may be
zero-dimensional. No strict sign is required at the contact t₀. -/
theorem coneCoefficient_lower {s d:ℕ} (σ:Set (Fin s→ℝ)) (ρ:(Fin s→ℝ)→(Fin d→ℝ)→ℝ≥0∞)
    (add:∀x∈σ,∀y∈σ,x+y∈σ) (scale:∀(a:ℝ),0<a→∀x∈σ,a • x∈σ)
    {R c:ℝ} (cp:0<c) (a:Fin s→ℝ) (ar:‖a‖+c≤R) (deep:ball a (2*c)⊆σ)
    {m:ℝ≥0∞} (low:∀u n,‖u‖<R→‖n‖≤R→m≤ρ u n) {t₀:Fin s→ℝ} (ht:t₀∈σ)
    {ε:ℝ} (ep:0<ε) (v:Fin s→ℝ) (kv:‖v‖≤c) (n:Fin d→ℝ) (kn:‖n‖≤R*ε):
    ((ENNReal.ofReal ε)⁻¹)^d*(m*volume (ball (-a) c))≤coneCoefficient σ ρ ε (t₀+ε • v) n:=by
  classical
  apply mul_le_mul' le_rfl
  rw [←show (∫⁻u,(ball (-a) c).indicator (fun _=>m) u)=m*volume (ball (-a) c) from by simp [lintegral_indicator measurableSet_ball]]
  apply lintegral_mono;intro u
  by_cases hu:u∈ball (-a) c
  · rw [indicator_of_mem hu]
    have dist:‖u+a‖<c:=by simpa only [mem_ball,dist_eq_norm,sub_neg_eq_add] using hu
    have dir:v-u∈σ:=by
      apply deep;rw [mem_ball,dist_eq_norm,sub_sub]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have inside:(t₀+ε•v)-ε•u∈σ:=by simpa [smul_sub,add_sub_assoc] using add _ ht _ (scale ε ep _ dir)
    simp only [inside,ite_true,↓reduceIte]
    have small:‖u‖<R:=by
      have h:=norm_sub_le (u+a) a
      rw [add_sub_cancel_right] at h;linarith
    have nh:‖ε⁻¹ • n‖≤R:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ep),←div_eq_inv_mul];exact (div_le_iff₀ ep).mpr kn
    exact low _ _ small nh
  · simp [indicator_of_notMem hu]
end EAC.ResultI.Weighted15
end
