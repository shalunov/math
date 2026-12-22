module
public import StrictSmoothFormSplit16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Density EAC.Tropical
variable {d n:ℕ} {W:Set (Point n)} {L:Layout W d}
theorem patch_dilate (H:Finset (Cut d))(σ:Code H){a:ℝ}(ap:0<a)(v:WeightCone d):
    a • v∈patch H σ ↔ v∈patch H σ:=by
  have reg:regular H (a • v) ↔ regular H v:=by
    constructor
    · exact fun h f hf nz=>h f hf (by rw [map_smul,nz,smul_zero])
    · exact fun h f hf=>by rw [map_smul,smul_eq_mul];exact mul_ne_zero ap.ne' (h f hf)
  have lab:label H (a • v)=label H v:=by
    funext j;unfold label;simp only [map_smul, smul_eq_mul,mul_pos_iff_of_pos_left ap]
  exact and_congr reg (congrArg (fun y=>y=σ) lab |> Eq.to_iff)

theorem raw_dilate (B:Rate n→L[ℝ]Rate d)(Q:Rate n→L[ℝ]ℝ×ℝ)(H:Finset (Cut d))(σ:Code H)(τ:(ℝ×ℝ)→ℝ)(m ε a:ℝ)(ap:0<a)(z:Rate n):
    Density.raw B Q (patch H σ) τ m (a*ε) (a • z)=(a^2)⁻¹*Density.raw B Q (patch H σ) τ m ε z:=by
  have sinv:(a*ε)⁻¹*a=ε⁻¹:=by rw [mul_inv_rev, mul_assoc,inv_mul_cancel₀ ap.ne',mul_one]
  unfold Density.raw;rw [map_smul,patch_dilate _ _ ap]
  split
  · rw [map_smul,smul_smul,sinv];ring
  · simp

theorem Catalogue.coefficient_dilate (C:Catalogue L)(i:Occupied C.occ)(Q:Rate n→L[ℝ]ℝ×ℝ)(ε a:ℝ)(ap:0<a)(z:Rate n):
    C.coefficient i Q (a*ε) (a • z)=(a^2)⁻¹*C.coefficient i Q ε z:=by
  unfold coefficient coeff;rw [←integral_const_mul]
  apply integral_congr_ae;filter_upwards with u
  rw [show a • z-(a*ε) • u=a • (z-ε • u) by rw [smul_sub,smul_smul],raw_dilate _ _ _ _ _ _ _ _ ap];ring
end EAC.ResultI.StrictCone.Newton16
end
