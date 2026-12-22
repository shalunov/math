module
public import StrictLogPrimitive15
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n r : ℕ}

/-- Standard complex volume on a coordinate space. -/
def stdVolume (r : ℕ) : (Vec r) [⋀^Fin r]→L[ℂ] ℂ :=
  { Matrix.detRowAlternating with cont := continuous_id.matrix_det }

@[simp] theorem stdVolume_apply (v : Fin r → Vec r) : stdVolume r v = Matrix.det v := rfl

def torusDifferential (g : Fin n → Vec d → ℂ) (x : Vec d) : Vec d →L[ℂ] Vec n :=
  ContinuousLinearMap.pi (fun i => (g i x)⁻¹ • fderiv ℂ (g i) x)

def invariantForm (P : Matrix (Fin r) (Fin n) ℂ) (g : Fin n → Vec d → ℂ) (x : Vec d) :
    (Vec d) [⋀^Fin r]→L[ℂ] ℂ :=
  (stdVolume r).compContinuousLinearMap (P.mulVecLin.toContinuousLinearMap.comp (torusDifferential g x))

theorem invariantForm_apply (P : Matrix (Fin r) (Fin n) ℂ) (g : Fin n → Vec d → ℂ)
    (x : Vec d) (v : Fin r → Vec d) : invariantForm P g x v =
    Matrix.det (fun a b => ∑ i, P b i * (fderiv ℂ (g i) x (v a) / g i x)) := by
  change Matrix.det _ = _
  apply congrArg Matrix.det
  ext a b
  simp [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,torusDifferential,div_eq_inv_mul]

/-- The logarithmic differential, including its normalization, is the true
derivative of a single-valued holomorphic primitive throughout some
neighborhood. No global branch of the logarithm is used. -/
theorem torusDifferential_local (g : Fin n → Vec d → ℂ) (p : Vec d)
    (an : ∀ i, AnalyticAt ℂ (g i) p) (nz : ∀ i, g i p ≠ 0) :
    ∃ h : Vec d → Vec n, AnalyticAt ℂ h p ∧
       ∀ᶠ x in 𝓝 p, HasFDerivAt h (torusDifferential g x) x := by
  let b (i : Fin n) (z : Vec d) := (g i p)⁻¹ * g i z
  have aa (i : Fin n) : AnalyticAt ℂ (b i) p := analyticAt_const.mul (an i)
  have b1 (i : Fin n) : b i p = 1 := by simp [b,nz]
  have slit (i : Fin n) : b i p ∈ Complex.slitPlane := (b1 i) ▸ Complex.one_mem_slitPlane
  let h (x : Vec d) (i : Fin n) := Complex.log (b i x)
  refine ⟨h,analyticAt_pi_iff.mpr (fun i => (aa i).clog (slit i)),?_⟩
  have ha := eventually_all.mpr (fun i => (an i).eventually_analyticAt)
  have hs := eventually_all.mpr (fun i => (aa i).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (slit i)))
  filter_upwards [ha,hs] with x hx hz
  apply hasFDerivAt_pi.mpr
  intro i
  have hd := (((hx i).differentiableAt.hasFDerivAt.const_smul (g i p)⁻¹).clog (hz i))
  have ee : (b i x)⁻¹ • ((g i p)⁻¹ • fderiv ℂ (g i) x) = (g i x)⁻¹ • fderiv ℂ (g i) x := by
    rw [smul_smul]
    congr 1
    simp [b,mul_comm,nz]
  change HasFDerivAt (fun y => Complex.log (b i y)) ((g i x)⁻¹ • fderiv ℂ (g i) x) x
  rwa [← ee]

/-- Every constant complex combination of wedges of invariant
logarithmic differentials is closed on the regular torus locus. -/
theorem invariantForm_closed (P : Matrix (Fin r) (Fin n) ℂ) (g : Fin n → Vec d → ℂ) (p : Vec d)
    (an : ∀ i, AnalyticAt ℂ (g i) p) (nz : ∀ i, g i p ≠ 0) : extDeriv (invariantForm P g) p = 0 := by
  obtain ⟨h,ha,locald⟩ := torusDifferential_local g p an nz
  let Q := P.mulVecLin.toContinuousLinearMap
  let b := Q ∘ h
  have ab : AnalyticAt ℂ b p := Q.analyticAt _ |>.comp ha
  have eq : invariantForm P g =ᶠ[𝓝 p] fun x => (stdVolume r).compContinuousLinearMap (fderiv ℂ b x) := by
    filter_upwards [locald] with x hx
    rw [(Q.hasFDerivAt.comp x hx).fderiv]
    rfl
  rw [eq.extDeriv_eq]
  have hd := extDeriv_pullback (ω:=fun _ : Vec r => stdVolume r) (f:=b)
    (differentiableAt_const _) ab.contDiffAt le_top
  refine hd.trans ?_
  ext v
  simp [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]

end EAC.ResultI.StrictCone
end
