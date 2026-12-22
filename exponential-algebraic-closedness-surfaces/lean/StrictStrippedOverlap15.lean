module
public import StrictStratumFrame15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n k : ℕ}
def tailVec (t : Vec (d+1)) : Vec d := fun j => t j.succ

@[simp] theorem tailVec_boundary (y : Vec d) : tailVec (boundaryInclusion d y) = y := funext (fun i => boundaryInclusion_tail y i)

def stripped (C : Rows n (d+1)) (u : Fin n → Vec (d+1) → ℂ) (i : Fin n) (t : Vec (d+1)) :=
  u i t * monMap (remainingOrders C) (tailVec t) i

theorem chartMonomial_factor (C : Rows n (d+1)) (u : Fin n → Vec (d+1) → ℂ)
    (i : Fin n) (t : Vec (d+1)) :
    chartMonomial C u i t = t 0 ^ C i 0 * stripped C u i t := by
  simp only [chartMonomial,stripped,monMap,chi,Fin.prod_univ_succ,remainingOrders,tailVec]
  ring

theorem stripped_trace (C : Rows n (d+1)) (u : Fin n → Vec (d+1) → ℂ) (i : Fin n) (y : Vec d) :
    stripped C u i (boundaryInclusion d y) =
      chartMonomial (remainingOrders C) (fun i => u i ∘ boundaryInclusion d) i y := by
  simp [stripped,chartMonomial]

theorem stripped_continuous (C : Rows n (d+1)) (u : Fin n → Vec (d+1) → ℂ) (i : Fin n)
    (t : Vec (d+1)) (ut : ContinuousAt (u i) t) (tt : Torus (tailVec t)) :
    ContinuousAt (stripped C u i) t :=
  ut.mul ((analytic_monMap_at (remainingOrders C) i (tailVec t) tt).continuousAt.comp
    ((continuous_pi (fun j => continuous_apply j.succ)).continuousAt))

theorem corrected_normal_unit (a b c s h : ℂ) (m : ℤ) (sn : s ≠ 0) (cn : c ≠ 0)
    (eq : (c*s)^m*b = (s^m*a)*h) : b = a*(c⁻¹)^m*h := by
  rw [mul_zpow] at eq
  rw [inv_zpow]
  have hn := zpow_ne_zero m sn
  have hc := zpow_ne_zero m cn
  apply (mul_left_cancel₀ (mul_ne_zero hc hn))
  rw [eq]
  field_simp

/-- Passage to the trace on a divisor is compatible with *different*
local uniformizers. The old units restrict, and the inverse ratio of
normal parameters is the added unit with integral exponent vector ν. -/
theorem intrinsic_stripped_overlap (C D : Rows n (d+1)) (ν : Fin n → ℤ)
    (cC : ∀ i, C i 0 = ν i) (cD : ∀ i, D i 0 = ν i)
    (u v : Fin n → Vec (d+1) → ℂ) (φ : Vec (d+1) → Vec (d+1))
    (A : Rows n k) (h : Fin k → Vec (d+1) → ℂ) (b : Vec (d+1) → ℂ)
    (y : Vec d) (ty : Torus y) (yy : Vec d) (tq : Torus yy)
    (xq : φ (boundaryInclusion d y) = boundaryInclusion d yy)
    (cf : ContinuousAt φ (boundaryInclusion d y)) (cu : ∀ i, ContinuousAt (u i) (boundaryInclusion d y))
    (cv : ∀ i, ContinuousAt (v i) (boundaryInclusion d yy)) (cb : ContinuousAt b (boundaryInclusion d y))
    (bn : b (boundaryInclusion d y) ≠ 0) (ch : ∀ a, ContinuousAt (h a) (boundaryInclusion d y))
    (hn : ∀ a, h a (boundaryInclusion d y) ≠ 0)
    (ratio : ∀ᶠ t in 𝓝 (boundaryInclusion d y), (φ t) 0 = b t * t 0)
    (change : ∀ᶠ t in 𝓝 (boundaryInclusion d y), Torus t → ∀ i,
      chartMonomial D v i (φ t) = gauge A h (chartMonomial C u) i t) :
    ∀ i, chartMonomial (remainingOrders D) (fun i => v i ∘ boundaryInclusion d) i yy =
      gauge (appendOrders ν A)
        (Fin.cons (fun q => (b (boundaryInclusion d q))⁻¹) (fun a => h a ∘ boundaryInclusion d))
        (chartMonomial (remainingOrders C) (fun i => u i ∘ boundaryInclusion d)) i y := by
  intro i
  let z0 := boundaryInclusion d y
  let z1 := boundaryInclusion d yy
  let p (s : ℂ) : Vec (d+1) := Fin.cons s y
  have lp : Tendsto p (𝓝[≠] (0:ℂ)) (𝓝 z0) := by
    apply tendsto_pi_nhds.mpr; intro j; cases j using Fin.cases with
    | zero => simp only [p,z0,Fin.cons_zero,boundaryInclusion_head]; exact tendsto_id.mono_left nhdsWithin_le_nhds
    | succ j => simp [p,z0]
  have eq : (fun s => stripped D v i (φ (p s))) =ᶠ[𝓝[≠] (0:ℂ)] (fun s =>
      stripped C u i (p s) * (b (p s))⁻¹ ^ ν i * monMap A (fun a => h a (p s)) i) := by
    filter_upwards [lp.eventually ratio,lp.eventually change,lp.eventually (cb.tendsto.eventually_ne bn),
      self_mem_nhdsWithin (s:=({0}:Set ℂ)ᶜ)] with s hs hchange bn' sn
    have tor : Torus (p s) := by
      intro j; cases j using Fin.cases with
      | zero => simpa [p] using (show s ≠ 0 from sn)
      | succ j => simpa [p] using ty j
    have hh := hchange tor i
    rw [gauge,chartMonomial_factor,chartMonomial_factor,cC,cD,hs] at hh
    exact corrected_normal_unit _ _ _ _ _ _ (tor 0) bn' hh
  have tt : Torus (tailVec z0) := by simpa [z0] using ty
  have tq' : Torus (tailVec z1) := by simpa [z1] using tq
  have lr := (stripped_continuous C u i z0 (cu i) tt).tendsto.comp lp
  have ll := (stripped_continuous D v i z1 (cv i) tq').tendsto.comp
    (show Tendsto (fun s => φ (p s)) (𝓝[≠] (0:ℂ)) (𝓝 z1) from by change Tendsto _ _ (𝓝 (boundaryInclusion d yy)); rw [←xq]; exact cf.tendsto.comp lp)
  have lb := ((cb.inv₀ bn).zpow₀ (ν i) (.inl (inv_ne_zero bn))).tendsto.comp lp
  have lh := (analytic_monMap_at A i (fun a => h a z0) hn).continuousAt.tendsto.comp
    ((continuousAt_pi.mpr ch).tendsto.comp lp)
  have final := tendsto_nhds_unique ll ((lr.mul lb).mul lh |>.congr' eq.symm)
  change stripped D v i z1 = stripped C u i z0 * _ * _ at final
  rw [←stripped_trace,←show stripped D v i z1 = _ from rfl]
  rw [final]
  simp [gauge,appendOrders,monMap,chi,Fin.prod_univ_succ,z0,stripped_trace,mul_assoc]

end EAC.ResultI.StrictCone
end
