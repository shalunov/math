module
public import StrictAngularBridge15
public import ClipSegment14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Asymptotics
namespace EAC.ResultI.Phase15
open Count Count.HP Count.HP.Uniform
variable {b:Bool} {I:Type} {n d:ℕ}
theorem scalar_phase_form {F:(I→ℝ)→ℝ→Space n} (hf:Curve b F) (q:Row n) :
    MapR b (fun x t=>scalarPhase q (F x t)) := by
  intro α U x t y hx ht hy
  apply Ruled.plug_curve hf hx ht (fun a v=> scalarPhase q v=y a)
  apply Uniform.eq _ (old hy n)
  let w:=freshV b U n
  have s:=Expr.sum Finset.univ (fun a j=>(q j:ℂ)*(Local.readV a.2 j:ℂ))
    (fun j=>(Expr.const (b:=b) (U:=extra U n) (q j:ℂ)).mul (w j))
  simpa only [T,scalarPhase,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast] using s

theorem curve_smooth_tail [Fintype I] (un:Scalar b) {F:(I→ℝ)→ℝ→Space n} (hf:Curve b F) (x:I→ℝ) :
    ∃U:ℝ, ContinuousOn (F x) (Ioi U) := by
  have ev (i:Fin n):∀ᶠ t in atTop,DifferentiableAt ℝ (fun s=>F x s i) t:=
    away_tail (regular un (F:=fun x t=>F x t i) (hf i)) x
  obtain ⟨U,hu⟩:=eventually_atTop.mp (eventually_all.mpr ev)
  refine ⟨U,fun t ht=>ContinuousAt.continuousWithinAt ?_⟩
  exact continuousAt_pi.mpr (fun i=>(hu t ht.le i).continuousAt)

/-- First abstract phase-reach assembly: for the actual selected complex path F, every
nonzero quotient character has a pole and its real part grows at most logarithmically.
Definability is needed only of its coordinate imaginary parts. All smoothness, monotonicity,
oscillatory estimates, full Haar limit, and common-scale phase lifts follow. -/
theorem actual_phase_reach [Fintype I] (un:Scalar b) (F:ℝ→Vec n)
    (G:(I→ℝ)→ℝ→Space n) (hf:Curve b G) (x:I→ℝ) (imag:∀t i,G x t i=(F t i).im)
    (A:Rows d n) (ind:∀q:Row d,q≠0→Matrix.vecMul q A≠0)
    (pole:∀q:Row n,q≠0→∃j:ℕ,∃c:ℂ,c≠0 ∧Tendsto (fun t:ℝ=>lin q (F t)/(t:ℂ)^(j+1)) atTop (𝓝 c))
    (logb:∀q:Row d,(fun t=>(lin (Matrix.vecMul q A) (F t)).re)=O[atTop] Real.log)
    (target:Tor n) :
    ∃R:ℕ→ℝ,Tendsto R atTop atTop ∧∃θ:Tor n,toQuot A θ=toQuot A target ∧
        Tendsto (fun j=>angle (fun i=>(F (R j) i).im)) atTop (𝓝 θ) := by
  let phase (t:ℝ):=angle (G x t)
  let p (t:ℝ):=toQuot A (phase t)
  obtain ⟨U,gu⟩:=curve_smooth_tail un hf x
  have hc:ContinuousOn p (Ioi U):=((torQuot_continuous A).comp angle_continuous).comp_continuousOn gu
  have cancel (q:Row d) (nz:q≠0):Tendsto (dyadicMean (fun t=>UnitAddTorus.mFourier q (p t))) atTop (𝓝 0):=by
    let h:=Matrix.vecMul q A
    obtain ⟨j,c,live,lead⟩:=pole h (ind q nz)
    obtain ⟨_,nonreal,il⟩:=imaginary_lead (fun t=>lin h (F t)) j live lead (logb q)
    have eq (t):scalarPhase h (G x t)=(lin h (F t)).im:=by rw [im_lin,show G x t=(fun i=>(F t i).im) from funext (imag t)]
    simp_rw [←eq] at il
    have avg:=(definable_cancellation un (F:=fun z t=>scalarPhase h (G z t)) (scalar_phase_form hf h) x j nonreal il).2
    have form (t):UnitAddTorus.mFourier q (p t)=wave (fun t=>scalarPhase h (G x t)) t:=by
      rw [show p t=toQuot A (angle (G x t)) from rfl,toQuot_angle,char_angle,combine_rows]
      rfl
    simpa only [form] using avg
  have hits:=fun e ep=>weyl_reach p U hc cancel (toQuot A target) e ep
  obtain ⟨R,rt,θ,hit,lim⟩:=lift_reaching phase (toQuot A) (torQuot_continuous A) _ hits
  exact ⟨R,rt,θ,hit,lim.congr (fun j=>congrArg angle (funext (imag (R j))))⟩
end EAC.ResultI.Phase15
end
