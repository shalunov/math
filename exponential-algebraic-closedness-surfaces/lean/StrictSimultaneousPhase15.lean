module
public import StrictPhaseStabilizer15
@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace EAC.ResultI.Phase15
open StrictCone.Freeze15 Return14 Count.HP.Uniform
variable {d a n N:ℕ} {B:Set (Vec a)} {I J:Type}

theorem torEval_rows (A:Rows N n) (θ:Tor n) (q:Row N):
    torEval (toQuot A θ) q=torEval θ (Matrix.vecMul q A):=by
  simp only [torEval,toQuot,Matrix.vecMul,dotProduct,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finset.smul_sum,
    Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]

structure FrozenBank (B:Set (Vec a)) (N:ℕ) (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ)
    (x:Vec (d+1)) (p:ℝ→Vec (d+1)) (L:ℝ→Vec (N+1)) where
  data : ChowData B N
  h : CoordRing B
  order : Fin data.m→ℤ
  unit : Fin data.m→Vec (d+1)→ℂ
  O1 : CoefficientsOn τ data.A data.Q h x order unit
  pivot : Fin data.m
  live : data.A pivot≠0
  s : Vec data.m
  limit : Tendsto (fun t=>ratio (scaledRecord data.w (data.coeffs (τ (p t))) (expV (L t))) pivot) atTop (𝓝 s)

def FrozenBank.diff {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {x:Vec (d+1)} {p:ℝ→Vec (d+1)}
    {L:ℝ→Vec (N+1)} (C:FrozenBank B N τ x p L) (i:Fin C.data.m):Row (N+1):=
  exponentRow C.data.w i-exponentRow C.data.w C.pivot

theorem joint_stabilized_phase [Fintype I] (F:ℝ→Vec n) (G:(I→ℝ)→ℝ→Count.HP.Space n)
    (hf:Curve true G) (x:I→ℝ) (imag:∀t i,G x t i=(F t i).im)
    (pole:∀q:Row n,q≠0→∃j:ℕ,∃c:ℂ,c≠0 ∧Tendsto (fun t:ℝ=>lin q (F t)/(t:ℂ)^(j+1)) atTop (𝓝 c))
    (p:ℝ→Vec (d+1)) (z:Vec (d+1)) (lim:Tendsto p atTop (𝓝 z)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹)
    (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ) (L:ℝ→Vec (N+1)) (C:J→FrozenBank B N τ z p L)
    (A:Rows (N+1) n)
    (residual:∀e i,(C e).s i≠0→∀ᶠ t in atTop,
      (lin ((C e).diff i) (L t)).re= -(lin (Matrix.vecMul ((C e).diff i) A) (F t)).re)
    (target:Tor n):
    ∃R:ℕ→ℝ,Tendsto R atTop atTop ∧∃θ:Tor n,
      Tendsto (fun j=>angle (fun i=>(F (R j) i).im)) atTop (𝓝 θ) ∧
      ∀e y, diagV (scale (toQuot A θ-toQuot A target)) y∈HSupport (C e).data.w (C e).s ↔
        y∈HSupport (C e).data.w (C e).s := by
  obtain ⟨R,rt,θ,agree,converge⟩:=slow_phase_reach F G hf x imag pole target
  refine ⟨R,rt,θ,converge,fun e=>?_⟩
  let c:=C e
  have rows (i:Fin c.data.m) (ni:c.s i≠0):torEval (toQuot A θ) (c.diff i)=torEval (toQuot A target) (c.diff i):=by
    rw [torEval_rows,torEval_rows]
    apply agree
    have small:=transfer_slow c.data c.h τ c.O1 p lim time L c.pivot c.live c.s c.limit i ni
    change IsBigO atTop (fun t=>(lin (c.diff i) (L t)).re) Real.log at small
    apply small.neg_left.congr' _ (EventuallyEq.refl _ _)
    filter_upwards [residual e i ni] with t ht
    rw [ht,neg_neg]
  obtain ⟨s,ns,fixed⟩:=fixed_record c.data.w c.s (toQuot A θ) (toQuot A target) c.pivot rows
  exact support_scale_iff c.data.w c.s _ (fun i=>circleVal_nz _) s ns fixed
end EAC.ResultI.Phase15
end
