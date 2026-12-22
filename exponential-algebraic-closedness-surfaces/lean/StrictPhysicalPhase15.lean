module
public import StrictActiveLeading15
public import StrictWeightedO215
@[expose] public section
noncomputable section
open Set Filter Topology Matrix
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Rows Return14 Count.HP.Uniform
variable {d n a m N:ℕ} {I J:Type} {B:Set (Vec m)}

theorem to_residual (θ:Tor n):toQuot (residualRows n a) θ=Fin.cons 0 (Fin.append θ 0):=by
  funext i;cases i using Fin.cases with
  | zero=>simp [toQuot,residualRows]
  | succ i=>cases i using Fin.addCases <;> simp [toQuot,residualRows,Pi.single_apply,ite_smul,Finset.sum_ite_eq']

theorem actual_scale (θ φ:Tor n):scale (toQuot (residualRows n a) θ-toQuot (residualRows n a) φ)=
    Fin.cons 1 (Fin.append (scale (θ-φ)) 1):=by
  rw [to_residual,to_residual]
  funext i;cases i using Fin.cases with
  | zero=>simp [scale,circleVal]
  | succ i=>cases i using Fin.addCases <;> simp [scale,circleVal]

/-- The SAME physical residual phase realizes a common diagonal automorphism of all
limiting supports. Its active entries and projective zeroth entry are exactly one.
No assumed survivor-annihilator, saturated basis of an ad hoc phase quotient, or
independently selected sequence of active phases. -/
theorem physical_phase_reach [Fintype I] (F:ℝ→Vec n) (G:(I→ℝ)→ℝ→Count.HP.Space n)
    (hf:Curve true G) (x:I→ℝ) (imag:∀t i,G x t i=(F t i).im)
    (pole:∀q:Row n,q≠0→∃j:ℕ,∃c:ℂ,c≠0 ∧Tendsto (fun t:ℝ=>lin q (F t)/(t:ℂ)^(j+1)) atTop (𝓝 c))
    (p:ℝ→Vec (d+1)) (z:Vec (d+1)) (lim:Tendsto p atTop (𝓝 z)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹)
    (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ) (g:ℝ→Vec a) (C:J→FrozenBank B (n+a) τ z p (fun t=>pulse (F t) (g t)))
    (M:ℕ) (r:Fin a→ℝ) (leading:∀i,Tendsto (fun t:ℝ=>(pulse (F t) (g t) i).re/t^(M+1)) atTop (𝓝 (apex (n:=n) r i)))
    (generic:∀u:Row a,scalarPhase u r=0→u=0) (target:Tor n):
    ∃R:ℕ→ℝ,Tendsto R atTop atTop ∧∃θ:Tor n,
      Tendsto (fun j=>angle (fun i=>(F (R j) i).im)) atTop (𝓝 θ) ∧
      ∀e y, diagV (Fin.cons 1 (Fin.append (scale (θ-target)) (1:Vec a))) y∈HSupport (C e).data.w (C e).s ↔
        y∈HSupport (C e).data.w (C e).s := by
  have residual (e:J) (i:Fin (C e).data.m) (nz:(C e).s i≠0):∀ᶠ t in atTop,
      (lin ((C e).diff i) (pulse (F t) (g t))).re= -(lin (vecMul ((C e).diff i) (residualRows n a)) (F t)).re:=by
    let c:=C e
    have small:=transfer_slow c.data c.h τ c.O1 p lim time _ c.pivot c.live c.s c.limit i nz
    have zero:=active_zero _ small M r leading generic
    exact .of_forall fun t=>pulse_re (c.diff i) (F t) (g t) zero
  simpa only [actual_scale] using joint_stabilized_phase F G hf x imag pole p z lim time τ _ C (residualRows n a) residual target

theorem pole_from_rows (X:Vec (d+1)→Vec N) (A:Rows n N) (y:Vec (d+1)) (p:ℝ→Vec (d+1))
    (lim:Tendsto p atTop (𝓝 y)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹)
    (O2:∀q:Row n,q≠0→∃j:ℕ,∃u,OrderUnit (fun z=>lin (vecMul q A) (X z)) y (-((j+1:ℕ):ℤ)) u):
    ∀q:Row n,q≠0→∃j:ℕ,∃c:ℂ,c≠0 ∧Tendsto (fun t:ℝ=>lin q (addMap A (X (p t)))/(t:ℂ)^(j+1)) atTop (𝓝 c):=by
  intro q nq
  obtain ⟨j,u,h⟩:=O2 q nq
  obtain ⟨nz,lead⟩:=pole_asymptotic _ u y j h p lim time
  refine ⟨j,u y,nz,lead.congr (fun t=>?_ )⟩
  have eq:=congrFun (add_comp (fun _:Fin 1=>q) A (X (p t))) 0
  change lin (vecMul q A) (X (p t))=lin q (addMap A (X (p t))) at eq
  rw [eq]
end EAC.ResultI.Phase15
end
