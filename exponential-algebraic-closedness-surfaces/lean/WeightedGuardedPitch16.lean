module
public import WeightedScaleCap16
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Real Set Topology
open scoped Classical
namespace EACJensen16.Raw16
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15
variable {p n b:ℕ}{V:Set (Point n)}
theorem joint_continuous (w:WeightedContact V)(z:Vec 3)(nz:z 0≠0)(an:ContinuousAt w.s (unpack z)):
    ContinuousAt (jointPhysical w) z:=by
  have a:=an.comp (unpack_an z).continuousAt
  have e:addMap w.H=(integralRows w.H).toContinuousLinearMap:=funext fun y=>(integralRows_apply w.H y).symm
  unfold jointPhysical restored
  rw [e]
  apply (integralRows w.H).toContinuousLinearMap.continuous.continuousAt.comp
  apply continuousAt_pi.mpr;intro j
  exact ((continuous_apply j).continuousAt.comp a).div ((continuous_apply (0:Fin 3)).continuousAt.pow _) (pow_ne_zero _ nz)

theorem guarded_pitch (w:WeightedContact V)(v:Vec 2)(inside:v∈w.O)(H:Rows b n)(L:ℕ)
    (ord:∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)(c:Fin b→Fin p):
    ∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),v),IsOpen U ∧ ∀(t:ℂ)(x y:Vec 2),(t,x)∈U→(t,y)∈U→t≠0→‖t‖≤1→
      dist x y≤ε*‖t‖^L→∀q:Vec p,(∀i,q (c i)=addMap H (restored w t y) i)→
          ∀ᶠz in 𝓝 (Fin.cons t x),cap 1 H c q (jointPhysical w) z:=by
  obtain ⟨ε,ep,U,un,op,bd⟩:=scale_cap w v inside H L ord
  obtain ⟨S,ss,so,sh⟩:=_root_.mem_nhds_iff.mp ((w.hol v inside).eventually_analyticAt)
  refine ⟨ε,ep,U∩S,inter_mem un (so.mem_nhds sh),op.inter so,?_⟩
  intro t x y xu yu nz sm d q cq
  have uc:unpack (Fin.cons t x)=(t,x):=by simp [unpack]
  have cont:ContinuousAt (jointPhysical w) (Fin.cons t x):=joint_continuous w _ (by simpa using nz) (uc ▸ (ss xu.2).continuousAt)
  have e:addMap H=(integralRows H).toContinuousLinearMap:=funext fun y=>(integralRows_apply H y).symm
  have inc(i):ContinuousAt (fun z=>shift H c q (jointPhysical w z) i) (Fin.cons t x):=by
    change ContinuousAt (fun z=>addMap H (jointPhysical w z) i-q (c i)) _
    rw [e];exact ((continuous_apply i).continuousAt.comp ((integralRows H).toContinuousLinearMap.continuous.continuousAt.comp cont)).sub continuousAt_const
  have near:∀ᶠz in 𝓝 (Fin.cons t x),∀i,‖shift H c q (jointPhysical w z) i‖<Real.pi:=by
    apply Filter.eventually_all.mpr;intro i
    have at0:‖shift H c q (jointPhysical w (Fin.cons t x)) i‖<Real.pi:=by
      change ‖addMap H (restored w _ _) i-q (c i)‖<_
      rw [cq];simpa [uc] using (lt_trans (bd t x y xu.1 yu.1 nz sm d i) (by linarith [Real.two_le_pi]:1<Real.pi))
    exact (inc i).norm.eventually_lt continuousAt_const at0
  apply near.mono;intro z hz i
  simp only [Nat.cast_one,div_one]
  have h:=lt_of_le_of_lt (Complex.abs_im_le_norm (shift H c q (jointPhysical w z) i)) (hz i)
  exact ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩

theorem physical_exp (H:Rows b n)(c a:Fin b→Fin p)(q:Vec p)(equal:∀i,q (a i)=Complex.exp (q (c i)))(h:Vec n)(i:Fin b):
    q (a i)*Complex.exp (shift H c q h i)=Complex.exp (addMap H h i):=by
  rw [equal,←Complex.exp_add]
  congr 1;unfold shift addMap lin;ring

end EACJensen16.Raw16
end
