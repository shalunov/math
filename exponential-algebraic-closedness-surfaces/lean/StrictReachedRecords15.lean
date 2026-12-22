module
public import StrictSlowPhase15
@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped Asymptotics
namespace EAC.ResultI.Phase15
open StrictCone.Freeze15 Return14
variable {d a n:ℕ} {B:Set (Vec a)}
theorem transfer_slow (c:ChowData B n) (h:CoordRing B) (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ)
    {x:Vec (d+1)} {order:Fin c.m→ℤ} {u:Fin c.m→Vec (d+1)→ℂ}
    (O1:CoefficientsOn τ c.A c.Q h x order u) (p:ℝ→Vec (d+1)) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹) (L:ℝ→Vec (n+1)) (k:Fin c.m) (pivot:c.A k≠0) (s:Vec c.m)
    (frozen:Tendsto (fun t=>ratio (scaledRecord c.w (c.coeffs (τ (p t))) (expV (L t))) k) atTop (𝓝 s))
    (i:Fin c.m) (surv:s i≠0) :exponentRow c.w i-exponentRow c.w k∈slowRows L := by
  have co:=tendsto_pi_nhds.mp frozen i
  simp only [ratio,exp_scaled,ChowData.coeffs] at co
  have nz:c.A i≠0:=by
    intro eq
    simp only [eq,map_zero,zero_div,zero_mul] at co
    exact surv (tendsto_nhds_unique co tendsto_const_nhds)
  have hg:=(surviving_pair_log _ _ _ _ x _ _ (O1.2 i nz) (O1.2 k pivot) p lim time
    (fun t=>weightForm c.w i (L t)) (fun t=>weightForm c.w k (L t)) (s i) surv co).2
  apply hg.congr_left
  intro t
  simp [lin,weightForm,sub_mul,Finset.sum_sub_distrib]
theorem transfer_tail (F:ℝ→Vec n) {q:Row (n+1)} (hq:q∈slowRows (fun t=>Fin.cons 0 (F t))) :
    Fin.tail q∈slowRows F := by
  change (fun t=>(lin q (Fin.cons 0 (F t))).re)=O[atTop] Real.log at hq
  apply hq.congr_left;intro t;simp [lin,Fin.sum_univ_succ,Fin.tail]
end EAC.ResultI.Phase15
end
