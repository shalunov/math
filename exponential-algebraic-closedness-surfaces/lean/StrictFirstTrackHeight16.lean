module
public import StrictFirstPhysicalUpper16
public import StrictFirstPencilJoint16
public import ECCountPhysicalNewtonHeight16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.First Wronskian16 Divisor16
variable {n k:ℕ}{V:Set (Point n)}
def unscaledHeight (w:WeightedContact V)(A:Rows k n)(S:Finset (Row k))(ne:S.Nonempty)(t:ℂ)(q:Plane):ℝ:=
  newtonMax S ne (addMap A (jointPhysical w (vecClock (t,q))))
theorem max_phase (w:WeightedContact V)(c:ℂ)(A:Rows k n)(S:Finset (Row k))(ne:S.Nonempty)(t:ℂ)(q:Plane):
    let z:=vecClock (t,q);∃a∈S,unscaledHeight w A S ne t q=(First.phase w c z A a 0).re ∧
      ∀i∈S,(First.phase w c z A i 0).re≤unscaledHeight w A S ne t q:=by
  intro z
  let F:=fun i:Row k=>(lin i (addMap A (jointPhysical w z))).re
  have eq(i:Row k):(First.phase w c z A i 0).re=F i:=by rw [phase_row,line_zero]
  obtain ⟨a,ha,ea⟩:=S.exists_mem_eq_sup' ne F
  exact ⟨a,ha,ea.trans (eq a).symm,fun i hi=>(eq i).le.trans (Finset.le_sup' F hi)⟩
theorem stable_phase (w:WeightedContact V)(c:ℂ)(A:Rows k n)(S:Finset (Row k))(ne:S.Nonempty)(t:ℂ)(q:Plane)
    {i:Row k}(ih:i∈S)(mx:∀j∈S,(First.phase w c (vecClock (t,q)) A j 0).re≤(First.phase w c (vecClock (t,q)) A i 0).re):
    unscaledHeight w A S ne t q=(First.phase w c (vecClock (t,q)) A i 0).re:=by
  obtain ⟨j,jh,e,h⟩:=max_phase w c A S ne t q;exact le_antisymm (e.trans_le (mx j jh)) (h i ih)
theorem track_height (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃s>0,∀R:ℝ,0<R→R≤s→∀S:Finset (Row k),∀ne:S.Nonempty,∃L>0,∀ᶠt:ℂ in 𝓝[≠]0,
      ∀q∈closedBall (planeCenter v) (4*R),|unscaledHeight w A S ne t q|≤L*lineScale w.a t:=by
  obtain ⟨l,lp,col⟩:=first_collar w v vi A ord
  obtain ⟨s,sp,phys⟩:=static_collar v (ball_mem_nhds (Freeze15.center v) lp) (univ_mem (f:=𝓝 ((0:ℂ),imagCenter v)))
  refine ⟨s,sp,?_⟩;intro R rp rs S ne
  obtain ⟨ρ,pp,_,_,rows⟩:=col 0;choose K kp up using rows
  let L:=1+∑i∈S,K i
  have ks:0≤∑i∈S,K i:=Finset.sum_nonneg fun i _=>(kp i).le
  refine ⟨L,by dsimp [L];linarith,?_⟩
  filter_upwards [(time_separation w.pos 0).2.2,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) sp)] with t sz small;intro q qm
  have ins:= (phys (show ‖t‖≤s from (show ‖t‖<s by simpa using small).le) q (closedBall_subset_closedBall (by linarith : 4*R≤9*s) qm)).1
  obtain ⟨a,ha,att,_⟩:=max_phase w 0 A S ne t q
  rw [att];apply (Complex.abs_re_le_norm _).trans
  apply (up a _ ins sz.1 sz.2.1 0 (mem_ball_self (by positivity))).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ka:K a≤∑i∈S,K i:=Finset.single_le_sum (fun i _=>(kp i).le) ha
  dsimp [L];linarith
end EAC.ResultI.Weighted15.Block16
end
