module
public import WeightedWeakApprox15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Extension of the genuine limiting current to the non-differentiable
absolute-value multiplier by its order-zero norm. No domination hypothesis
on the individual singular fibers, or relation of the two widths, is needed. -/
theorem wall_current_abs_limit {S:Set (Vec (n+1))} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec (n+1)→Vec ((r+1)+1)) (cl:CycleClosed S π) (p q:Fin r→Normal14.BP (n+1))
    (A:I→Vec (n+1)→L[ℂ]ℂ) (B:J→Vec (n+1)→L[ℂ]ℂ) (h:Vec (n+1)→ℂ) (hs:Smooth h) (hh:HasCompactSupport h)
    (a b:ℕ→ℝ) (ap:∀m,0<a m) (bp:∀m,0<b m) (al:Tendsto a atTop (𝓝 0)) (bl:Tendsto b atTop (𝓝 0)):
    Tendsto (fun m=>leviAction S π p q (fun y=>timeAbs y*h y) (wall A (a m)) (wall B (b m))) atTop
      (𝓝 (wallCurrent S π p q (fun y=>timeAbs y*h y) A B)):=by
  let f:=fun y=>timeAbs y*h y
  let H:=fun j:ℕ=>fun y=>absWall (width j) y*h y
  let L:=fun j=>wallCurrent S π p q (H j) A B
  let F:=fun a b=>leviAction S π p q f (wall A a) (wall B b)
  have sm (j):Smooth (H j):=(absWall_smooth _).mul hs
  have hc (j):HasCompactSupport (H j):=hh.mul_left
  obtain ⟨C,cn,bd⟩:=abs_test_approximation pr up π cl p q A B h hs.continuous hh
  let E:=fun j=>width j*C
  have el:Tendsto E atTop (𝓝 0):=by simpa [E] using width_lim.mul_const C
  have all (x y:ℕ→ℝ) (xp:∀m,0<x m) (yp:∀m,0<y m) (xl:Tendsto x atTop (𝓝 0)) (yl:Tendsto y atTop (𝓝 0)):
      ∃P:ℂ,Tendsto (fun m=>F (x m) (y m)) atTop (𝓝 P) ∧ ∀j,dist P (L j)≤E j:=by
    apply weak_approx_complete _ (fun j m=>leviAction S π p q (H j) (wall A (x m)) (wall B (y m))) L E el
    · intro j;exact wall_current_limit S pr up π cl p q _ (sm _) (hc _) A B x y xp yp xl yl
    · intro j;filter_upwards [xl.eventually (gt_mem_nhds zero_lt_one),yl.eventually (gt_mem_nhds zero_lt_one)] with m xm ym
      rw [dist_comm,dist_eq_norm];exact bd _ _ _ (xp _) xm.le (yp _) ym.le (width_pos _)
  obtain ⟨P,pl,pc⟩:=all width width width_pos width_pos width_lim width_lim
  obtain ⟨Q,ql,qc⟩:=all a b ap bp al bl
  have eq:wallCurrent S π p q f A B=P:=pl.limUnder_eq
  rw [show (fun y=>timeAbs y*h y)=f from rfl,eq,weak_approx_uniq L E el pc qc];exact ql
end EAC.ResultI.Weighted15.Fan
end
