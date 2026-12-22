module
public import WeightedFiniteChargeCosts16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}{x y:Fin k→R}
/-- Simultaneous common exponential cost, independent of the point, of all finite
prior-charged polynomials for one fixed choice of width. -/
theorem simultaneous_cost {I:Type}[Fintype I](B:DifferentialLeaf R)(z:Fin b→R)(F:I→LaurentRing (T B.L) b)(H:ℝ)(hp:0≤H):
    ∃A>0,∀ᶠD:ℝ in atTop,∀(p:OldArc x y)(s:ℂ),(∀i,‖p.η s (z i)‖≤H*D)→
      ∀j,GoodAt B (F j) p s D→‖valF B z (F j) p s‖≤exp (A*D):=by
  classical
  choose C pos ok using fun j=>form_cost (x:=x) (y:=y) B z (F j) H hp
  let A:=1+∑j,C j
  have dom(i):C i≤A:=by dsimp [A];linarith [Finset.single_le_sum (f:=C) (s:=Finset.univ) (fun i _=>(pos i).le) (Finset.mem_univ i)]
  refine ⟨A,by dsimp [A];linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _=>(pos i).le)],?_⟩
  filter_upwards [Filter.eventually_all.mpr ok,eventually_gt_atTop (0:ℝ)] with D all hd
  intro p s xx j good;exact (all j p s good xx).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (dom j) hd.le))
theorem valF_hol (B:DifferentialLeaf R)(z:Fin b→R)(P:LaurentRing (T B.L) b)(p:OldArc x y){s:ℂ}
    (all:∀v:R,AnalyticAt ℂ (fun w=>p.η w v) s)(ne:∀a∈P.coeff.support,p.poly (displayTime B (P.coeff a)).den s≠0):
    AnalyticAt ℂ (valF B z P p) s:=by
  have polynomial(Q:R[X]):AnalyticAt ℂ (p.poly Q) s:=by
    induction Q using Polynomial.induction_on' with
    | add u v hu hv=>rw [show p.poly (u+v)=p.poly u+p.poly v by funext s;exact Polynomial.eval₂_add _ _];exact hu.add hv
    | monomial n c=>rw [show p.poly (monomial n c)=(fun s=>p.η s c*p.clock^n) by funext s;exact Polynomial.eval₂_monomial ..];exact (all c).mul analyticAt_const
  exact Finset.analyticAt_fun_sum _ (fun a ha=>((polynomial _).div (polynomial _) (ne a ha)).mul ((all _).cexp))
theorem hol_of_good (B:DifferentialLeaf R)(z:Fin b→R)(P:LaurentRing (T B.L) b)(p:OldArc x y){s:ℂ}(D:ℝ)
    (all:∀v:R,AnalyticAt ℂ (fun w=>p.η w v) s)(h:GoodAt B P p s D):AnalyticAt ℂ (valF B z P p) s:=
  valF_hol B z P p all (fun a ha=>norm_ne_zero_iff.mp (ne_of_gt ((exp_pos _).trans_le (h a ha).2)))
end EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
end
