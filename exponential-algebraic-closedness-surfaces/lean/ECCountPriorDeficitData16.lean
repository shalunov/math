module
public import ECCountSharpDiscEnvelope16
@[expose] public section
noncomputable section
open Set Filter Metric Real Polynomial Topology
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}{x y:Fin k→R}
theorem prior_deficit_data (B:DifferentialLeaf R)(z:Fin b→R)(W:R[X])(P:LaurentRing (T B.L) b)
    (jet:PriorJet x y B z P W):∃N>0,∃m:ℕ,∃up lo:Finset R[X],0∉lo ∧
    ∀p:OldArc x y,Mero.D (p.readM W)=1→∀r L D:ℝ,0<r→0≤L→0≤D→
    (∀s∈closedBall (0:ℂ) (2*r),markGood up lo p s D ∧(∀i,‖p.η s (z i)‖≤L) ∧ (∀c:R,AnalyticAt ℂ (fun w=>p.η w c) s))→
    ∃a∈P.coeff.support,let H:=(p.η 0 (weightArg z a)).re
      let f:=fun s=>(exp (-H):ℂ)*valF B z P p s
      (∀i∈P.coeff.support,(p.η 0 (weightArg z i)).re≤H) ∧
      AnalyticOnNhd ℂ f (closedBall 0 (2*r)) ∧
      (∃j:Fin N,1/(2*((N:ℝ)^2+1)*((exp D)^(m+2))^2)<‖iteratedDeriv j.val f 0‖) ∧
      (∀s∈closedBall (0:ℂ) (r/(2*(spanMax P*L+1))),‖f s‖≤P.coeff.support.card*(exp D)^2*exp 1):=by
  classical
  obtain ⟨N,np,J,cut,guard,cn,gn,m,M,run⟩:=jet
  let up:=numerators B P ∪ (Finset.univ.image fun i=>(M i).1) ∪ (Finset.univ.image fun i=>(M i).2)
  let lo:=insert cut (insert guard (denominators B P))
  have clean:0∉lo:=by simp only [lo,Finset.mem_insert];rintro (a|a|a);exact cn a.symm;exact gn a.symm;exact den_ok B P a
  refine ⟨N,np,m,up,lo,clean,?_⟩
  intro p speed r L D rp lp dp hv
  have h0:=(hv 0 (mem_closedBall_self (by positivity))).1
  have good(s)(hs:s∈closedBall (0:ℂ) (2*r)):GoodAt B P p s D:=by
    apply prior_of_marks
    · intro h hi;apply (hv s hs).1.1;simp [up,hi]
    · intro h hi;apply (hv s hs).1.2;simp [lo,hi]
  have cn':p.readC cut≠0:=norm_ne_zero_iff.mp ((exp_pos _).trans_le (h0.2 cut (by simp [lo]))).ne'
  obtain ⟨_,i,hmax,j,hj⟩:=run p cn' speed (exp D) (one_le_exp dp) (by rw [one_div,←exp_neg];exact h0.2 _ (by simp [lo]))
    (fun i=>⟨h0.1 _ (by simp [up]),h0.1 _ (by simp [up])⟩)
  refine ⟨(J i).val,(J i).property,?_⟩;intro H f
  have cap(a)(ha:a∈P.coeff.support):(p.η 0 (weightArg z a)).re≤H:=by
    let j:=J.symm ⟨a,ha⟩
    simpa only [j,Equiv.apply_symm_apply] using hmax j
  refine ⟨cap,?_,⟨j,?_⟩,?_⟩
  · intro s hs;exact analyticAt_const.fun_mul (hol_of_good B z P p D (hv s hs).2.2 (good s hs))
  · simpa only [f,H,val_eq] using hj
  · apply EACJensen16.normalized_envelope P.coeff.support (fun a=>p.scalar (displayTime B (P.coeff a))) (fun a s=>p.η s (weightArg z a)) rp
    · dsimp [spanMax];positivity
    · positivity
    · intro a ha s hs;exact (hv s (ball_subset_closedBall hs)).2.2 _
    · intro a ha s hs
      apply (weight_norm p z a s L (hv s (ball_subset_closedBall hs)).2.1).trans
      apply mul_le_mul_of_nonneg_right _ lp
      exact Finset.single_le_sum (f:=fun v:Row b=>∑i,‖(v i:ℂ)‖) (fun _ _=>by positivity) ha
    · intro a ha s hs;apply scalar_bound _ _ _ _ (exp_pos D) ((good s (ball_subset_closedBall hs) a ha).1)
      rw [←exp_neg];exact (good s (ball_subset_closedBall hs) a ha).2
    · exact cap
end EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
end
