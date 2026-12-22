module
public import StrictLeadingRow15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15
variable {d n K:ℕ}

theorem first_row {F:Vec (d+1)→Vec n} {v:Vec d} (P:PrincipalRows F v K) (q:Row n)
    (nr:¬Removable (fun z=>lin q (F z)) (boundaryInclusion d v)):
    ∃k:Fin K,(¬(rowFun q (P.cf k)=ᶠ[𝓝 v] fun _=>0)) ∧∀j<k,rowFun q (P.cf j)=ᶠ[𝓝 v] fun _=>0:=by
  classical
  let S:=Finset.univ.filter (fun k=>¬(rowFun q (P.cf k)=ᶠ[𝓝 v] fun _=>0))
  obtain ⟨j,nj⟩:=exists_row_coefficient P q nr
  have sn:S.Nonempty:=⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nj⟩⟩
  refine ⟨S.min' sn,(Finset.mem_filter.mp (S.min'_mem sn)).2,fun i hi=>?_⟩
  by_contra ne
  exact (not_le.mpr hi) (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))

/-- Countably many nonremovable residual rows on one original meromorphic sheet, with
one common pole bound and one generic imaginary center. All orders are chosen first.
At the final center the units are genuinely holomorphic in ALL variables, so they may
be evaluated on the SAME moving path; independent row-specific centers cannot enter. -/
theorem common_O2_near (v:Fin d→ℝ) (F:Vec (d+1)→Vec n)
    (fp:∀i,FinitePole (fun z=>F z i) (center v))
    (S:Set (Row n)) (unbounded:∀q∈S,¬Removable (fun z=>lin q (F z)) (center v)):
    ∃K:ℕ,∃j:{q:Row n//q∈S}→ℕ,(∀q,j q+1≤K) ∧
      ∀ᶠ b₀ in 𝓝 v,∃ᶠ b in 𝓝 b₀,∀q:{q:Row n//q∈S},∃u,OrderUnit (fun z=>lin q.val (F z)) (center b) (-((j q+1:ℕ):ℤ)) u:=by
  classical
  obtain ⟨K,⟨P⟩⟩:=joint_rows F (imagCenter v) fp
  let I:={q:Row n//q∈S}
  choose k good low using fun q:I=>first_row P q.val (unbounded q.val q.property)
  let v':=imagCenter v
  have anear:∀ᶠ w in 𝓝 v',∀l i,AnalyticAt ℂ (P.cf l i) w:=
    eventually_all.mpr fun l=>eventually_all.mpr fun i=>(P.ac l i).eventually_analyticAt
  obtain ⟨r,rp,near⟩:=Metric.mem_nhds_iff.mp anear
  let f (q:I):Vec d→ℂ:=rowFun q.val (P.cf (k q))
  have ar (q:I):AnalyticOnNhd ℂ (f q) (ball v' r):=fun w hw=>analytic_row _ _ _ (near hw _)
  have freq:=countable_imaginary_near v f rp ar good
  have rnear:∀ᶠ w in 𝓝 (center v),∀i,AnalyticAt ℂ (P.rem i) w:=eventually_all.mpr fun i=>(P.ar i).eventually_analyticAt
  have original:∀ᶠ b in 𝓝 v, (∀i,AnalyticAt ℂ (P.rem i) (center b)) ∧
      ∀ᶠ z in 𝓝 (center b),z 0≠0→∀q:Row n,z 0^K*lin q (F z)=(∑j,z 0^j.val*rowFun q (P.cf j) (tailMap d z))+z 0^K*rowFun q P.rem z:=
    centers_cont.continuousAt.tendsto.eventually (rnear.and P.eqn.eventually_nhds)
  refine ⟨K,fun q=>K-(k q).val-1,fun q=>by dsimp;have := (k q).isLt;omega,?_⟩
  filter_upwards [freq,original.eventually_nhds,(show ∀ᶠ b in 𝓝 v,b∈ball v r from ball_mem_nhds v rp).eventually_nhds] with b₀ freq original inball
  apply freq.mp
  filter_upwards [original,inball] with b hb br hit q
  have wr:=imaginary_mem rp br
  let w:=imagCenter b
  have aa (l:Fin K):AnalyticOnNhd ℂ (rowFun q.val (P.cf l)) (ball v' r):=fun y hy=>analytic_row _ _ _ (near hy l)
  have lower (l:Fin K) (hl:l<k q):rowFun q.val (P.cf l)=ᶠ[𝓝 w] fun _=>0:=by
    filter_upwards [isOpen_ball.mem_nhds wr] with y hy
    exact (aa l).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self rp) (low q l hl) hy
  have g:=(local_row_unit P q.val (k q) (w:=w) (fun l=>aa l w wr) (analytic_row _ _ _ hb.1)
      (hb.2.mono (fun z hz nz=>hz nz q.val)) lower (hit q))
  have ee:K-(k q).val-1+1=K-(k q).val:=by have :=(k q).isLt;omega
  simpa only [ee,w,Freeze15.center] using g
end EAC.ResultI.Phase15
end
