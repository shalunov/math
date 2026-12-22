module
public import StrictLeadingCenter16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.OrdLift16 StrictCone.Freeze15
variable {d n:ℕ}

theorem sum_tests {J I:Type} [Countable J] [Countable I] (v:WeightCone d)
    (f:I→Vec d→ℂ) {r:ℝ} (rp:0<r) (ar:∀i,AnalyticOnNhd ℂ (f i) (ball (imagCenter v) r))
    (nz:∀i,¬(f i=ᶠ[𝓝 (imagCenter v)]fun _=>0))
    (g:J→WeightCone d→ℂ) {s:ℝ} (sp:0<s) (ag:∀j,AnalyticOnNhd ℝ (g j) (ball v s))
    (ng:∀j,¬(g j=ᶠ[𝓝 v]fun _=>0)):
    ∀ᶠ w in 𝓝 v,∃ᶠ b in 𝓝 w,(∀i,f i (imagCenter b)≠0) ∧ ∀j,g j b≠0:=by
  let F:I⊕J→WeightCone d→ℂ:=Sum.elim (fun i=>f i∘imagCenter) g
  have an (q):AnalyticOnNhd ℝ (F q) (ball v (min r s)):=by
    rcases q with i|j
    · intro w ww
      have wr:=imaginary_mem rp ((ball_subset_ball (min_le_left r s)) ww)
      exact (((ar i _ wr).restrictScalars (𝕜:=ℝ))).comp (analytic_imagCenter w)
    exact (ag j).mono (ball_subset_ball (min_le_right r s))
  have live (q):¬(F q=ᶠ[𝓝 v] fun _=>0):=by
    rcases q with i|j
    · intro vanish;exact nz i (imaginary_germ v (ar i _ (mem_ball_self rp)) vanish)
    exact ng j
  filter_upwards [countable_real_near v F (lt_min rp sp) an live] with w near
  exact near.mono fun b good=>⟨fun i=>good (.inl i),fun j=>good (.inr j)⟩

theorem common_O2_real_tests {J:Type} [Countable J] (v:Fin d→ℝ) (F:Vec (d+1)→Vec n)
    (fp:∀i,FinitePole (fun z=>F z i) (center v))
    (S:Set (Row n)) (unbounded:∀q∈S,¬Removable (fun z=>lin q (F z)) (center v))
    (g:J→WeightCone d→ℂ) {s:ℝ} (sp:0<s) (ag:∀j,AnalyticOnNhd ℝ (g j) (ball v s))
    (ng:∀j,¬(g j=ᶠ[𝓝 v]fun _=>0)):
    ∃K:ℕ,∃j:{q:Row n//q∈S}→ℕ,(∀q,j q+1≤K) ∧
      ∀ᶠ b₀ in 𝓝 v,∃ᶠ b in 𝓝 b₀,(∀j,g j b≠0) ∧ ∀q:{q:Row n//q∈S},∃u,OrderUnit (fun z=>lin q.val (F z)) (center b) (-((j q+1:ℕ):ℤ)) u:=by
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
  have freq:=sum_tests v f rp ar good g sp ag ng
  have rnear:∀ᶠ w in 𝓝 (center v),∀i,AnalyticAt ℂ (P.rem i) w:=eventually_all.mpr fun i=>(P.ar i).eventually_analyticAt
  have original:∀ᶠ b in 𝓝 v, (∀i,AnalyticAt ℂ (P.rem i) (center b)) ∧
      ∀ᶠ z in 𝓝 (center b),z 0≠0→∀q:Row n,z 0^K*lin q (F z)=(∑j,z 0^j.val*rowFun q (P.cf j) (tailMap d z))+z 0^K*rowFun q P.rem z:=
    centers_cont.continuousAt.tendsto.eventually (rnear.and P.eqn.eventually_nhds)
  refine ⟨K,fun q=>K-(k q).val-1,fun q=>by dsimp;have := (k q).isLt;omega,?_⟩
  filter_upwards [freq,original.eventually_nhds,(show ∀ᶠ b in 𝓝 v,b∈ball v r from ball_mem_nhds v rp).eventually_nhds] with b₀ freq original inball
  apply freq.mp
  filter_upwards [original,inball] with b hb br pair
  refine ⟨pair.2,fun q=>?_⟩
  have hit:=pair.1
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

