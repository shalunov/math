module
public import WeightedPhysicalFullGerm16
public import WeightedPerturbBanks16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open FullPointNormalization
variable {F G:PhysPlane→ℂ}{p:PhysPlane}
theorem FullPointNormalization.lower_fiber (A:FullPointNormalization F p)(ag:AnalyticAt ℂ G p)(van:G p=0)
    {O:Set PhysPlane}(onb:O∈𝓝 p):
    ∀ᶠs in 𝓝[≠] (0:ℂ), ∃T:Finset PhysPlane,T.card=A.mass G ∧∀x∈T,x∈O ∧ F x=0 ∧ G x=s:=by
  let n(i:Fin A.atlas.size):=(analyticOrderAt (G∘A.branch i) 0).toNat
  let D(i:Fin A.atlas.size):=rootDisc A.atlas.h (A.atlas.e i)
  have zD(i):0∈D i:=mem_ball_self (Real.exp_pos _)
  let U(i):=D i∩A.branch i ⁻¹' O
  have bw(i):Tendsto (A.branch i) (𝓝 0) (𝓝 p):=by simpa only [A.br0] using (A.analytic_br i 0 (zD i)).continuousAt.tendsto
  have nb(i):U i∈𝓝 (0:ℂ):=inter_mem (isOpen_ball.mem_nhds (zD i)) (bw i onb)
  have a(i):AnalyticAt ℂ (G∘A.branch i) 0:=ag.comp_of_eq (A.analytic_br i 0 (zD i)) (A.br0 i)
  have bank(i):∀ᶠs in 𝓝[≠] (0:ℂ),∃u:Fin (n i) ↪ ℂ,∀j,u j∈U i ∧G (A.branch i (u j))=s:=perturb_lower (a i) (nb i)
  filter_upwards [Filter.eventually_all.mpr bank,self_mem_nhdsWithin] with s all sn
  choose u hu using all
  have un(i j):u i j≠0:=by
    intro ez;have t:=(hu i j).2;rw [ez,A.br0,van] at t;exact sn t.symm
  have du(i j):u i j∈D i \ {0}:=⟨(hu i j).1.1,un i j⟩
  exact pack_disjoint n (fun i j=>A.branch i (u i j)) (fun i j k l eq=>(A.separated (du i k) (du j l) eq).1)
    (fun i j k eq=>(u i).injective (A.separated (du i j) (du i k) eq).2) _ (fun i j=>
      ⟨(hu i j).1.2,A.branch_reads i (du i j).1,(hu i j).2⟩)
theorem FullPointNormalization.upper_fiber (A:FullPointNormalization F p)(ag:AnalyticAt ℂ G p)(van:G p=0):
    ∃O:Set PhysPlane,O∈𝓝 p ∧ ∀s:ℂ,s≠0→∀T:Finset PhysPlane,
      (∀x∈T,x∈O∧F x=0∧G x=s)→T.card≤A.mass G:=by
  let n(i:Fin A.atlas.size):=(analyticOrderAt (G∘A.branch i) 0).toNat
  have a(i):AnalyticAt ℂ (G∘A.branch i) 0:=ag.comp_of_eq (A.analytic_br i 0 (mem_ball_self (Real.exp_pos _))) (A.br0 i)
  choose U nb upper using fun i=>perturb_upper (a i) (show (G∘A.branch i) 0=0 by simp [A.br0,van])
  let O:={q|F q=0→q=p ∨ ∃i t,t∈rootDisc A.atlas.h (A.atlas.e i) \ {0} ∧t∈U i ∧A.branch i t=q}
  refine ⟨O,A.complete_germ U nb,?_⟩
  intro s nz T all
  have read(x:T):∃i t,t∈U i ∧ A.branch i t=x.val:=by
    obtain ⟨inO,root,gs⟩:=all x.val x.property
    rcases inO root with atp|⟨i,t,_,mem,hit⟩
    · exact (nz (gs.symm.trans ((congrArg G atp).trans van))).elim
    · exact ⟨i,t,mem,hit⟩
  choose label z mem hit using read
  apply pack_upper T n label z A.branch hit
  intro i B h
  apply upper i s nz
  intro t tm;obtain ⟨x,li,zt⟩:=h t tm
  subst i;subst t
  exact ⟨mem x,by change G (A.branch _ _)=_;rw [hit];exact (all _ x.property).2.2⟩
/-- The full physical divisor multiplicity is independent of the affine
transverse pivot, every root labelling, and the radii used to normalize. -/
theorem full_mass_invariant (A B:FullPointNormalization F p)(ag:AnalyticAt ℂ G p):A.mass G=B.mass G:=by
  by_cases van:G p=0
  · have le(A B:FullPointNormalization F p):A.mass G≤B.mass G:=by
      obtain ⟨O,onb,up⟩:=B.upper_fiber ag van
      obtain ⟨s,⟨⟨T,tc,all⟩,sn⟩⟩:=((A.lower_fiber ag van onb).and self_mem_nhdsWithin).exists
      rw [←tc];exact up s sn T all
    exact le_antisymm (le A B) (le B A)
  · have none(A:FullPointNormalization F p):A.mass G=0:=by
      apply Finset.sum_eq_zero
      intro i _
      have a:AnalyticAt ℂ (G∘A.branch i) 0:=ag.comp_of_eq (A.analytic_br i 0 (mem_ball_self (Real.exp_pos _))) (A.br0 i)
      rw [a.analyticOrderAt_eq_zero.mpr (by simpa [A.br0] using van)];rfl
    exact (none A).trans (none B).symm
theorem fullMass_eq (A:FullPointNormalization F p)(ag:AnalyticAt ℂ G p):fullMass F G p=A.mass G:=by
  rw [fullMass,dif_pos (show Nonempty (FullPointNormalization F p) from ⟨A⟩)];exact full_mass_invariant _ _ ag
end EAC.ResultI.Weighted15.Divisor16
end
