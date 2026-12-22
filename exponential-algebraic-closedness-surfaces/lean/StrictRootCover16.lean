module
public import StrictKummerDescent16
public import StrictNormalizedCharts15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone
variable {d:ℕ}
abbrev Eqn (d:ℕ):=Polynomial (BP d)
def tube (P:Eqn d) (b:Vec d→Vec d):Set (Vec d × ℂ):=
  {x|x.1∈closedBall 0 1 ∧ height P (b x.1,x.2)=0}
def rho {P:Eqn d} {b:Vec d→Vec d} (q:tube P b):Vec d:=q.val.1
theorem rho_cont {P:Eqn d} {b:Vec d→Vec d}:Continuous (@rho _ P b):=continuous_fst.comp continuous_subtype_val
theorem compact_tube (P:Eqn d) (mon:P.Monic) (b:Vec d→Vec d) (ct:Continuous b):IsCompact (tube P b) := by
  have hc:Continuous (fun z:Vec d × ℂ=>height P (b z.1,z.2)):=
    (continuous_iff_continuousAt.mpr fun z=>(analytic_height P z).continuousAt).comp
    ((ct.comp continuous_fst).prodMk continuous_snd)
  choose B bound using fun j=>(isCompact_closedBall (0:Vec d) 1).exists_bound_of_continuousOn
    (((continuous_iff_continuousAt.mpr fun x=>(polynomial_analytic (P.coeff j) x).continuousAt).comp ct).continuousOn)
  let M:NNReal:=(Finset.range P.natDegree).sup fun j=>(B j).toNNReal
  refine ((isCompact_closedBall (0:Vec d) 1).prod (isCompact_closedBall (0:ℂ) (M+1:NNReal))).of_isClosed_subset
    ((isClosed_closedBall.preimage continuous_fst).inter (isClosed_eq hc continuous_const)) ?_
  intro q hq;refine ⟨hq.1,?_⟩
  let Q:=spec P (b q.1)
  have qm:Q.Monic:=mon.map _
  have h:‖q.2‖₊<Q.cauchyBound:=IsRoot.norm_lt_cauchyBound qm.ne_zero hq.2
  rw [mem_closedBall_zero_iff]
  apply NNReal.coe_le_coe.mpr (h.le.trans _)
  rw [cauchyBound,qm.leadingCoeff,nnnorm_one,div_one,show Q.natDegree=P.natDegree from mon.natDegree_map _]
  apply add_le_add_left;apply Finset.sup_le;intro i hi
  apply le_trans _ (Finset.le_sup (f:=fun i=>(B i).toNNReal) hi)
  change ‖(spec P (b q.1)).coeff i‖₊≤_;rw [spec,coeff_map]
  exact NNReal.coe_le_coe.mp ((bound i q.1 hq.1).trans (Real.le_coe_toNNReal _))

theorem punctured_ball {z:Vec d} (hz:z∈punctured d):z∈ball 0 1:=
  mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr (fun i=>mem_ball_zero_iff.mp (hz i).1))
theorem punctured_open (d:ℕ):IsOpen (punctured d):=by
  have e:punctured d=Set.pi univ (fun _=>Branch.disk 1):=by ext x;simp [punctured]
  rw [e];exact isOpen_set_pi finite_univ (fun _ _=>isOpen_ball.inter isClosed_singleton.isOpen_compl)

theorem rho_finite (P:Eqn d) (mon:P.Monic) (b:Vec d→Vec d) (x:Vec d):
    ((@rho _ P b) ⁻¹' {x}).Finite := by
  have fin:({z:ℂ|(spec P (b x)).eval z=0}).Finite:=finite_setOfPred_isRoot (mon.map _).ne_zero
  let g (q:tube P b):=q.val.2
  apply Set.Finite.of_finite_image (s:=(@rho _ P b ⁻¹' {x})) (f:=g)
  · apply fin.subset;rintro _ ⟨q,hq,rfl⟩
    change rho q=x at hq;rw [←hq];exact q.2.2
  intro q h r j s;exact Subtype.ext (Prod.ext (h.trans j.symm) s)

/-- Covering property and finiteness for the *actual algebraic root relation*
over the punctured multidisc, after any analytic base map avoiding ramification. -/
theorem root_cover_local (P:Eqn d) (mon:P.Monic) (b:Vec d→Vec d) (ct:Continuous b) (ab:AnalyticOnNhd ℂ b (punctured d))
    (reg:∀x∈punctured d,∀y,(spec P (b x)).eval y=0→(spec P (b x)).derivative.eval y≠0) :
    IsCoveringMapOn (@rho _ P b) (punctured d) := by
  letI:=isCompact_iff_compactSpace.mp (compact_tube P mon b ct)
  apply IsCoveringMapOn.of_isLocalHomeomorphOn rho_cont
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  have openAt (q:tube P b) (inside:rho q∈punctured d):𝓝 (rho q)≤map rho (𝓝 q):=by
    intro s hs
    obtain ⟨ε,pos,within⟩:=Metric.mem_nhds_iff.mp (mem_map.mp hs)
    have near:∀ᶠ z in 𝓝 (rho q),∃c,(spec P (b z)).eval c=0 ∧ dist q.val.2 c<ε:=
      ct.continuousAt.tendsto.eventually (roots_near_specialization P mon (b (rho q)) q.val.2 q.2.2 ε pos)
    filter_upwards [near,ball_mem_nhds (rho q) pos,isOpen_ball.mem_nhds (punctured_ball inside)] with z hz near qin
    obtain ⟨c,hc,hd⟩:=hz
    let p:tube P b:=⟨(z,c),ball_subset_closedBall qin,hc⟩
    suffices p∈rho ⁻¹' s from this
    apply within;change max (dist z (rho q)) (dist c q.val.2)<ε;exact max_lt near (by rwa [dist_comm])
  intro q inside
  let V (z:Vec d × ℂ):=height P (b z.1,z.2)
  have an:AnalyticAt ℂ V (q.val.1,q.val.2):=(analytic_height P _).comp
    (((ab q.val.1 inside).comp analyticAt_fst).prod analyticAt_snd)
  obtain ⟨g,ag,eq,sol,unique⟩:=analytic_simple_branch an q.2.2 ((spec P (b (rho q))).hasDerivAt _)
    (reg _ inside _ q.2.2)
  have equal:∀ᶠ p:tube P b in 𝓝 q,g (rho p)=p.val.2:=
    (continuous_subtype_val.continuousAt.tendsto.eventually unique).mono fun p hp=>hp p.2.2
  let U:=interior {p:tube P b|g (rho p)=p.val.2}∩rho ⁻¹' punctured d
  have op:IsOpen U:=isOpen_interior.inter ((punctured_open d).preimage rho_cont)
  refine ⟨U,op.mem_nhds ⟨mem_interior_iff_mem_nhds.mpr equal,inside⟩,
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨rho_cont.comp continuous_subtype_val,?_,IsOpenMap.of_nhds_le ?_⟩⟩
  · intro x y he;apply Subtype.ext;apply Subtype.ext;apply Prod.ext he
    have ex:g (rho x.val)=x.val.val.2:=interior_subset (s:={p:tube P b| g (rho p)=p.val.2}) x.2.1
    have ey:g (rho y.val)=y.val.val.2:=interior_subset (s:={p:tube P b| g (rho p)=p.val.2}) y.2.1
    exact ex.symm.trans ((congrArg g he).trans ey)
  intro x;change 𝓝 (rho x.val)≤map (rho ∘ Subtype.val) (𝓝 x)
  rw [←Filter.map_map,op.isOpenEmbedding_subtypeVal.map_nhds_eq]
  exact openAt x.val x.2.2

theorem root_cover (P:Eqn d) (mon:P.Monic) (b:Vec d→Vec d) (ab:∀x,AnalyticAt ℂ b x)
    (reg:∀x∈punctured d,∀y,(spec P (b x)).eval y=0→(spec P (b x)).derivative.eval y≠0) :
    IsCoveringMapOn (@rho _ P b) (punctured d) :=
  root_cover_local P mon b (continuous_iff_continuousAt.mpr fun z=>(ab z).continuousAt) (fun z _=>ab z) reg

end EAC.ResultI.Toric16.Kummer
end
