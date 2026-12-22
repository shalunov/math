module
public import WeightedOrbitNormalization16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
structure DiscAtlas (F:ℂ × ℂ → ℂ)(b c:ℂ) where
  size:ℕ
  nonempty:0<size
  h:ℝ
  R:ℝ
  Rpos:0<R
  e:Fin size→ℕ
  epos:∀i,0<e i
  f:Fin size→ℂ→ℂ
  analytic:∀i,AnalyticOnNhd ℂ (f i) (rootDisc h (e i))
  center:∀i,f i 0=c
  actual:∀i t,t∈rootDisc h (e i)→f i t∈closedBall c R ∧ F (b+t^(e i),f i t)=0
  distinct:∀i j z w,z∈rootDisc h (e i) \ {0}→w∈rootDisc h (e j) \ {0}→
    parametrization (f i) b (e i) z=parametrization (f j) b (e j) w→i=j ∧ z=w
  total:∀w∈punctDisc b (Real.exp h),∀z∈closedBall c R,F (w,z)=0→
    ∃i t,t∈rootDisc h (e i) \ {0} ∧ parametrization (f i) b (e i) t=(w,z)
theorem positive_degree_near {F:ℂ × ℂ → ℂ}{c b:ℂ}{r R:ℝ}{U:Set ℂ}(op:IsOpen U)
    (rp:0<r)(lt:r<R)(an:AnalyticOnNhd ℂ F (U ×ˢ closedBall c R))
    (gap:∀w∈U,∀z∈closedBall c R,z∉ball c r→F (w,z)≠0)(hb:b∈U)(z0:F (b,c)=0):
    ∀ᶠw in 𝓝 b,(rootBank F c R w).Nonempty:=by
  have mc:c∈rootBank F c R b:=(bank_exact rp lt an gap hb c).mpr ⟨mem_closedBall_self (rp.trans lt).le,z0⟩
  have hc:=Finset.card_pos.mpr ⟨c,mc⟩
  have d:=bank_card_le_degree (fun a (ha:a∈closedBall c R)=>(an (b,a) ⟨hb,ha⟩).comp (analyticAt_const.prod analyticAt_id))
  have db:(zeroPolynomial F c R b).natDegree>0:=hc.trans_le d
  filter_upwards [degree_local op rp lt an gap hb] with w same
  by_contra! emp
  have ez:rootBank F c R w=∅:=emp
  have val:zeroPolynomial F c R w=1:=by unfold zeroPolynomial;change ∏i∈rootBank F c R w,_=1;rw [ez];simp
  rw [val,Polynomial.natDegree_one] at same;omega
theorem original_disc_atlas {F:ℂ × ℂ → ℂ}{b c:ℂ}(an:AnalyticAt ℂ F (b,c))
    (zero:F (b,c)=0)(nz:¬ (fun z=>F (b,z)) =ᶠ[𝓝 c] (fun _=>0)):Nonempty (DiscAtlas F b c):=by
  obtain ⟨r,R,rp,lt,U,op,hb,aa,gap,cen⟩:=centered_collar an nz
  obtain ⟨V,ne,vo,vb⟩:=_root_.mem_nhds_iff.mp (positive_degree_near op rp lt aa gap hb zero)
  let D:=U∩V
  have dp:IsOpen D:=op.inter vo
  have db:b∈D:=⟨hb,vb⟩
  have da:=aa.mono (prod_mono (show D⊆U from inter_subset_left) (Subset.rfl (s:=closedBall c R)))
  have dg:=fun w (hw:w∈D)=>gap w hw.1
  obtain ⟨ρ,pos,sm,N,card,cov⟩:=prepared_cover dp rp lt da dg db
  let h:=Real.log ρ
  have expR:Real.exp h=ρ:=Real.exp_log pos
  have incl:punctDisc b (Real.exp h) ⊆ D:=fun w hw=>sm ((expR ▸ hw).1)
  have cc:∀w∈punctDisc b (Real.exp h),(rootBank F c R w).card=N:=by simpa only [expR] using card
  let S:=physicalBank F c R b h
  have cv:IsCoveringMap (graphProj S):=by change IsCoveringMap (graphProj (fun w:punctDisc b (Real.exp h)=>rootBank F c R w.val));rw [expR];exact cov
  let X:=clockLifts b h S
  let a:=halfAnchor h
  let w:=clockMap b h a
  letI : Finite X:=Finite.of_equiv _ (readEquiv cv a).symm
  letI : Fintype (Orbit S):=Fintype.ofFinite _
  have oNE:Nonempty (Orbit S):=by
    obtain ⟨z,zm⟩:=ne (incl w.2).2
    exact ⟨orbitOf ((readEquiv cv a).symm ⟨z,zm⟩)⟩
  let I:=Orbit S
  let N':=Fintype.card I
  let list:Fin N'≃I:=(Fintype.equivFin I).symm
  choose f af mf f0 act inj using fun i:I=>fill_original_lift dp rp lt da dg cen db incl cc cv (rep i)
  refine ⟨⟨N',Fintype.card_pos_iff.mpr oNE,h,R,rp.trans lt,fun i=>ramification (rep (list i)),fun i=>positive_ramification cv _,fun i=>f (list i),fun i=>af _,fun i=>f0 _,fun i=>act _,?_,?_⟩⟩
  · intro i j z w hz hw eq
    have sym:=orbit_of_overlap cv (mf _) (mf _) hz hw eq
    rw [orbit_rep,orbit_rep] at sym
    have same:i=j:=list.injective sym;subst j;exact ⟨rfl,inj _ hz hw eq⟩
  · intro q hq z hz van
    have zm:z∈S ⟨q,hq⟩:=(bank_exact rp lt da dg (incl hq) _).mpr ⟨hz,van⟩
    obtain ⟨i,t,ht,hit⟩:=orbit_cover cv f mf ⟨q,hq⟩ z zm
    obtain ⟨j,rfl⟩:=list.surjective i
    exact ⟨j,t,ht,hit⟩
end EAC.ResultI.Weighted15.Divisor16
end
