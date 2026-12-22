module
public import ECCountIrrationalLanding16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
variable {n d:ℕ}
def AngleSupply (A:Set (Point n))(N:Matrix (Fin d) (Fin n) ℝ):Prop:=
  ∀(r:Space d)(l:ℕ→ℕ),Tendsto l atTop atTop→
    ∃Q:Set (Space d),0<volume Q ∧∀z∈Q,∃φ:ℕ→ℕ,Tendsto φ atTop atTop ∧∃y:ℕ→Vec n,
    (∀ᶠi in atTop,(0,y i)∈A ∧(realRowsAt N (l (φ i))).mulVec (logvec (y i))=r) ∧
    Tendsto (fun i=>(realRowsAt N (l (φ i))).mulVec (argvec (y i))) atTop (𝓝 ((2*Real.pi)•z))
theorem choose_cloud {W:Set (Point n)}(cl:ClosedG W)(fixed:∀p∈W,p.1=0)(upper:¬AtLeast W Prod.snd (d+1))
    (N:Matrix (Fin d) (Fin n) ℝ)(U:Set (Space d))(op:IsOpen U)(ne:U.Nonempty)(sp:U⊆N.mulVec '' Trop W):
    ∃A⊆W,Model A d ∧AngleSupply A N:=by
  obtain ⟨A,sub,mod,s⟩:=physical_angle_cloud cl fixed upper (fun j:Empty=>j.elim) (fun j=>j.elim) (fun j=>j.elim) N U op ne sp
  refine ⟨A,sub,mod,fun r l lt=>?_⟩
  obtain ⟨Q,pos,cloud⟩:=s r l lt
  refine ⟨Q,pos,fun z hz=>?_⟩
  obtain ⟨φ,pt,y,good,ang⟩:=cloud z hz
  exact ⟨φ,pt,y,good.mono (fun _ h=>⟨h.1,h.2.2⟩),ang⟩

theorem AngleSupply.marked {A:Set (Point n)}{N:Matrix (Fin d) (Fin n) ℝ}
    (cloud:AngleSupply A N)(mod:Model A d)(fixA:∀p∈A,p.1=0)
    {J:Type}[Fintype J](f:J→Vec n→ℂ)(fp:∀j,Poly (f j))(fl:∀j,∃p∈A,f j p.2≠0):
    ∀r:Space d,∃g:Vec d→Vec n,∃v:Vec d,AnalyticAt ℂ g v ∧N.mulVec (realVector (g v))=r ∧
      Function.Injective (fderiv ℂ (extendReal N.mulVecLin∘g) v) ∧
      ∀ᶠw in 𝓝 v,(0,expo (g w))∈A ∧∀j,f j (expo (g w))≠0:=by
  classical
  have poly(i):Poly (marks f i):=by cases i with | inl j=>exact .x j | inr j=>exact fp j
  have active(i):∃x∈A,marks f i x.2≠0:=by
    cases i with
    | inl a=>obtain ⟨p,hp⟩:=mod.irred.1;exact ⟨p,hp,mod.closed.1 p hp a⟩
    | inr j=>exact fl j
  obtain ⟨C,cover⟩:=global_signed_gen mod (marks f) poly active
  let M(i:ℕ):Space n→L[ℝ]Space d:=(realRowsAt N i).mulVecLin.toContinuousLinearMap
  let D:=N.mulVecLin.toContinuousLinearMap
  have mt:Tendsto M atTop (𝓝 D):=realRowsAt_converges N
  obtain ⟨l,lm,bank⟩:=atlas_nonescape C M D mt
  intro r
  obtain ⟨Q,pos,pts⟩:=cloud r l lm.tendsto_atTop
  have scale:QuasiMeasurePreserving (fun z:Space d=>(2*Real.pi)•z) volume volume:=
    Measure.quasiMeasurePreserving_smul volume (by positivity)
  obtain ⟨z,zq,reg⟩:=Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne' (ae_restrict_of_ae (scale.ae (bank r)))
  obtain ⟨φ,pt,y,good,di⟩:=pts z zq
  have hy:∀ᶠ i in atTop,(0,y i)∈A ∧ Torus (y i):=good.mono (fun i h=>⟨h.1,mod.closed.1 _ h.1⟩)
  have dr:Tendsto (fun i=>(M∘l) (φ i) (logvec (y i))) atTop (𝓝 r):=
    tendsto_const_nhds.congr' (good.mono (fun i h=>h.2.symm))
  obtain ⟨c,hc,⟨R⟩⟩:=compact_chart_run C cover (M∘l) (mt.comp lm.tendsto_atTop) pt y hy dr di
  obtain ⟨g,v,an,real,_,inj,out⟩:=reg c hc R
  refine ⟨g,v,an,real,inj,?_⟩
  filter_upwards [out] with w good
  obtain ⟨p,hp,eq⟩:=good.1
  exact ⟨(show p=(0,expo (g w)) from Prod.ext (fixA _ hp) eq) ▸ hp,good.2⟩

end EAC.ResultI.Phase15
end

