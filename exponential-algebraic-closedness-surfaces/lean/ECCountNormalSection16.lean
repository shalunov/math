module
public import ECCountIrrationalLanding16
public import ECCountQuotientGerm16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
variable {n d:ℕ}{J:Type}[Fintype J]
def NormalSection (W:Set (Point n))(E:J→Set (Point n))(N:Space n→L[ℝ]Space d)(r:Space d):Prop:=
  ∃g:Vec d→Vec n,AnalyticAt ℂ g 0 ∧ N (realVector (g 0))=r ∧
    ∀ᶠw in 𝓝 (0:Vec d),(0,expo (g w))∈W ∧(∀j,(0,expo (g w))∉E j) ∧extendReal N.toLinearMap (g w-g 0)=w

theorem irrational_normal_section {W:Set (Point n)}(cl:ClosedG W)(fixed:∀p∈W,p.1=0)(upper:¬AtLeast W Prod.snd (d+1))
    (E:J→Set (Point n))(ec:∀j,ClosedG (E j))(small:∀j,¬AtLeast (E j) Prod.snd d)
    (N:Space n→L[ℝ]Space d)(U:Set (Space d))(op:IsOpen U)(ne:U.Nonempty)(sp:U⊆N '' Trop W):
    ∃A⊆W,Model A d ∧∀r:Space d,NormalSection A E N r:=by
  classical
  let T:=LinearMap.toMatrix' N.toLinearMap
  have eq:T.mulVecLin=N.toLinearMap:=by apply LinearMap.ext;intro z;exact LinearMap.toMatrix'_mulVec N.toLinearMap z
  have em:T.mulVec=N:=funext (fun z=>LinearMap.toMatrix'_mulVec _ _)
  obtain ⟨A,sub,mod,all⟩:=irrational_landing cl fixed upper E ec small T U op ne (em ▸ sp)
  refine ⟨A,sub,mod,fun r=>?_⟩
  obtain ⟨f,v,an,re,inj,out⟩:=all r
  rw [eq] at inj
  let F:=extendReal N.toLinearMap∘f
  have fa:AnalyticAt ℂ F v:=((extendReal _).analyticAt _).comp an
  obtain ⟨h,ha,left,right⟩:=analytic_inverse_germ fa inj
  let s (z:Vec d):=F v+z
  have sv:s 0=F v:=add_zero _
  have ch:AnalyticAt ℂ (h∘s) 0:=ha.comp_of_eq (analyticAt_const.add analyticAt_id) sv
  have at0:(h∘s) 0=v:=by rw [Function.comp_apply,sv];exact left.self_of_nhds
  refine ⟨f∘h∘s,an.comp_of_eq ch at0,?_,?_⟩
  · change N (realVector (f ((h∘s) 0)))=r;rw [at0];simpa only [em] using re
  have ok:∀ᶠz in 𝓝 (0:Vec d),(0,expo (f ((h∘s) z)))∈A ∧∀i,(0,expo (f ((h∘s) z)))∉E i:=
    (at0 ▸ ch.continuousAt.tendsto).eventually out
  have cs:ContinuousAt s 0:=continuous_const.continuousAt.add continuousAt_id
  have rt:∀ᶠz in 𝓝 (0:Vec d),F ((h∘s) z)=s z:=(sv ▸ cs.tendsto).eventually right
  filter_upwards [ok,rt] with z oz rz
  refine ⟨oz.1,oz.2,?_⟩
  change extendReal N.toLinearMap (f ((h∘s) z)-f ((h∘s) 0))=z
  rw [map_sub,at0];change F ((h∘s) z)-F v=z;rw [rz];exact add_sub_cancel_left _ _

end EAC.ResultI.Phase15
end

