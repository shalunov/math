module
public import ProjectiveEndsProjectors16
public import ProjectiveEndsRegular16
public import ProjectiveEndsFinitePivot16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Pivot15.Ends
open Weighted15 Weighted15.BiProjective16 Normal14 Return14
variable {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {n m:ℕ} {V:Set (Point n)}
theorem regular_finite_slow (a:Fin n)(B:Rows m n)(y:Fin (n+1)→A)
    (rep:∀τ:A→ₐ[ℂ]ℂ,τ∘y∈totalChart V a)(unit:y a.succ=1)
    (Q:Ideal A)[Q.IsPrime](sm:y 0∈Q)(sn:y 0≠0)
    (reg:∀i,∃z:Localization.AtPrime Q,z*algebraMap A _ (y 0)=algebraMap A _ (∑j,(B i j:A)*y j.succ)):
    (atInfinity (addClosure V) (graphPoint B)\slowInfinity n m).Nonempty:=by
  let b:=fun i=>∑j,(B i j:A)*y j.succ
  obtain ⟨σ,mem,ω,ok,lim,v,conv⟩:=regular_escape Q (y 0) sm sn b reg
  let x:=fun k (i:Fin n)=>ω k (y i.succ)/ω k (y 0)
  have inside (k):x k∈addClosure V:=finite_pivot_point a (ω k∘y) (rep _) (ok k)
  have nz:Tendsto (fun k=>ω k (y 0)) along (𝓝[≠] (0:ℂ)):=tendsto_nhdsWithin_iff.mpr
    ⟨(mem _ sm) ▸ lim (y 0),Eventually.of_forall (fun i=>ok i)⟩
  have esc:Tendsto (fun k=>‖x k‖) along atTop:=by
    apply tendsto_atTop_mono (f:=fun k=>‖(ω k (y 0))⁻¹‖) _ (tendsto_norm_inv_nhdsNE_zero_atTop.comp nz)
    intro k
    have id:x k a=(ω k (y 0))⁻¹:=by simp [x,unit,one_div]
    exact id ▸ norm_le_pi_norm (x k) a
  have read (k):addMap B (x k)=fun i=>ω k (b i)/ω k (y 0):=by
    funext i;change (∑j,(B i j:ℂ)*(ω k (y j.succ)/ω k (y 0)))=ω k (∑j,(B i j:A)*y j.succ)/ω k (y 0)
    simp only [map_sum,map_mul,map_intCast,Finset.sum_div,mul_div_assoc]
  exact finite_slow_point _ _ B x inside esc v (conv.congr (fun i=>(read i).symm))
end EAC.ResultI.Pivot15.Ends
end
