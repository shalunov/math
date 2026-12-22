module
public import StrictWeightedDiffuseWall16
public import WeightedSupportTest15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- A nonzero true mixed current meets every nonempty affine principal open,
at a point simultaneously maximizing BOTH pairs with jointly dominant normals. -/
theorem dense_of_true_current {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ)
    (live:∃h:Vec n→ℂ,Smooth h ∧ HasCompactSupport h ∧
      wallCurrent S (fun x i=>eval x (P i)) emptyRows emptyRows h A B≠0)
    (f:Normal14.BP n) (non:∃x∈S,eval x f≠0):∃x∈goodContacts S A B,eval x f≠0:=by
  obtain ⟨h,hs,hk,nh⟩:=live
  obtain ⟨ν,finite,eq,null⟩:=diffuse_surface_wall pr up P dom A B
  letI:=finite
  by_contra! miss
  let Z: Set (Vec n):={x|eval x f=0}
  have zc:IsClosed Z:=isClosed_eq f.continuous_eval continuous_const
  have incl:ν.support⊆Z:=by
    intro x xs;by_contra outside
    obtain ⟨g,gs,gk,area,_,pos⟩:=support_test ν xs (zc.isOpen_compl.mem_nhds outside)
    let t:=fun x=>(g x:ℂ)
    have ts:Smooth t:=Complex.ofRealCLM.contDiff.comp gs
    have tk:HasCompactSupport t:=gk.comp_left Complex.ofReal_zero
    have sub:tsupport t⊆tsupport g:=closure_mono (fun x (hx:(g x:ℂ)≠0) hz=>hx (by simp [hz]))
    have away:tsupport t⊆(goodContacts S A B)ᶜ:=fun x hx xc=>area (sub hx) (miss x xc)
    have z:=good_support_test pr up (fun x i=>eval x (P i)) A B t ts.continuous tk away
    have iden:=eq t ts tk
    rw [z,mul_zero] at iden
    have inter:Complex.ofReal (∫x,g x ∂ν)=0:=by rw [←integral_complex_ofReal];exact iden.symm
    exact (ne_of_gt pos) (Complex.ofReal_eq_zero.mp inter)
  have outside:∀ᵐ x ∂ν,x∉Z:=compl_mem_ae_iff.mpr (null f non)
  have gone:(∫x,h x ∂ν)=0:=by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ:=ν),outside] with x hx no
    exact (no (incl hx)).elim
  exact nh ((mul_eq_zero.mp ((eq h hs hk).trans gone)).resolve_left (by norm_num))
end EAC.ResultI.Weighted15.Fan
end
