module
public import TangentEnvelope14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
open Pair14
variable {I J:Type} [Fintype I] [Fintype J]
def pair (v:ℝ×ℝ) : Space 2 := ![v.1,v.2]
theorem regular_window {n:ℕ} (G:Space n→Space n) (hs:ContDiff ℝ 1 G) (D:Set (Space n)) (hd:IsCompact D) :
    ∃V:Set (Space n),IsOpen V ∧ Dense V ∧ ∀v∈V,∀z∈D,G z=v→(fderiv ℝ G z).det≠0 := by
  let A := D ∩ {z|(fderiv ℝ G z).det=0}
  have c : Continuous (fun z=>(fderiv ℝ G z).det) := ContinuousLinearMap.continuous_det.comp (hs.continuous_fderiv (by simp))
  have compact : IsCompact A := hd.inter_right (isClosed_eq c continuous_const)
  refine ⟨(G '' A)ᶜ,(compact.image hs.continuous).isClosed.isOpen_compl,fun v=>?_,?_⟩
  · apply Filter.Frequently.mem_closure;apply (frequent_regular G (hs.differentiable (by simp)) v).mono
    rintro w good ⟨z,⟨_,eq⟩,hw⟩;exact good z hw eq
  rintro v good z hz eq det;exact good ⟨z,⟨hz,det⟩,eq⟩

theorem tangent_generic (e:J→Bool) (a b:J→ParamPoly I 2) :
    ∃K:ℕ,∀q (D:Set (Space 2)),IsCompact D → ∃V:Set (J→ℝ×ℝ),IsOpen V ∧ Dense V ∧
    ∀v∈V,∀j,Size (fun z=>z∈D ∧ ep (e j) (a j) (b j) q z=pair (v j)) K := by
  classical
  choose k hk using fun j=>envelope_cover (e j) (a j) (b j)
  refine ⟨∑j,k j,fun q D hd=>?_⟩
  let G j:=ep (e j) (a j) (b j) q
  have sm (j:J) : ContDiff ℝ 1 (G j) := envelope_smooth .. 
  choose T op dn reg using fun j=>regular_window (G j) (sm j) D hd
  let p (j:J) := fun (v:J→ℝ×ℝ)=>pair (v j)
  have pOpen j : IsOpenMap (p j) := (Homeomorph.finTwoArrow (X:=ℝ)).symm.isOpenMap.comp (isOpenMap_eval j)
  have pCont j : Continuous (p j) := (Homeomorph.finTwoArrow (X:=ℝ)).symm.continuous.comp (continuous_apply j)
  let V:=⋂j,p j ⁻¹' T j
  have ov : IsOpen V := isOpen_iInter_of_finite fun j=>(op j).preimage (pCont j)
  have rv : V∈residual (J→ℝ×ℝ) := by
    simp only [V,Filter.iInter_mem];exact fun j=>residual_of_dense_open ((op j).preimage (pCont j)) ((dn j).preimage (pOpen j))
  refine ⟨V,ov,dense_of_mem_residual rv,fun v h j s hs=>?_⟩
  have count:=size_nondegenerate (sm j) (pair (v j)) (hk j q (pair (v j)))
  exact (count s (fun z hz=>⟨(hs z hz).2,reg j (p j v) (mem_iInter.mp h j) z (hs z hz).1 (hs z hz).2⟩)).trans
    (Finset.single_le_sum (f:=k) (by simp) (Finset.mem_univ j))
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
