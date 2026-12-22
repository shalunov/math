module
public import DiscriminantCount14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
open Pair14
variable {I J:Type} [Fintype I] [Fintype J]
/-- All simple critical values and pair collisions, together with both
ends of the witness interval and the output cap, use a single bound
independent of every real coefficient and both radii. -/
theorem generic_frontier (e:J→Bool) (a b:J→ParamPoly I 2) : ∃K:ℕ,∀q L R,0≤L→
    ∃V:Set (J→ℝ×ℝ),IsOpen V ∧ Dense V ∧ ∀v∈V,∀Q:(J→Fin 3)→Prop,
      Size (·∈frontier (clippedQuery e a b q v L R Q)) K := by
  classical
  obtain ⟨kp,Hp⟩:=pair_generic e a b;obtain ⟨kt,Ht⟩:=tangent_generic e a b;obtain ⟨ke,He⟩:=end_generic e a b
  let N:=1+kp+kt+ke
  refine ⟨Fintype.card (Origins J)*N,fun q L R hL=>?_⟩
  let D:=box2 L R
  obtain ⟨A,oa,da,cp⟩:=Hp q D isCompact_Icc
  obtain ⟨B,ob,db,ct⟩:=Ht q D isCompact_Icc
  obtain ⟨C,oc,dc,cl⟩:=He q (-R)
  obtain ⟨D₁,od,dd,cr⟩:=He q R
  refine ⟨A∩(B∩(C∩D₁)),oa.inter (ob.inter (oc.inter od)),dense_of_mem_residual ?_,?_⟩
  · exact inter_mem (residual_of_dense_open oa da) (inter_mem (residual_of_dense_open ob db)
      (inter_mem (residual_of_dense_open oc dc) (residual_of_dense_open od dd)))
  rintro v ⟨inA,inB,inC,inD⟩ Q
  apply Size.cover (fun i x=>x∈origin e a b q v L R i) (fun _ h=>origin_cover e a b q v hL R Q h)
  rintro (side|⟨side,j⟩|⟨j,k⟩|j)
  · exact (Size.singleton (fun x y hx hy=>(show x=_ from hx).trans (show y=_ from hy).symm)).mono (by dsimp [N];omega)
  · cases side
    · exact (cl v inC j).mono (by dsimp [N];omega)
    exact (cr v inD j).mono (by dsimp [N];omega)
  · have hh : Size (fun z=>z∈D ∧ meet e a b q v j z ∧ meet e a b q v k z ∧ j≠k) kp := by
      by_cases ne:j=k
      · intro s hs;have eq:s=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ h=>(hs _ h).2.2.2 ne
        simp [eq]
      intro s hs;exact cp v inA j k ne s (fun z hz=>⟨(hs z hz).1,(hs z hz).2.1,(hs z hz).2.2.1⟩)
    exact (size_image hh (fun z:Space 2=>z 0)).mono (by dsimp [N];omega)
  exact (size_image (ct v inB j) (fun z:Space 2=>z 0)).mono (by dsimp [N];omega)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
