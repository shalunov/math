import RelayCopyStockNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/-- Restrict the target to the exact union of chart images. The same
roster is then a mount. This construction uses no quotient or collapse. -/
theorem actual_branch_copy_image_mount {L J Q V C : M.obj}
    (copy : ActualBranchCopy M L J Q V C) :
    ∃ T, M.sub T Q ∧ ActualLimitMount M L J T V C ∧
      ∀ y, M.mem y T ↔ ∃ i x, M.mem i M.omega ∧ M.mem x (M.app L i) ∧
        M.app (M.app C i) x = y := by
  obtain ⟨T,r⟩ := M.cut Q (M.env C)
    (fun s => ∃ i c x, M.atPair (s 1) i c ∧ M.atPair c x (s 0)) (by sets16410)
  change ∀ y, M.mem y T ↔ M.mem y Q ∧ ∃ i c x, M.atPair C i c ∧ M.atPair c x y at r
  have hit i x (iw : M.mem i M.omega) (xx : M.mem x (M.app L i)) :
      M.mem (M.app (M.app C i) x) T := by
    have h := (copy.stage _ iw).1.2 _ xx
    exact (r _).mpr ⟨h.1,i,_,x,(copy.maps.2 _ iw).2,h.2⟩
  have cover y (yt : M.mem y T) :
      ∃ i x, M.mem i M.omega ∧ M.mem x (M.app L i) ∧ M.app (M.app C i) x = y := by
    obtain ⟨_,i,c,x,ic,xy⟩ := (r _).mp yt
    have iw := (pair_domain copy.maps ic).1
    rw [← map_at copy.maps ic] at xy
    exact ⟨_,_,iw,(pair_domain (copy.stage _ iw).1 xy).1,map_at (copy.stage _ iw).1 xy⟩
  refine ⟨T,fun _ yt => ((r _).mp yt).1,⟨copy.maps,?_,copy.commute,cover⟩,?_⟩
  · intro i iw
    have el := copy.stage _ iw
    have m : M.Map (M.app C i) (M.app L i) T :=
      ⟨el.1.1,fun x xx => ⟨hit i x iw xx,(el.1.2 _ xx).2⟩⟩
    refine ⟨LevyGraph.of_map m,?_⟩
    intro x y u v xu yv
    have xx := (pair_domain m xu).1
    have yy := (pair_domain m yv).1
    rw [← map_at m xu,← map_at m yv]
    exact ⟨⟨congrArg _,el.2.1 _ _ xx yy⟩,(el.mem_iff xx yy).symm⟩
  · intro y
    refine ⟨cover _,?_⟩
    rintro ⟨i,x,iw,xx,rfl⟩
    exact hit _ _ iw xx

/-- Exhibit a concrete elementary inclusion on the image, together with
the original branch, its finite witnesses and the provider for any other
mount of that very diagram. Transitivity of the image is not asserted. -/
theorem actual_mounted_copied_branch {L O J E π Q U : M.obj}
    (h : SameModelCopiedBranch M L O J E π Q U) :
    ∃ P C V L' J' R μ S T k,
      CopiedAttemptWitness M L O E J π Q R μ P C V S ∧ M.app C M.empty = π ∧
      (∀ i, M.mem i M.omega → StageLE M i (M.app P i)) ∧
      M.Map L' M.omega U ∧ (∀ i, M.mem i M.omega → M.app L' i = M.app L (M.app P i)) ∧
      ActualElementaryDiagram M L' J' ∧ ActualBranchCopy M L' J' Q V C ∧
      ActualMembershipBranchCopy M L' J' Q V C ∧
      BranchMapProvider M L' J' Q C π ∧ M.sub T Q ∧ ActualLimitMount M L' J' T V C ∧
      Elementary M T Q k ∧ (∀ y, M.mem y T → M.app k y = y) ∧
      ∀ a, M.mem a (M.app L' M.empty) →
        M.atPair π a (M.app k (M.app (M.app C M.empty) a)) := by
  obtain ⟨P,C,V,L',J',R,μ,S,w,c0,cof,lm,read,d,copy,mem,provide,_⟩ := h
  obtain ⟨T,sub,mount,_⟩ := actual_branch_copy_image_mount copy
  obtain ⟨k,el,ev,root,_⟩ := provide _ _ _ mount
  refine ⟨P,C,V,L',J',R,μ,S,T,k,w,c0,cof,lm,read,d,copy,mem,provide,sub,mount,el,?_,root⟩
  intro y yt
  obtain ⟨i,x,iw,xx,rfl⟩ := mount.cover _ yt
  exact ev _ iw _ xx

end IU13B2.Dyadic.InternalTree.Loom
