import IU13BNativeMSWeakLabelDomain

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

def LegalCandidateSubset (M : ZFCModel.{0}) (s A μ I D B : M.obj) :=
  M.mem B μ ∧ ∃ j n z a, WeakStageKey M s j n z a ∧
    ∀ g, M.mem g B ↔ M.mem g A ∧ GlobalEarlierCandidateTests M I D I z a j n g

theorem actual_model_legal_candidate_bank {S Y N A B I D π H l r : M.obj}
    (ym : M.Map Y S A) (nm : M.Map N S B)
    (shape : ∀ s, M.mem s S → ∃ j n z a, WeakStageKey M s j n z a ∧
      WeakCandidateStage M π H l r M.omega j n z a)
    (positive : ∀ s j n z a, M.mem s S → WeakStageKey M s j n z a →
      WeakCandidateStage M π H l r M.omega j n z a →
      ∃ K, M.mem K (M.app N s) ∧ ∀ g, M.mem g K ↔ M.mem g (M.app Y s) ∧
        GlobalEarlierCandidateTests M I D M.omega z a j n g) :
    ∃ V C, M.Map C S V ∧ ∀ s j n z a, M.mem s S → WeakStageKey M s j n z a →
      M.mem (M.app C s) (M.app N s) ∧ ∀ g, M.mem g (M.app C s) ↔
        M.mem g (M.app Y s) ∧ GlobalEarlierCandidateTests M I D M.omega z a j n g := by
  let V := M.sUnion B
  obtain ⟨R,r⟩ := M.relate S V (push Y (push N (push I (M.env D))))
    (fun q => ∃ A B, M.atPair (q 2) (q 0) A ∧ M.atPair (q 3) (q 0) B ∧
      LegalCandidateSubset M (q 0) A B (q 4) (q 5) (q 1))
    (by unfold LegalCandidateSubset WeakStageKey GlobalEarlierCandidateTests TowerSubTest same; sets16410)
  change M.Rel S V R (fun s K => ∃ A B, M.atPair Y s A ∧ M.atPair N s B ∧
    LegalCandidateSubset M s A B I D K) at r
  obtain ⟨C,cm,read⟩ := select r (by
    intro s ss
    obtain ⟨j,n,z,a,key,stage⟩ := shape _ ss
    obtain ⟨C,cs,tests⟩ := positive _ _ _ _ _ ss key stage
    have cv : M.mem C V := (M.laws.union_spec _ _).mpr ⟨_,(nm.2 _ ss).1,cs⟩
    exact ⟨C,cv,_,_,(ym.2 _ ss).2,(nm.2 _ ss).2,cs,_,_,_,_,key,tests⟩)
  refine ⟨V,C,cm,fun s j n z a ss key => ?_⟩
  obtain ⟨A,B,ar,br,cb,j',n',z',a',ky,tests⟩ := read _ ss
  obtain ⟨rfl,rfl,rfl,rfl⟩ := weak_stage_key_unique ky key
  exact ⟨(map_at nm br).symm ▸ cb,fun g => (tests g).trans
    (and_congr_left fun _ => (map_at ym ar).symm ▸ Iff.rfl)⟩

end IU13B1.NativeProjection
