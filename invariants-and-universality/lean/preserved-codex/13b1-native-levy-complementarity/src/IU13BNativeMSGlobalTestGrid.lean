import IU13BNativeMSStageIdentity

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def OccursAt (M : ZFCModel.{0}) (F i j s : M.obj) :=
  ∃ f, M.atPair F i f ∧ M.atPair f j s

def GlobalTestMeet (M : ZFCModel.{0}) (F D I w s C : M.obj) :=
  ∀ i j f X, M.mem i I → M.mem j w → OccursAt M F i j s →
    M.atPair D i f → M.atPair f j X → M.sub C X

theorem all_weak_stages_receive_joint_tests
    {k I S J F H W Q Y N D CN L Yglobal Nglobal : M.obj}
    (ok : M.Ordinal k) (wk : M.mem M.omega k) (sm : Small M k I)
    (fm : M.Map F I J) (fmap : ∀ i, M.mem i I → M.Map (M.app F i) M.omega S)
    (dm : M.Map D I H)
    (mg : M.Map Nglobal S CN)
    (fil : ∀ s, M.mem s S → PowerFilter M (M.app Yglobal s) (M.app Nglobal s))
    (cmp : ∀ s, M.mem s S → CompleteOn M k (M.app Nglobal s))
    (scope : ∀ s A, M.mem s S → M.mem A (M.app Nglobal s) →
      M.sub A (M.app Yglobal s) ∧ M.mem A L)
    (tests : ∀ i, M.mem i I → FailingTests M k (M.app Q i) W
      (M.app D i) (M.app Y i) (M.app N i) M.omega)
    (nmap : ∀ i, M.mem i I → M.Map (M.app N i) M.omega CN)
    (same : ∀ i j, M.mem i I → M.mem j M.omega →
      M.app (M.app N i) j = M.app Nglobal (M.app (M.app F i) j)) :
    ∃ C, M.Map C S L ∧ ∀ s, M.mem s S → M.mem (M.app C s) (M.app Nglobal s) ∧
      M.sub (M.app C s) (M.app Yglobal s) ∧
      GlobalTestMeet M F D I M.omega s (M.app C s) := by
  have occ i j s (ii : M.mem i I) :
      OccursAt M F i j s ↔ M.atPair (M.app F i) j s := by
    exact ⟨fun ⟨f,fo,fs⟩ => (map_at fm fo).symm ▸ fs,fun z => ⟨_,(fm.2 _ ii).2,z⟩⟩
  obtain ⟨P,p⟩ := M.cartesian I M.omega
  obtain ⟨R,r⟩ := M.relate S L
    (push Nglobal (push F (push D (push I (M.env M.omega)))))
    (fun q => (∃ U, M.atPair (q 2) (q 0) U ∧ M.mem (q 1) U) ∧
      GlobalTestMeet M (q 3) (q 4) (q 5) (q 6) (q 0) (q 1))
    (by unfold GlobalTestMeet OccursAt; sets16410)
  change M.Rel S L R (fun s A => (∃ U, M.atPair Nglobal s U ∧ M.mem A U) ∧
    GlobalTestMeet M F D I M.omega s A) at r
  obtain ⟨C,cm,h⟩ := select r (by
    intro s ss
    obtain ⟨O,o⟩ := M.cut P (push F (M.env s))
      (fun q => ∃ i j, q 0 = M.ordered i j ∧ OccursAt M (q 1) i j (q 2))
      (by unfold OccursAt; sets16410)
    change ∀ z, M.mem z O ↔ M.mem z P ∧ ∃ i j, z = M.ordered i j ∧ OccursAt M F i j s at o
    have law i j (ii : M.mem i I) (jw : M.mem j M.omega) :
        M.mem (M.ordered i j) O ↔ OccursAt M F i j s := by
      constructor
      · intro z
        obtain ⟨_,x,y,e,p⟩ := (o _).mp z
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
        exact p
      · exact fun z => (o _).mpr ⟨(p _).mpr ⟨_,_,ii,jw,rfl⟩,_,_,rfl,z⟩
    have isSame i j (ii : M.mem i I) (jw : M.mem j M.omega) (h : M.mem (M.ordered i j) O) :
        M.app (M.app N i) j = M.app Nglobal s := by
      have t := (law _ _ ii jw).mp h
      rw [same _ _ ii jw,map_at (fmap _ ii) ((occ _ _ _ ii).mp t)]
    obtain ⟨A,aU,aAll⟩ := meet_all_bad_tests_at_shared_stage ok wk sm p
      (fun z hz => ((o z).mp hz).1) (fil _ ss) (cmp _ ss) dm tests isSame
      (fun i j v ii _ z => (map_at (nmap _ ii) z).symm)
    refine ⟨A,(scope _ _ ss aU).2,⟨_,(mg.2 _ ss).2,aU⟩,fun i j f X ii jw ex df fx => ?_⟩
    rw [←map_at dm df] at fx
    exact (map_at (supportMap_iff.mp (tests _ ii).1) fx) ▸ aAll _ _ ii jw ((law _ _ ii jw).mpr ex))
  refine ⟨C,cm,fun s ss => ?_⟩
  obtain ⟨⟨U,mg',cu⟩,meet⟩ := h _ ss
  have pos := (map_at mg mg').symm ▸ cu
  exact ⟨pos,(scope _ _ ss pos).1,meet⟩

end IU13B1.Large
