import IU13BNativeMSGlobalTestRestriction

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_global_legal_stage_measure_one
    {k I D F C B V C₀ W H n j z a Y N : M.obj}
    (ok : M.Ordinal k) (wk : M.mem M.omega k) (jw : M.mem j M.omega)
    (hm : M.Map H M.omega M.omega)
    (fm : M.Map F I V)
    (fread : ∀ t, M.mem t I → M.Map (M.app F t) M.omega B)
    (words : ∀ z a k, M.mem (M.ordered z a) I → M.mem k M.omega →
      ∃ u, ExactBitPrefix M (M.app H k) a u ∧ M.app (M.app F (M.ordered z a)) k = M.ordered k u)
    (cm : M.Map C M.omega C₀)
    (dMap : ∀ t d, M.mem t I → M.atPair D t d → M.Map d M.omega W)
    (windows : AllEarlierWindows M H j n)
    (global : ∀ k, M.mem k j ∨ k = j →
      ∃ u, ExactBitPrefix M (M.app H k) a u ∧
        GlobalTestMeet M F D I M.omega (M.ordered k u) (M.app C k))
    (filter : PowerFilter M (M.app Y j) (M.app N j))
    (complete : CompleteOn M k (M.app N j))
    (scope : ∀ A, M.mem A (M.app N j) → M.sub A (M.app Y j))
    (test : ∀ i, M.mem i M.omega → M.mem (M.app C i) (M.app N i) ∧
      M.sub (M.app C i) (M.app Y i))
    (proj : ∀ i, M.mem i (M.succ j) → ∃ p, M.Map p (M.app Y j) (M.app Y i) ∧
      (∀ b, M.mem b (M.app Y j) → M.sub (M.app p b) b) ∧
      MeasuresBy M (M.app Y j) (M.app Y i) (M.app N j) (M.app N i) p) :
    ∃ K, M.mem K (M.app N j) ∧ ∀ b, M.mem b K ↔ M.mem b (M.app Y j) ∧
      GlobalEarlierCandidateTests M I D M.omega z a j n b := by
  obtain ⟨A,aN,aRead⟩ := measure_one_joint_initial_tests ok wk jw cm filter complete scope test proj
  obtain ⟨K,kRead⟩ := M.cut (M.app Y j) (push I (push D (push z (push a (push j (M.env n))))))
    (fun q => GlobalEarlierCandidateTests M (q 1) (q 2) (q 1) (q 3) (q 4) (q 5) (q 6) (q 0))
    (by unfold GlobalEarlierCandidateTests TowerSubTest same; sets16410)
  change ∀ b, M.mem b K ↔ M.mem b (M.app Y j) ∧
    GlobalEarlierCandidateTests M I D M.omega z a j n b at kRead
  have ak : M.sub A K := by
    intro b bA
    have h := (aRead _).mp bA
    exact (kRead _).mpr ⟨h.1,all_ancestor_global_tests_apply hm fm fread words cm dMap jw windows global h.2⟩
  exact ⟨K,filter.2.2 _ _ aN ak (fun b bk => ((kRead _).mp bk).1),kRead⟩

end IU13B1.NativeProjection
