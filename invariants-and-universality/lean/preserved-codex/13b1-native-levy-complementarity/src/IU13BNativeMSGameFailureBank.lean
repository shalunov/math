import IU13BNativeMSCandidateTowerIdentity

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_numeric_game_failure_has_joint_tower_tests
    {k F π i q q₀ S T A I₀ z₀ B D₀ L K x l r I Q Y N C₁ C₂ C₃ VY VN : M.obj}
    (grid : Grid M π) (iw : M.mem i M.omega) (pair : Pairing M q)
    (word : words M F) (book : Codebook M A I₀ z₀ B D₀) (root : M.mem x A)
    (numeric : ∀ a b, real M a → M.Map b M.omega M.omega →
      (NumericFrozenTest M q₀ S false a b ↔ FrozenTest M A I₀ z₀ B D₀ L K x false a b))
    (table : ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
      (M.atPair T (M.ordered n u) s ↔
        NORPrefix M M.omega A L K I₀ z₀ B D₀ n u s ∧ SignedPrefix M I₀ z₀ x s false))
    (candidates : ∀ t, M.mem t I → ∃ z a, real M z ∧ real M a ∧
      t = M.ordered z a ∧ Inputs M π l r z a)
    (qm : M.Map Q I C₁) (ym : M.Map Y I C₂) (nm : M.Map N I C₃)
    (readY : ∀ i, M.mem i I → M.Map (M.app Y i) M.omega VY)
    (readN : ∀ i, M.mem i I → M.Map (M.app N i) M.omega VN)
    (raw : ∀ z a, M.mem (M.ordered z a) I → PassingWords M F π i q T
      M.omega M.empty a M.empty M.empty (M.app Q (M.ordered z a)))
    (law : ∀ z a, M.mem (M.ordered z a) I →
      (CountableLabelComplete M k (M.app Q (M.ordered z a))
        (M.app Y (M.ordered z a)) (M.app N (M.ordered z a)) ↔
        ¬RawConstrainedSupport M π i T M.omega M.empty a M.empty M.empty))
    (notGame : ¬NumericGame M π i q₀ S l r) :
    ∃ Stock W Tests, M.Map Tests I Stock ∧ ∀ t, M.mem t I →
      FailingTests M k (M.app Q t) W (M.app Tests t) (M.app Y t) (M.app N t) M.omega := by
  let W := M.power (M.sUnion VY)
  obtain ⟨H,h⟩ := M.map_space M.omega W
  have no t (ti : M.mem t I) :
      ¬CountableLabelComplete M k (M.app Q t) (M.app Y t) (M.app N t) := by
    obtain ⟨z,a,zr,ar,rfl,inputs⟩ := candidates _ ti
    have yesRej : NumericRejects M π i q₀ S a := Classical.byContradiction
      (fun no => notGame ⟨z,a,zr,ar,inputs,no⟩)
    have em : M.Map M.empty M.empty M.omega :=
      ⟨fun _ h => (M.laws.empty_spec _ h).elim,fun _ h => (M.laws.empty_spec _ h).elim⟩
    have p := raw _ _ ti
    have b := (original_numeric_rejects_iff_actual_word_branch grid iw pair word book root ar numeric table p).mp yesRej
    have s := (passingWords_branch_for_full_input word pair em M.laws.infinity.1.1
      (fun _ h => h) grid p).mp b
    exact fun comp => (law _ _ ti).mp comp s
  obtain ⟨Tests,tm,t⟩ := choose_actual_bad_tower_tests qm ym nm readY readN
    (fun i j X ii jw sub => (M.laws.power_spec _ _).mpr (fun a aa =>
      (M.laws.union_spec _ _).mpr ⟨_,((readY _ ii).2 _ jw).1,sub _ aa⟩)) h no
  exact ⟨H,W,Tests,tm,t⟩

end IU13B1.NativeProjection
