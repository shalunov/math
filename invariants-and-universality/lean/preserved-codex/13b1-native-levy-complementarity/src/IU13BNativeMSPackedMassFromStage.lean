import IU13BNativeMSFullStageLift
import IU13BNativeMSCandidateTowerIdentity

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem actual_packed_mass_from_sorted_measure
    {κ J V i A B X Y p ν : M.obj}
    (jm : M.Map J M.omega V) (iw : M.mem i M.omega)
    (stage : SortedLabelStage M κ J i A B X Y p ν)
    (fil : PowerFilter M X (M.app J i)) (ps : PowerScope M i κ (M.app J i))
    (scope : ∀ D, M.mem D ν → M.sub D Y) :
    PackStage M κ M.omega J A B (M.ordered i (M.ordered X (M.ordered Y (M.ordered p ν)))) := by
  apply normal_stage_packet_from_data jm iw stage fil ps
  intro D
  constructor
  · intro d
    have sub := scope _ d
    obtain ⟨C,c⟩ := M.cut X (push p (M.env D))
      (fun s => ∃ b, M.atPair (s 1) (s 0) b ∧ M.mem b (s 2)) (by sets16410)
    have cμ := (stage.mass D C sub c).mpr d
    exact ⟨sub,C,cμ,fun t tx => (c _).trans (and_iff_right tx)⟩
  · rintro ⟨sub,C,cμ,c⟩
    have Cs : M.sub C X := fun t h => (stage.words _).mpr (ps _ _ cμ h)
    have exactC t : M.mem t C ↔ M.mem t X ∧ ∃ b, M.atPair p t b ∧ M.mem b D :=
      ⟨fun h => ⟨Cs _ h,(c _ (Cs _ h)).mp h⟩,fun h => (c _ h.1).mpr h.2⟩
    exact (stage.mass _ _ sub exactC).mp cμ

theorem actual_two_support_lifts_are_equal (e : Inclusion M E)
    {X μ : M.obj} {A B : E.obj}
    (h : NativeSupportLift e X μ A) (k : NativeSupportLift e X μ B) : A = B :=
  E.laws.ext _ _ (fun t => (h t).trans (k t).symm)

end IU13B1.NativeProjection
