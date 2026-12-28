import IU13BNativeMSReceivingRawStage
import IU13BNativeMSPackedMassFromStage

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem actual_receiving_sorted_prefix_bank_is_original
    (e : Inclusion M E) {κ J j A B X Y p ν : M.obj}
    {J' V' A' B' Pack Y' N' ν' : E.obj}
    (iw : M.mem j M.omega) (s : SortedLabelStage M κ J j A B X Y p ν)
    (fil : PowerFilter M X (M.app J j))
    (scope : ∀ b, M.mem b (M.app J j) → M.sub b X)
    (src : NativeSupportLift e X (M.app J j) (E.app J' (e.j j)))
    (chosen : NativeSupportLift e Y ν ν')
    (jm' : E.Map J' E.omega V')
    (ePow : ∀ n, E.mem n E.omega →
      PowerScope E n (e.j κ) (E.app J' n) ∧
      ∃ U, SupportStock E n (e.j κ) U ∧ PowerFilter E U (E.app J' n))
    (aa : e.j A = A') (bb : e.j B = B')
    (packed : PackStage E (e.j κ) E.omega J' A' B' Pack)
    (yr : StageFieldRead E .labels Pack Y') (nr : StageFieldRead E .measure Pack N') :
    Y' = e.j Y ∧ N' = ν' ∧
      SortedLabelStage E (e.j κ) J' (e.j j) A' B' (e.j X) Y' (e.j p) N' := by
  obtain ⟨νl,lift,sort⟩ := actual_sorted_label_stage_lifts e iw s fil scope src
  have eq := actual_two_support_lifts_are_equal e lift chosen
  subst νl
  have ew : E.mem (e.j j) E.omega := e.natural ▸ (e.mem _ _).mpr iw
  obtain ⟨ps,U,us,ef⟩ := ePow _ ew
  have ex : U = e.j X := E.laws.ext _ _ (fun t => (us t).trans (supportMap_iff.trans (sort.words t).symm))
  have pkt := actual_packed_mass_from_sorted_measure jm' ew sort (ex ▸ ef) ps
    (fun D d => ((chosen _).mp d).1)
  rw [aa,bb] at pkt
  have eqPack := canonical_pack_stage_unique jm' ePow pkt packed
  rw [←eqPack] at yr nr
  have ey := stage_field_unique yr ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩
  have en := stage_field_unique nr ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨ey,en,ey.symm ▸ en.symm ▸ aa ▸ bb ▸ sort⟩

end IU13B1.NativeProjection
