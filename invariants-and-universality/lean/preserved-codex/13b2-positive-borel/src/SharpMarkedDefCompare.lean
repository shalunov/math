import SharpActualEMTicketValuePrelude
import SharpMarkedInnerDefRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

theorem sharp_native_rows_iff_frame_rows {U A Entry W : V.obj} (N : SharpTruthFrame V U A)
    (ni : ∀ i x d, V.mem i N.D → V.mem x U → V.mem d N.D →
      (V.atPair Entry (V.ordered i x) d ↔ ∃ c g t, i = V.ordered c g ∧
        d = V.ordered c t ∧ sharpAssignmentPush V g t x))
    (nw : ∀ B, V.mem B W ↔ ∃ i, V.mem i N.D ∧ ∀ x, V.mem x B ↔
      V.mem x U ∧ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d N.S) :
    ∀ B, V.mem B W ↔ ∃ c a, V.mem c N.C ∧ V.mem a N.E ∧ sharpFrameDefines N c a B := by
  have yes (c a x : V.obj) (cc : V.mem c N.C) (ae : V.mem a N.E) (xu : V.mem x U) :
      (∃ d, V.atPair Entry (V.ordered (V.ordered c a) x) d ∧ V.mem d N.S) ↔
      ∃ t, V.mem t N.E ∧ sharpAssignmentPush V a t x ∧ V.mem (V.ordered c t) N.S := by
    obtain ⟨t,te,up⟩ := N.closure a x ae xu
    refine (sharp_row_read_after_push N ni cc ae te xu up).trans ?_
    exact ⟨fun h => ⟨t,te,up,h⟩,fun ⟨b,be,bu,h⟩ =>
      (sharp_assignment_push_unique (N.env _ ae) (N.env _ be) (N.env _ te) bu up) ▸ h⟩
  intro B
  rw [nw B]
  constructor
  · rintro ⟨i,id,h⟩
    obtain ⟨c,a,cc,ae,rfl⟩ := (N.nodes i).mp id
    exact ⟨c,a,cc,ae,fun x => (h x).trans (and_congr_right fun xu => yes c a x cc ae xu)⟩
  · rintro ⟨c,a,cc,ae,h⟩
    exact ⟨_,(N.nodes _).mpr ⟨c,a,cc,ae,rfl⟩,fun x => (h x).trans (and_congr_right fun xu => (yes c a x cc ae xu).symm)⟩

theorem sharp_marked_assignment_replace_prefix (M : Presentation O) (g : Generic O S) {B : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    {U a n : (extension M g).obj} (uc : sharpMarkedGenericImage M g B U)
    (am : (extension M g).Map a (extension M g).omega U) (no : (extension M g).mem n (extension M g).omega) :
    ∃ a', sharpMarkedGenericImage M g B a' ∧ (extension M g).Map a' (extension M g).omega U ∧
      sharpAssignmentAgree (extension M g) n a a' := by
  let E := extension M g
  obtain ⟨f,fm,ff⟩ := sharp_assignment_prefix am no
  have fc := sharp_marked_name_image_finite_maps M g pc lc U no fm
    (fun _ _ h => sharp_marked_generic_image_transitive M g B uc (pair_domain fm h).2)
  obtain ⟨r,rc,rm,rf⟩ := sharp_inner_pad (sharp_marked_name_image_ZF M g pc lc) uc fc
    (am.2 _ E.laws.infinity.1.1).1 no fm
  exact ⟨r,rc,rm,fun i y ni => (ff i y ni).trans (rf i y ni)⟩

end IU13B2.Dyadic.InternalTree.Loom
