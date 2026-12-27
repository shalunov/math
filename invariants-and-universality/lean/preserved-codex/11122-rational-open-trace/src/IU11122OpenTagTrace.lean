import IU11122OpenSyntaxCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {x y c S i K H l r p n e L U : V.obj}

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

/-- A strict upper test uses a smaller nonmember. Its witness in the
extension is an old signed rational, with the same strict order. -/
theorem strict_open_upper_trace (hr : SignedQ V r) (x : V.obj) :
    (∃ u, LessQ 𝓔 u (ι r) ∧ ¬ (𝓔).mem u (ι x)) ↔
    ∃ s, LessQ V s r ∧ ¬ V.mem s x := by
  constructor
  · rintro ⟨u,lt,out⟩
    obtain ⟨s,hs,rfl⟩ := signed_old P gen (lessQ_iff.mp lt).1
    exact ⟨s,(lessQ_check_iff P gen hs hr).mp lt,
      fun m => out ((old_iff P gen s x).mpr m)⟩
  rintro ⟨s,lt,out⟩
  exact ⟨ι s,(lessQ_check_iff P gen (lessQ_iff.mp lt).1 hr).mpr lt,
    fun m => out ((old_iff P gen s x).mp m)⟩

theorem open_test_trace (lt : LessQ V l r) (x : V.obj) :
    OpenTest 𝓔 (ι l) (ι r) (ι x) ↔ OpenTest V l r x :=
  and_congr (old_iff P gen l x) (strict_open_upper_trace P gen (lessQ_iff.mp lt).2.1 x)

/-- The two events are independently decoded from the corresponding
tags. The assertion compares membership at one old signed cut. -/
theorem open_decode_trace {S' e' : (𝓔).obj}
    (hs : ∀ x, V.mem x S ↔ SignedCut V x)
    (hs' : ∀ y, (𝓔).mem y S' ↔ SignedCut 𝓔 y)
    (tag : OpenMark V i) (orig : OpenDecode V S i e)
    (fresh : OpenDecode 𝓔 S' (ι i) e') (mx : V.mem x S) :
    (𝓔).mem (ι x) e' ↔ V.mem x e := by
  rcases tag with rfl|⟨l,r,rfl,lt⟩
  · rw [check_open_pad P gen] at fresh
    rw [decode_pad_iff.mp orig,decode_pad_iff.mp fresh]
    exact iff_of_false ((𝓔).laws.empty_spec _) (V.laws.empty_spec _)
  rw [check_open_pair P gen] at fresh
  have mx' := (hs' _).mpr (signedCut_check P gen ((hs _).mp mx))
  have left : (𝓔).mem (ι x) e' ↔ OpenTest 𝓔 (ι l) (ι r) (ι x) :=
    (decode_pair_iff.mp fresh _).trans (and_iff_right mx')
  have right : V.mem x e ↔ OpenTest V l r x :=
    (decode_pair_iff.mp orig _).trans (and_iff_right mx)
  exact left.trans ((open_test_trace P gen lt x).trans right.symm)

theorem open_book_tag_trace {S' c' K' H' : (𝓔).obj}
    (hs : ∀ x, V.mem x S ↔ SignedCut V x)
    (hs' : ∀ y, (𝓔).mem y S' ↔ SignedCut 𝓔 y)
    (book : OpenBook V S c K H) (fresh : OpenBook 𝓔 S' c' K' H')
    (mi : V.mem i K) (mx : V.mem x S) :
    (𝓔).mem (ι x) ((𝓔).app H' (ι i)) ↔ V.mem x (V.app H i) := by
  have tag := (book.1 _).mp mi
  have mi' := (fresh.1 _).mpr (check_open_mark P gen tag)
  exact open_decode_trace P gen hs hs' tag (book.2.2 _ mi) (fresh.2.2 _ mi') mx

end
end IU11122
