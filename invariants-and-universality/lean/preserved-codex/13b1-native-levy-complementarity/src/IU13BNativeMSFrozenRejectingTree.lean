import IU13BNativeMSFullRawBranch
import IU13BNativeMSFullOverwrite
import IU13BNativeNumericGameProjection

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped
variable {M : ZFCModel.{0}}

theorem original_frozen_rejects_iff_actual_word_branch
    {F π i q T A I z B D L K x a Q : M.obj}
    (grid : Grid M π) (iw : M.mem i M.omega) (pair : Pairing M q)
    (word : words M F) (book : Codebook M A I z B D) (root : M.mem x A)
    (ar : real M a)
    (table : ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
      (M.atPair T (M.ordered n u) s ↔
        NORPrefix M M.omega A L K I z B D n u s ∧ SignedPrefix M I z x s false))
    (qwords : PassingWords M F π i q T M.omega M.empty a M.empty M.empty Q) :
    FrozenRejects M π i A I z B D L K x false a ↔ PassBranch M Q := by
  have e := M.laws.infinity.1.1
  have em : M.Map M.empty M.empty M.omega := by
    refine ⟨fun j hj => (M.laws.empty_spec _ hj).elim,fun j hj => (M.laws.empty_spec _ hj).elim⟩
  rw [passingWords_branch_for_full_input word pair em e (fun _ h => h) grid qwords]
  constructor
  · rintro ⟨w,b,r,wr,bm,put,cert⟩
    have rr : real M r := (M.laws.power_spec _ _).mpr (fun j h => ((put _).mp h).1)
    refine ⟨r,b,rr,bm,?_,fun j h => (M.laws.empty_spec _ h).elim,?_⟩
    · exact (overwrite_support_full_input_iff grid iw (fun _ h => h) e rr).mpr
        ⟨a,w,ar,wr,fun _ _ => Iff.rfl,fun j h => (M.laws.empty_spec _ h).elim,put⟩
    · exact (support_table_branch book root false rr bm table).mp cert
  · rintro ⟨r,b,rr,bm,guard,_,trace⟩
    obtain ⟨u,w,ur,wr,s,_,put⟩ :=
      (overwrite_support_full_input_iff grid iw (fun _ h => h) e rr).mp guard
    have eq : u = a := M.laws.ext _ _ (fun j => ⟨fun h =>
      (s _ ((M.laws.power_spec _ _).mp ur _ h)).mpr h,fun h =>
      (s _ ((M.laws.power_spec _ _).mp ar _ h)).mp h⟩)
    exact ⟨w,b,r,wr,bm,eq ▸ put,(support_table_branch book root false rr bm table).mpr trace⟩

end IU13B1.NativeProjection
