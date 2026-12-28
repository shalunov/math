import SharpFiniteAssignmentsOld
import SharpPrefixAssignment
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

/-- Actual presented original forcing preserves and reflects whether
an old graph is a function between two old domains. -/
theorem sharp_original_map_iff (M : Presentation O) (g : Generic O G)
    (F A B : V.obj) :
    V.Map F A B ↔ (extension M g).Map (check M g F) (check M g A) (check M g B) := by
  let E := extension M g
  let j := check M g
  change V.Map F A B ↔ E.Map (j F) (j A) (j B)
  constructor
  · intro mf
    have app (i : V.obj) (hi : V.mem i A) :
        E.app (j F) (j i) = j (V.app F i) := by
      apply E.laws.application
      · exact (old_edge M g _ _ _).mpr (mf.2 i hi).2
      · intro y e
        obtain ⟨t,ht,et⟩ := ((extension_spec M g).1 _ _).mp e
        obtain ⟨k,_,rfl⟩ := mf.1 _ ht
        have u := (old_ordered M g k (V.app F k)).symm.trans et
        obtain ⟨ik,r⟩ := ordered_inj (M := E) u
        have q := (extension_spec M g).2.1 ik
        exact r.symm.trans (congrArg (j ∘ V.app F) q)
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨t,ht,rfl⟩ := ((extension_spec M g).1 _ _).mp hz
      obtain ⟨i,hi,rfl⟩ := mf.1 _ ht
      refine ⟨j i,(sharp_ground_membership M g _ _).mpr hi,?_⟩
      rw [app i hi]
      exact old_ordered M g _ _
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := ((extension_spec M g).1 _ _).mp hz
      rw [app i hi]
      exact ⟨(sharp_ground_membership M g _ _).mpr (mf.2 i hi).1,
        (old_edge M g _ _ _).mpr (mf.2 i hi).2⟩
  · intro mf
    have value (i : V.obj) (hi : V.mem i A) :
        ∃ y, V.mem y B ∧ V.atPair F i y ∧ V.app F i = y := by
      have ii := (sharp_ground_membership M g i A).mpr hi
      obtain ⟨y,hy,e⟩ := ((extension_spec M g).1 _ _).mp (mf.2 (j i) ii).1
      have a : E.atPair (j F) (j i) (j y) := by
        rw [show j y = E.app (j F) (j i) from e]
        exact (mf.2 (j i) ii).2
      have a' := (old_edge M g F i y).mp a
      refine ⟨y,hy,a',V.laws.application _ _ _ a' ?_⟩
      intro y' b
      have eq := map_at mf ((old_edge M g F i y').mpr b)
      exact (extension_spec M g).2.1 (eq.symm.trans e.symm)
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨i,hi,e⟩ := mf.1 (j z) ((sharp_ground_membership M g z F).mpr hz)
      obtain ⟨k,hk,rfl⟩ := ((extension_spec M g).1 _ _).mp hi
      obtain ⟨y,_,r,fy⟩ := value k hk
      rw [map_at mf ((old_edge M g F k y).mpr r)] at e
      exact ⟨k,hk,(extension_spec M g).2.1 (e.trans (old_ordered M g k y).symm) |>.trans
        (congrArg (V.ordered k) fy.symm)⟩
    · intro i hi
      obtain ⟨y,hy,a,eq⟩ := value i hi
      exact ⟨eq.symm ▸ hy,eq.symm ▸ a⟩

end IU13B2.Dyadic.InternalTree.Loom
