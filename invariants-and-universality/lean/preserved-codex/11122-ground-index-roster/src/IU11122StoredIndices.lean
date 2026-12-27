import IU11122IndexRestriction

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S β g E H K Z C I C₀ f h D U E' : V.obj}
variable {k z J W A π Q B ρ N O d α e R Y G M L T P x i n l : V.obj}

/-- The list is the literal second component of the stored nested pair.
The last clause fixes its identity for every valid decomposition of W(x). -/
def StoredIndices (V : ZFCModel.{0}) (k S z W A N x l : V.obj) :=
  (∃ r s, V.app W x = V.ordered (V.app A x) (V.ordered l r) ∧ Roster V k s l) ∧
  RowsAt V k S z l (V.app N x) ∧
  ∀ a m r, V.app W x = V.ordered a (V.ordered m r) → l = m

theorem stored_indices (cm : CodeMap V k X J L T W P A)
    (sc : SymbolChart V k S z X J W A π Q B ρ N O K d α β e R) (mx : V.mem x X) :
    ∃ l, StoredIndices V k S z W A N x l := by
  obtain ⟨l,r,s,pair,roster⟩ := original_roster cm mx
  refine ⟨l,⟨r,s,pair,roster⟩,sc.rows x mx _ _ _ pair,?_⟩
  intro a m t eq
  exact (ordered_inj (M := V) (ordered_inj (M := V) (pair.symm.trans eq)).2).1

/-- The empty object here comes directly from the stored data. There is
no application of an index list to n when k is empty. -/
theorem stored_indices_empty (row : StoredIndices V k S z W A N x l)
    (empty : k = V.empty) :
    l = V.empty ∧ ∀ n, V.mem n V.omega → ZeroCut V (V.app (V.app N x) n) := by
  rcases row.2.1.2 with ⟨_,nil,dummy⟩ | ⟨ml,_⟩
  · exact ⟨nil,dummy⟩
  have hit := (ml.2 _ V.laws.infinity.1.1).1
  rw [empty] at hit
  exact (V.laws.empty_spec _ hit).elim

/-- Every retained symbol decodes through the actual inverse to the
original entry, including repeated and padded indices. -/
def RestrictedRow (V : ZFCModel.{0}) (I C₀ z h N x l : V.obj) :=
  V.Map l V.omega I ∧ ∀ n, V.mem n V.omega →
    V.mem (V.app l n) I ∧ V.mem (V.app (V.app N x) n) C₀ ∧
    V.app (V.app N x) n = V.app z (V.app l n) ∧
    V.app h (V.app (V.app N x) n) = V.app l n

theorem restrict_stored_indices (res : IndexRestriction V k z C I C₀ f h)
    (row : StoredIndices V k S z W A N x l) (ne : k ≠ V.empty)
    (retained : ∀ n, V.mem n V.omega → V.mem (V.app (V.app N x) n) C) :
    RestrictedRow V I C₀ z h N x l := by
  obtain ⟨ml,labels⟩ := row.2.1.2.resolve_left (fun a => ne a.1)
  have inside (n) (mn : V.mem n V.omega) : V.mem (V.app l n) I := by
    apply (res.values _).mpr
    rw [← labels n mn]
    exact ⟨(ml.2 _ mn).1,retained _ mn⟩
  refine ⟨⟨ml.1,fun n mn => ⟨inside n mn,(ml.2 _ mn).2⟩⟩,?_⟩
  intro n mn
  have mi := inside n mn
  have eq := (labels n mn).trans (res.entry _ mi).symm
  refine ⟨mi,?_,labels n mn,?_⟩
  · rw [eq]
    exact (res.forward.2 _ mi).1
  rw [eq]
  exact res.left _ mi

end
end IU11122
