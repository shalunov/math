import DouchaAugmentedPivotGood16410

/-! Actual indexed edges keep the same chosen mark in the target
graph, with the literal terminal row ordinal as inactive sentinel. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 110000000
set_option maxRecDepth 25000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawMarkedCorePivotEdge (M : ZFCModel.{0})
    (seed l id omega z one N depth paths lo hi n caps stage before after marks : M.obj) : Prop :=
  (∃ k pivot, RawSelectedPivotStep M seed l id omega z one N depth paths lo hi n caps stage k pivot before after ∧
    M.atPair marks stage k) ∨
  (RawInactivePivotStep M seed id omega z one N depth paths lo hi n caps stage before after ∧ M.atPair marks stage n)

theorem dRawMarkedCorePivotEdge (M : ZFCModel.{0})
    (seed l id omega z one N depth paths lo hi n caps stage before after marks : Nat) :
    M.D (fun s => RawMarkedCorePivotEdge M (s seed) (s l) (s id) (s omega) (s z) (s one) (s N)
      (s depth) (s paths) (s lo) (s hi) (s n) (s caps) (s stage) (s before) (s after) (s marks)) := by
  unfold RawMarkedCorePivotEdge
  exact (D.some (D.some ((dRawSelectedPivotStep M (seed+2) (l+2) (id+2) (omega+2) (z+2) (one+2)
    (N+2) (depth+2) (paths+2) (lo+2) (hi+2) (n+2) (caps+2) (stage+2) 1 0 (before+2) (after+2)).both
      (D.atPair M (marks+2) (stage+2) 1)))).either
    ((dRawInactivePivotStep M seed id omega z one N depth paths lo hi n caps stage before after).both
      (D.atPair M marks stage n))

theorem marked_core_pivot_edge_of_step
    {seed l id N depth paths lo hi n caps stage before r q c t marks A : M.obj}
    (S : M.Map seed n A)
    (H : RawCertifiedPivotEdge M seed l id M.omega M.empty M.one N depth paths lo hi n caps stage before
      (PackPivot M r q c t))
    (P : ProcessedPivotMarks M seed l r id M.empty n N depth paths lo hi (M.succ stage) marks) :
    RawMarkedCorePivotEdge M seed l id M.omega M.empty M.one N depth paths lo hi n caps stage before
      (PackPivot M r q c t) marks := by
  have hs : M.mem stage (M.succ stage) := (M.mem_succ _ _).mpr (.inr rfl)
  rcases H with ⟨k,pivot,act⟩|inactive
  · have ⟨_,_,_,_,w,_,_,_,_,_,pack,_,_,kn,_,_,_,vm,_,_,_⟩ := act
    obtain ⟨eq,_,_,_⟩ := pack_pivot_inj (raw_pack_pivot_iff.mp pack)
    exact .inl ⟨k,pivot,act,(P.relation.2 stage k hs ((M.mem_succ _ _).mpr (.inl kn))).mpr (eq.symm ▸ vm)⟩
  · have ⟨_,_,_,_,_,_,_,_,_,_,seedInactive,_,_⟩ := inactive
    exact .inr ⟨inactive,(P.relation.2 stage n hs ((M.mem_succ _ _).mpr (.inr rfl))).mpr
      (inactive_seed_marks_all S seedInactive)⟩

def RawIndexedAugmentedPivotEdge (M : ZFCModel.{0})
    (Good seed l id omega z one N depth paths lo hi n caps key out : M.obj) : Prop :=
  ∃ stage state before oldMarks after marks next,
    key = M.ordered stage state ∧ state = M.ordered before oldMarks ∧ out = M.ordered after marks ∧
    next = M.succ stage ∧ M.atPair Good stage state ∧ M.atPair Good next out ∧
    RawMarkedCorePivotEdge M seed l id omega z one N depth paths lo hi n caps stage before after marks

theorem dRawIndexedAugmentedPivotEdge (M : ZFCModel.{0})
    (Good seed l id omega z one N depth paths lo hi n caps key out : Nat) :
    M.D (fun s => RawIndexedAugmentedPivotEdge M (s Good) (s seed) (s l) (s id) (s omega) (s z) (s one)
      (s N) (s depth) (s paths) (s lo) (s hi) (s n) (s caps) (s key) (s out)) := by
  unfold RawIndexedAugmentedPivotEdge
  iterate 7 apply D.some
  apply D.both (D.orderedEq M (key+7) 6 5)
  apply D.both (D.orderedEq M 5 4 3)
  apply D.both (D.orderedEq M (out+7) 2 1)
  apply D.both (D.succEq M 0 6)
  apply D.both (D.atPair M (Good+7) 6 5)
  apply D.both (D.atPair M (Good+7) 0 (out+7))
  exact dRawMarkedCorePivotEdge M (seed+7) (l+7) (id+7) (omega+7) (z+7) (one+7)
    (N+7) (depth+7) (paths+7) (lo+7) (hi+7) (n+7) (caps+7) 6 4 2 1

structure IndexedAugmentedPivotGraph (M : ZFCModel.{0})
    (Box Good seed l id N depth paths lo hi n caps Keys Edge : M.obj) : Prop where
  keys : M.Product N Box Keys
  graph : M.Rel Keys Box Edge (RawIndexedAugmentedPivotEdge M Good seed l id M.omega M.empty M.one
    N depth paths lo hi n caps)

theorem indexed_augmented_pivot_graph_exists (M : ZFCModel.{0})
    (Box Good seed l id N depth paths lo hi n caps : M.obj) :
    ∃ Keys Edge, IndexedAugmentedPivotGraph M Box Good seed l id N depth paths lo hi n caps Keys Edge := by
  obtain ⟨K,HK⟩ := M.cartesian N Box
  let env := push (Good) (push (seed) (push (l) (push (id) (push (M.omega) (push (M.empty) (push (M.one) (push (N) (push (depth) (push (paths) (push (lo) (push (hi) (push (n) (M.env caps)))))))))))))
  obtain ⟨E,HE⟩ := M.relate K Box env (fun s =>
    RawIndexedAugmentedPivotEdge M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)
      (s 10) (s 11) (s 12) (s 13) (s 14) (s 15) (s 0) (s 1))
    (dRawIndexedAugmentedPivotEdge M 5 6 7 8 9 10 11 12 13 14 15 16 17 18 0 1)
  exact ⟨K,E,HK,HE⟩

end IU16410.DouchaMixed
