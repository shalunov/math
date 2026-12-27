import DouchaAugmentedPivotState16410

/-! The stronger Good relation retains the original Good read,
actual attached processed graph, seed on the suffix and exact cap. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 107000000
set_option maxRecDepth 24900

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawAugmentedPivotGood (M : ZFCModel.{0})
    (CoreGood seed l id omega z one n top N depth paths lo hi caps stage state : M.obj) : Prop :=
  ∃ core marks r q costs totals,
    state = M.ordered core marks ∧ RawPackPivot M core r q costs totals ∧
    M.atPair CoreGood stage core ∧
    RawProcessedPivotMarks M seed l r id z top N depth paths lo hi stage marks ∧
    RawFuturePivotSeed M seed r z N depth paths lo hi stage ∧ RawAtPivotCap M caps stage omega z one n totals

theorem dRawAugmentedPivotGood (M : ZFCModel.{0})
    (CoreGood seed l id omega z one n top N depth paths lo hi caps stage state : Nat) :
    M.D (fun s => RawAugmentedPivotGood M (s CoreGood) (s seed) (s l) (s id) (s omega) (s z)
      (s one) (s n) (s top) (s N) (s depth) (s paths) (s lo) (s hi) (s caps) (s stage) (s state)) := by
  unfold RawAugmentedPivotGood
  iterate 6 apply D.some
  apply D.both (D.orderedEq M (state+6) 5 4)
  apply D.both (dRawPackPivot M 5 3 2 1 0)
  apply D.both (D.atPair M (CoreGood+6) (stage+6) 5)
  apply D.both (dRawProcessedPivotMarks M (seed+6) (l+6) 3 (id+6) (z+6) (top+6) (N+6)
    (depth+6) (paths+6) (lo+6) (hi+6) (stage+6) 4)
  exact (dRawFuturePivotSeed M (seed+6) 3 (z+6) (N+6) (depth+6) (paths+6) (lo+6) (hi+6) (stage+6)).both
    (dRawAtPivotCap M (caps+6) (stage+6) (omega+6) (z+6) (one+6) (n+6) 0)

theorem raw_augmented_pivot_good_iff
    {CoreGood seed l id n N depth paths lo hi caps stage r q costs totals marks : M.obj} :
    RawAugmentedPivotGood M CoreGood seed l id M.omega M.empty M.one n (M.succ n)
        N depth paths lo hi caps stage (PackAugmentedPivot M r q costs totals marks) ↔
      M.atPair CoreGood stage (PackPivot M r q costs totals) ∧
        ProcessedPivotMarks M seed l r id M.empty n N depth paths lo hi stage marks ∧
        RawFuturePivotSeed M seed r M.empty N depth paths lo hi stage ∧
        RawAtPivotCap M caps stage M.omega M.empty M.one n totals := by
  constructor
  · rintro ⟨core,marks',r',q',c',t',pack,h,good,processed,future,cap⟩
    obtain ⟨hc,hm⟩ := ordered_inj pack
    obtain ⟨rfl,rfl,rfl,rfl⟩ := pack_pivot_inj (hc.trans (raw_pack_pivot_iff.mp h))
    exact ⟨hc.symm ▸ good,hm.symm ▸ raw_processed_pivot_marks_iff.mp processed,future,cap⟩
  · rintro ⟨good,processed,future,cap⟩
    exact ⟨_,marks,r,q,costs,totals,rfl,raw_pack_pivot_iff.mpr rfl,good,
      raw_processed_pivot_marks_iff.mpr processed,future,cap⟩

structure AugmentedPivotGoodGraph (M : ZFCModel.{0})
    (CoreBox CoreGood seed l id n N depth paths lo hi caps Box Good : M.obj) : Prop where
  box : AugmentedPivotBox M N n CoreBox Box
  graph : M.Rel (M.succ N) Box Good (fun stage state =>
    RawAugmentedPivotGood M CoreGood seed l id M.omega M.empty M.one n (M.succ n)
      N depth paths lo hi caps stage state)

theorem augmented_pivot_good_graph_exists (M : ZFCModel.{0})
    (CoreBox CoreGood seed l id n N depth paths lo hi caps : M.obj) :
    ∃ Box Good, AugmentedPivotGoodGraph M CoreBox CoreGood seed l id n N depth paths lo hi caps Box Good := by
  obtain ⟨Box,HB⟩ := augmented_pivot_box_exists M N n CoreBox
  let env := push (CoreGood) (push (seed) (push (l) (push (id) (push (M.omega) (push (M.empty) (push (M.one) (push (n) (push (M.succ n) (push (N) (push (depth) (push (paths) (push (lo) (push (hi) (M.env caps))))))))))))))
  obtain ⟨G,HG⟩ := M.relate (M.succ N) Box env (fun s =>
    RawAugmentedPivotGood M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10)
      (s 11) (s 12) (s 13) (s 14) (s 15) (s 16) (s 0) (s 1))
    (dRawAugmentedPivotGood M 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 0 1)
  exact ⟨Box,G,HB,HG⟩

theorem augmented_pivot_stage_sub {N stage : M.obj} (Nw : M.mem N M.omega)
    (hs : M.mem stage (M.succ N)) : M.sub stage N :=
  ((M.mem_succ _ _).mp hs).elim (fun h => M.omega_ord.2.1 _ Nw _ h) (fun h => h ▸ fun _ a => a)

theorem AugmentedPivotGoodGraph.read_pack
    {CoreBox CoreGood seed l id n N depth paths lo hi caps Box Good stage r q c t marks : M.obj}
    (H : AugmentedPivotGoodGraph M CoreBox CoreGood seed l id n N depth paths lo hi caps Box Good)
    (edge : M.atPair Good stage (PackAugmentedPivot M r q c t marks)) :
    M.mem (PackAugmentedPivot M r q c t marks) Box ∧
      M.atPair CoreGood stage (PackPivot M r q c t) ∧
      ProcessedPivotMarks M seed l r id M.empty n N depth paths lo hi stage marks ∧
      RawFuturePivotSeed M seed r M.empty N depth paths lo hi stage ∧
      RawAtPivotCap M caps stage M.omega M.empty M.one n t := by
  obtain ⟨s,a,hs,ha,e⟩ := H.graph.1 _ edge
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  exact ⟨ha,raw_augmented_pivot_good_iff.mp ((H.graph.2 _ _ hs ha).mp edge)⟩

theorem AugmentedPivotGoodGraph.publish_pack
    {CoreBox CoreGood seed l id n N depth paths lo hi caps Box Good stage r q c t marks : M.obj}
    (H : AugmentedPivotGoodGraph M CoreBox CoreGood seed l id n N depth paths lo hi caps Box Good)
    (Nw : M.mem N M.omega) (hs : M.mem stage (M.succ N))
    (coreIn : M.mem (PackPivot M r q c t) CoreBox) (edge : M.atPair CoreGood stage (PackPivot M r q c t))
    (processed : ProcessedPivotMarks M seed l r id M.empty n N depth paths lo hi stage marks)
    (future : RawFuturePivotSeed M seed r M.empty N depth paths lo hi stage)
    (cap : RawAtPivotCap M caps stage M.omega M.empty M.one n t) :
    M.mem (PackAugmentedPivot M r q c t marks) Box ∧ M.atPair Good stage (PackAugmentedPivot M r q c t marks) := by
  have inBox := H.box.cover (augmented_pivot_stage_sub Nw hs) coreIn processed
  exact ⟨inBox,(H.graph.2 _ _ hs inBox).mpr (raw_augmented_pivot_good_iff.mpr ⟨edge,processed,future,cap⟩)⟩

end IU16410.DouchaMixed
