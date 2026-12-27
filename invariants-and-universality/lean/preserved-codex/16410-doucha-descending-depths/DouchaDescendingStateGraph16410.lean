import DouchaDescendingDepths16410

/-! First-order invariant for a descending list of actual tree depths. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 47000000
set_option maxRecDepth 17000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawLevelsDone (M : ZFCModel.{0}) (N depth order val id stage : M.obj) : Prop :=
  ∀ j k t, M.mem j stage → M.atPair order j k → M.mem t N → M.atPair depth t k → M.atPair val t id

theorem dRawLevelsDone (M : ZFCModel.{0}) (N depth order val id stage : Nat) :
    M.D (fun e => RawLevelsDone M (e N) (e depth) (e order) (e val) (e id) (e stage)) := by
  unfold RawLevelsDone
  repeat first | apply D.atPair | apply D.atom | apply D.every | apply D.imp

theorem raw_levels_done_iff {N depth order val id stage count levels O B : M.obj}
    (D : M.Map depth N O) (S : M.Map order count levels) (V : M.Map val N B) (le : M.sub stage count) :
    RawLevelsDone M N depth order val id stage ↔
      ∀ j, M.mem j stage → ∀ t, M.mem t N → M.app depth t = M.app order j → M.app val t = id := by
  constructor
  · intro H j jj t tn dep
    exact map_at V (H j _ t jj (S.2 _ (le _ jj)).2 tn (dep ▸ (D.2 _ tn).2))
  · intro H j k t jj jk tn td
    have eq := (map_at D td).trans (map_at S jk).symm
    exact H j jj _ tn eq ▸ (V.2 _ tn).2

def RawDescendingGood (M : ZFCModel.{0})
    (B L R A mul uId omega z d e n top flags costs N space parent depth paths lo hi x y order bId stage state : M.obj) : Prop :=
  ∃ l r p q val, RawPackState M state l r p q val ∧
    RawSlimStepState M B L R A mul uId omega z d e n top flags costs N space parent depth paths lo hi x y l r p q val ∧
    RawLevelsDone M N depth order val bId stage

theorem dRawDescendingGood (M : ZFCModel.{0})
    (B L R A mul uId omega z d e n top flags costs N space parent depth paths lo hi x y order bId stage state : Nat) :
    M.D (fun s => RawDescendingGood M (s B) (s L) (s R) (s A) (s mul) (s uId) (s omega) (s z)
      (s d) (s e) (s n) (s top) (s flags) (s costs) (s N) (s space) (s parent) (s depth) (s paths)
      (s lo) (s hi) (s x) (s y) (s order) (s bId) (s stage) (s state)) := by
  unfold RawDescendingGood
  iterate 5 apply D.some
  exact (dRawPackState M (state+5) 4 3 2 1 0).both
    ((dRawSlimStepState M (B+5) (L+5) (R+5) (A+5) (mul+5) (uId+5) (omega+5) (z+5)
      (d+5) (e+5) (n+5) (top+5) (flags+5) (costs+5) (N+5) (space+5) (parent+5) (depth+5)
      (paths+5) (lo+5) (hi+5) (x+5) (y+5) 4 3 2 1 0).both
    (dRawLevelsDone M (N+5) (depth+5) (order+5) 0 (bId+5) (stage+5)))

theorem descending_good_graph (M : ZFCModel.{0}) (N Box count B L R A mul uId d e n flags costs
    space parent depth paths lo hi x y order bId : M.obj) :
    ∃ Good, M.Rel (M.succ count) Box Good (fun i s =>
      RawDescendingGood M B L R A mul uId M.omega M.empty d e n (M.succ n) flags costs N space parent depth
        paths lo hi x y order bId i s) := by
  let params := push B (push L (push R (push A (push mul (push uId (push M.omega (push M.empty (push d (push e (push n (push (M.succ n) (push flags (push costs (push N (push space (push parent (push depth (push paths (push lo (push hi (push x (push y (push order (M.env bId))))))))))))))))))))))))
  obtain ⟨G,HG⟩ := M.relate (M.succ count) Box params (fun s =>
    RawDescendingGood M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)
      (s 10) (s 11) (s 12) (s 13) (s 14) (s 15) (s 16) (s 17) (s 18) (s 19)
      (s 20) (s 21) (s 22) (s 23) (s 24) (s 25) (s 26) (s 0) (s 1))
    (dRawDescendingGood M 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 0 1)
  exact ⟨G,HG⟩

/-- Per-depth observable transition: normalize the selected depth and
retain the literal value graph on all larger depths. -/
def RawDepthUpdate (M : ZFCModel.{0}) (N depth k old new id : M.obj) : Prop :=
  (∀ t, M.mem t N → M.atPair depth t k → M.atPair new t id) ∧
    RawDeeperKeeps M N depth k old new

theorem dRawDepthUpdate (M : ZFCModel.{0}) (N depth k old new id : Nat) :
    M.D (fun e => RawDepthUpdate M (e N) (e depth) (e k) (e old) (e new) (e id)) := by
  unfold RawDepthUpdate
  apply D.both _ (dRawDeeperKeeps M N depth k old new)
  repeat first | apply D.atPair | apply D.atom | apply D.every | apply D.imp

def RawDepthEdge (M : ZFCModel.{0}) (N depth order id key out : M.obj) : Prop :=
  ∃ i s l r p q old l' r' p' q' new k,
    key = M.ordered i s ∧ RawPackState M s l r p q old ∧ RawPackState M out l' r' p' q' new ∧
    M.atPair order i k ∧ RawDepthUpdate M N depth k old new id

theorem dRawDepthEdge (M : ZFCModel.{0}) (N depth order id key out : Nat) :
    M.D (fun e => RawDepthEdge M (e N) (e depth) (e order) (e id) (e key) (e out)) := by
  unfold RawDepthEdge
  iterate 13 apply D.some
  exact (D.orderedEq M (key+13) 12 11).both ((dRawPackState M 11 10 9 8 7 6).both
    ((dRawPackState M (out+13) 5 4 3 2 1).both ((D.atPair M (order+13) 12 0).both
    (dRawDepthUpdate M (N+13) (depth+13) 0 6 1 (id+13)))))

theorem descending_edge_graph (M : ZFCModel.{0}) (N depth order id count Box : M.obj) :
    ∃ Keys Edge, M.Product count Box Keys ∧ M.Rel Keys Box Edge (RawDepthEdge M N depth order id) := by
  obtain ⟨Keys,K⟩ := M.cartesian count Box
  obtain ⟨E,H⟩ := M.relate Keys Box (push N (push depth (push order (M.env id))))
    (fun s => RawDepthEdge M (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (dRawDepthEdge M 5 6 7 8 0 1)
  exact ⟨Keys,E,K,H⟩

end IU16410.DouchaMixed

