import IU11121Lift
/-! The arithmetic, masks and local predicates of the two internal iterands. -/
set_option maxHeartbeats 18000000
set_option maxRecDepth 4000
open IU16410 IU16410.ZFCModel IU11121.InternalTree IU11121.Measured
namespace IU11121.Extension
variable {V : ZFCModel.{0}}

theorem codeProdSet (V : ZFCModel.{0}) (a0 a1 a2 : Nat) :
    V.D (fun e => ProdSet V.toSets (e a0) (e a1) (e a2)) := by
  unfold ProdSet
  treeCode V

theorem codeNatAdd (V : ZFCModel.{0}) (a0 a1 a2 : Nat) :
    V.D (fun e => NatAdd V.toSets (e a0) (e a1) (e a2)) := by
  unfold NatAdd
  treeCode V

theorem codeNatMul (V : ZFCModel.{0}) (a0 a1 a2 : Nat) :
    V.D (fun e => NatMul V.toSets (e a0) (e a1) (e a2)) := by
  unfold NatMul
  treeCode V

theorem codeDiff (V : ZFCModel.{0}) (a0 a1 a2 : Nat) :
    V.D (fun e => Diff V.toSets (e a0) (e a1) (e a2)) := by
  unfold Diff
  treeCode V

theorem codeMask (V : ZFCModel.{0}) (a0 a1 : Nat) :
    V.D (fun e => InternalTree.Mask V.toSets (e a0) (e a1)) := by
  unfold InternalTree.Mask
  apply D.some
  exact (D.sub V 0 (a0+1)).both (liftgraph (tIndex V (a1+1)) (tIndex V 0) (tTwo V))

theorem codepowerNat (V : ZFCModel.{0}) (a0 a1 a2 : Nat) :
    V.D (fun e => InternalTree.powerNat V.toSets (e a0) (e a1) (e a2)) := by
  unfold InternalTree.powerNat
  treeCode V


theorem liftProdSet {t0 t1 t2 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) :
    V.D (fun e => ProdSet V.toSets (t0 e) (t1 e) (t2 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ ProdSet V.toSets x0 x1 x2) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    apply D.some
    apply D.both (h2 3 0)
    exact codeProdSet V 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem liftNatAdd {t0 t1 t2 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) :
    V.D (fun e => NatAdd V.toSets (t0 e) (t1 e) (t2 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ NatAdd V.toSets x0 x1 x2) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    apply D.some
    apply D.both (h2 3 0)
    exact codeNatAdd V 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem liftNatMul {t0 t1 t2 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) :
    V.D (fun e => NatMul V.toSets (t0 e) (t1 e) (t2 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ NatMul V.toSets x0 x1 x2) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    apply D.some
    apply D.both (h2 3 0)
    exact codeNatMul V 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem liftDiff {t0 t1 t2 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) :
    V.D (fun e => Diff V.toSets (t0 e) (t1 e) (t2 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ Diff V.toSets x0 x1 x2) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    apply D.some
    apply D.both (h2 3 0)
    exact codeDiff V 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem liftMask {t0 t1 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) :
    V.D (fun e => InternalTree.Mask V.toSets (t0 e) (t1 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ InternalTree.Mask V.toSets x0 x1) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    exact codeMask V 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem liftpowerNat {t0 t1 t2 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) :
    V.D (fun e => InternalTree.powerNat V.toSets (t0 e) (t1 e) (t2 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ InternalTree.powerNat V.toSets x0 x1 x2) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    apply D.some
    apply D.both (h2 3 0)
    exact codepowerNat V 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem liftNode (std : StandardApp V) (d : Kind) {t0 t1 t2 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) :
    V.D (fun e => InternalTree.Node V.toSets d (t0 e) (t1 e) (t2 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ InternalTree.Node V.toSets d x0 x1 x2) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    apply D.some
    apply D.both (h2 3 0)
    exact codeNode std d 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]


macro "cellCode" h:term : tactic => `(tactic|
  repeat' first | apply liftProdSet | apply liftNatAdd | apply liftNatMul | apply liftDiff | apply liftMask | apply liftpowerNat | apply liftNode $h | apply D.atom | apply D.equal | apply D.sub | apply D.atPair | apply D.graph | apply D.equi | apply D.atMost | apply D.orderedEq | apply D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tNumeral | apply tApp $h | apply tOrdered | apply tSucc | apply tArity $h | apply dKind | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftequi | apply liftatMost | apply liftatPair | apply D.both | apply D.either | apply D.iff | apply D.neg | apply D.imp | apply D.some | apply D.every)


theorem codeChild (std : StandardApp V) (d : Kind) (a0 a1 a2 a3 a4 : Nat) :
    V.D (fun e => InternalTree.Child V.toSets d (e a0) (e a1) (e a2) (e a3) (e a4)) := by
  unfold InternalTree.Child
  cellCode std


theorem codeCreature (std : StandardApp V) (d : Kind) (a0 a1 a2 a3 a4 a5 : Nat) :
    V.D (fun e => InternalTree.Creature V.toSets d (e a0) (e a1) (e a2) (e a3) (e a4) (e a5)) := by
  unfold InternalTree.Creature
  cellCode std <;> exact 0


theorem codeCheck (std : StandardApp V) (d : Kind) (a0 a1 a2 a3 : Nat) :
    V.D (fun e => InternalTree.Check V.toSets d (e a0) (e a1) (e a2) (e a3)) := by
  unfold InternalTree.Check
  cellCode std
  exact 0


end IU11121.Extension
