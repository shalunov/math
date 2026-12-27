import IU11121CellCode
/-! First-order interpretation of the exact two tree orders. -/
set_option maxHeartbeats 18000000
set_option maxRecDepth 4000
open IU16410 IU16410.ZFCModel IU11121.InternalTree IU11121.Measured
namespace IU11121.Extension
variable {V : ZFCModel.{0}}

macro "solveTree11121" h:term : tactic => `(tactic|
  repeat' first | apply codeCell $h | apply codeCheck $h | apply codeCreature $h | apply codeChild $h | exact (0 : Nat) | apply liftProdSet | apply liftNatAdd | apply liftNatMul | apply liftDiff | apply liftMask | apply liftpowerNat | apply liftNode $h | apply D.atom | apply D.equal | apply D.sub | apply D.atPair | apply D.graph | apply D.equi | apply D.atMost | apply D.orderedEq | apply D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tNumeral | apply tApp $h | apply tOrdered | apply tSucc | apply tArity $h | apply dKind | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftequi | apply liftatMost | apply liftatPair | apply D.both | apply D.either | apply D.iff | apply D.neg | apply D.imp | apply D.some | apply D.every)

theorem codeTree (std : StandardApp V) (d : Kind) (a0 a1 a2 a3 a4 : Nat) :
    V.D (fun e => InternalTree.Tree V.toSets d (e a0) (e a1) (e a2) (e a3) (e a4)) := by
  unfold InternalTree.Tree
  solveTree11121 std


macro "solveNorms11121" h:term : tactic => `(tactic|
  repeat' first | apply codeCell $h | apply codeCheck $h | apply codeCreature $h | apply codeChild $h | apply codeTree $h | exact (0 : Nat) | apply liftProdSet | apply liftNatAdd | apply liftNatMul | apply liftDiff | apply liftMask | apply liftpowerNat | apply liftNode $h | apply D.atom | apply D.equal | apply D.sub | apply D.atPair | apply D.graph | apply D.equi | apply D.atMost | apply D.orderedEq | apply D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tNumeral | apply tApp $h | apply tOrdered | apply tSucc | apply tArity $h | apply dKind | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftequi | apply liftatMost | apply liftatPair | apply D.both | apply D.either | apply D.iff | apply D.neg | apply D.imp | apply D.some | apply D.every)

theorem codeNorms (std : StandardApp V) (a0 a1 : Nat) :
    V.D (fun e => InternalTree.Norms V.toSets (e a0) (e a1)) := by
  unfold InternalTree.Norms
  solveNorms11121 std


macro "solveLocalBound11121" h:term : tactic => `(tactic|
  repeat' first | apply codeCell $h | apply codeCheck $h | apply codeCreature $h | apply codeChild $h | apply codeTree $h | apply codeNorms $h | exact (0 : Nat) | apply liftProdSet | apply liftNatAdd | apply liftNatMul | apply liftDiff | apply liftMask | apply liftpowerNat | apply liftNode $h | apply D.atom | apply D.equal | apply D.sub | apply D.atPair | apply D.graph | apply D.equi | apply D.atMost | apply D.orderedEq | apply D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tNumeral | apply tApp $h | apply tOrdered | apply tSucc | apply tArity $h | apply dKind | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftequi | apply liftatMost | apply liftatPair | apply D.both | apply D.either | apply D.iff | apply D.neg | apply D.imp | apply D.some | apply D.every)

theorem codeLocalBound (std : StandardApp V) (d : Kind) (a0 a1 a2 a3 a4 a5 : Nat) :
    V.D (fun e => InternalTree.LocalBound V.toSets d (e a0) (e a1) (e a2) (e a3) (e a4) (e a5)) := by
  unfold InternalTree.LocalBound
  solveLocalBound11121 std


macro "solvePositive11121" h:term : tactic => `(tactic|
  repeat' first | apply codeCell $h | apply codeCheck $h | apply codeCreature $h | apply codeChild $h | apply codeTree $h | apply codeNorms $h | apply codeLocalBound $h | exact (0 : Nat) | apply liftProdSet | apply liftNatAdd | apply liftNatMul | apply liftDiff | apply liftMask | apply liftpowerNat | apply liftNode $h | apply D.atom | apply D.equal | apply D.sub | apply D.atPair | apply D.graph | apply D.equi | apply D.atMost | apply D.orderedEq | apply D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tNumeral | apply tApp $h | apply tOrdered | apply tSucc | apply tArity $h | apply dKind | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftequi | apply liftatMost | apply liftatPair | apply D.both | apply D.either | apply D.iff | apply D.neg | apply D.imp | apply D.some | apply D.every)

theorem codePositive (std : StandardApp V) (d : Kind) (a0 a1 a2 a3 : Nat) :
    V.D (fun e => InternalTree.Positive V.toSets d (e a0) (e a1) (e a2) (e a3)) := by
  unfold InternalTree.Positive
  solvePositive11121 std


macro "solveCondition11121" h:term : tactic => `(tactic|
  repeat' first | apply codeCell $h | apply codeCheck $h | apply codeCreature $h | apply codeChild $h | apply codeTree $h | apply codeNorms $h | apply codeLocalBound $h | apply codePositive $h | exact (0 : Nat) | apply liftProdSet | apply liftNatAdd | apply liftNatMul | apply liftDiff | apply liftMask | apply liftpowerNat | apply liftNode $h | apply D.atom | apply D.equal | apply D.sub | apply D.atPair | apply D.graph | apply D.equi | apply D.atMost | apply D.orderedEq | apply D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tNumeral | apply tApp $h | apply tOrdered | apply tSucc | apply tArity $h | apply dKind | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftequi | apply liftatMost | apply liftatPair | apply D.both | apply D.either | apply D.iff | apply D.neg | apply D.imp | apply D.some | apply D.every)

theorem codeCondition (std : StandardApp V) (d : Kind) (a0 a1 a2 : Nat) :
    V.D (fun e => InternalTree.Condition V.toSets d (e a0) (e a1) (e a2)) := by
  unfold InternalTree.Condition
  solveCondition11121 std


macro "solveRefines11121" h:term : tactic => `(tactic|
  repeat' first | apply codeCell $h | apply codeCheck $h | apply codeCreature $h | apply codeChild $h | apply codeTree $h | apply codeNorms $h | apply codeLocalBound $h | apply codePositive $h | apply codeCondition $h | exact (0 : Nat) | apply liftProdSet | apply liftNatAdd | apply liftNatMul | apply liftDiff | apply liftMask | apply liftpowerNat | apply liftNode $h | apply D.atom | apply D.equal | apply D.sub | apply D.atPair | apply D.graph | apply D.equi | apply D.atMost | apply D.orderedEq | apply D.succEq | apply tIndex | apply tEmpty | apply tOmega | apply tOne | apply tTwo | apply tNumeral | apply tApp $h | apply tOrdered | apply tSucc | apply tArity $h | apply dKind | apply liftatom | apply lifteq | apply liftgraph | apply liftsub | apply liftequi | apply liftatMost | apply liftatPair | apply D.both | apply D.either | apply D.iff | apply D.neg | apply D.imp | apply D.some | apply D.every)

theorem codeRefines (std : StandardApp V) (a0 a1 : Nat) :
    V.D (fun e => InternalTree.Refines V.toSets (e a0) (e a1)) := by
  unfold InternalTree.Refines
  solveRefines11121 std

end IU11121.Extension
