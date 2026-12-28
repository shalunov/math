import IU11121RowsUniformCell
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}

open IU16410.CohenRealization
namespace UniversalCode
variable {t0 t1 t2 : UT}

macro "univCell11121" : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply UniversalCode.growthC |
    apply UniversalCode.scaleC |
    apply UniversalCode.childC |
    apply UniversalCode.creatureC |
    apply UniversalCode.checkC |
    apply UniversalCode.prodC |
    apply UniversalCode.prodCT |
    apply UniversalCode.addC |
    apply UniversalCode.addCT |
    apply UniversalCode.mulC |
    apply UniversalCode.mulCT |
    apply UniversalCode.diffC |
    apply UniversalCode.diffCT |
    apply UniversalCode.maskC |
    apply UniversalCode.maskCT |
    apply UniversalCode.powC |
    apply UniversalCode.powCT |
    apply UniversalCode.nodeC |
    apply UniversalCode.nodeCT |
    apply UniversalCode.cellC |
    apply UniversalCode.mapping |
    apply UniversalCode.leCard |
    apply UniversalCode.eqCard |
    apply UniversalCode.mapT |
    apply UniversalCode.leCardT |
    apply UniversalCode.eqCardT |
    apply UniversalCode.atom |
    apply UniversalCode.equal |
    apply UniversalCode.entry |
    apply UniversalCode.pair |
    apply UniversalCode.subset |
    apply UniversalCode.app |
    apply UniversalCode.successor |
    apply UniversalCode.kindEq |
    apply UniversalCode.both |
    apply UniversalCode.either |
    apply UniversalCode.iff |
    apply UniversalCode.neg |
    apply UniversalCode.imp |
    apply UniversalCode.some |
    apply UniversalCode.every |
    apply UniversalCode.index |
    apply UniversalCode.nil |
    apply UniversalCode.om |
    apply UniversalCode.oneCode |
    apply UniversalCode.twoCode |
    apply UniversalCode.natCode |
    apply UniversalCode.ap |
    apply UniversalCode.opair |
    apply UniversalCode.inc |
    apply UniversalCode.width |
    apply UniversalCode.memT |
    apply UniversalCode.eqT |
    apply UniversalCode.entryT |
    apply UniversalCode.subT)

theorem treeC (d : Measured.Kind) (j0 j1 j2 j3 j4 : ℕ) :
    UniversalCode (fun M s => InternalTree.Tree M.toSets d (s j0) (s j1) (s j2) (s j3) (s j4)) := by
  unfold InternalTree.Tree 
  univCell11121

theorem normC (j0 j1 : ℕ) :
    UniversalCode (fun M s => InternalTree.Norms M.toSets (s j0) (s j1)) := by
  unfold InternalTree.Norms 
  univCell11121

theorem localC (d : Measured.Kind) (j0 j1 j2 j3 j4 j5 : ℕ) :
    UniversalCode (fun M s => InternalTree.LocalBound M.toSets d (s j0) (s j1) (s j2) (s j3) (s j4) (s j5)) := by
  unfold InternalTree.LocalBound 
  univCell11121

theorem refineC (j0 j1 : ℕ) :
    UniversalCode (fun M s => InternalTree.Refines M.toSets (s j0) (s j1)) := by
  unfold InternalTree.Refines 
  univCell11121

macro "univBranch11121" : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply UniversalCode.localC |
    apply UniversalCode.growthC |
    apply UniversalCode.scaleC |
    apply UniversalCode.childC |
    apply UniversalCode.creatureC |
    apply UniversalCode.checkC |
    apply UniversalCode.prodC |
    apply UniversalCode.prodCT |
    apply UniversalCode.addC |
    apply UniversalCode.addCT |
    apply UniversalCode.mulC |
    apply UniversalCode.mulCT |
    apply UniversalCode.diffC |
    apply UniversalCode.diffCT |
    apply UniversalCode.maskC |
    apply UniversalCode.maskCT |
    apply UniversalCode.powC |
    apply UniversalCode.powCT |
    apply UniversalCode.nodeC |
    apply UniversalCode.nodeCT |
    apply UniversalCode.cellC |
    apply UniversalCode.mapping |
    apply UniversalCode.leCard |
    apply UniversalCode.eqCard |
    apply UniversalCode.mapT |
    apply UniversalCode.leCardT |
    apply UniversalCode.eqCardT |
    apply UniversalCode.atom |
    apply UniversalCode.equal |
    apply UniversalCode.entry |
    apply UniversalCode.pair |
    apply UniversalCode.subset |
    apply UniversalCode.app |
    apply UniversalCode.successor |
    apply UniversalCode.kindEq |
    apply UniversalCode.both |
    apply UniversalCode.either |
    apply UniversalCode.iff |
    apply UniversalCode.neg |
    apply UniversalCode.imp |
    apply UniversalCode.some |
    apply UniversalCode.every |
    apply UniversalCode.index |
    apply UniversalCode.nil |
    apply UniversalCode.om |
    apply UniversalCode.oneCode |
    apply UniversalCode.twoCode |
    apply UniversalCode.natCode |
    apply UniversalCode.ap |
    apply UniversalCode.opair |
    apply UniversalCode.inc |
    apply UniversalCode.width |
    apply UniversalCode.memT |
    apply UniversalCode.eqT |
    apply UniversalCode.entryT |
    apply UniversalCode.subT)

theorem positiveC (d : Measured.Kind) (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => InternalTree.Positive M.toSets d (s j0) (s j1) (s j2) (s j3)) := by
  unfold InternalTree.Positive 
  univBranch11121

macro "univTree11121" : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply UniversalCode.treeC |
    apply UniversalCode.normC |
    apply UniversalCode.positiveC |
    apply UniversalCode.growthC |
    apply UniversalCode.scaleC |
    apply UniversalCode.childC |
    apply UniversalCode.creatureC |
    apply UniversalCode.checkC |
    apply UniversalCode.prodC |
    apply UniversalCode.prodCT |
    apply UniversalCode.addC |
    apply UniversalCode.addCT |
    apply UniversalCode.mulC |
    apply UniversalCode.mulCT |
    apply UniversalCode.diffC |
    apply UniversalCode.diffCT |
    apply UniversalCode.maskC |
    apply UniversalCode.maskCT |
    apply UniversalCode.powC |
    apply UniversalCode.powCT |
    apply UniversalCode.nodeC |
    apply UniversalCode.nodeCT |
    apply UniversalCode.cellC |
    apply UniversalCode.mapping |
    apply UniversalCode.leCard |
    apply UniversalCode.eqCard |
    apply UniversalCode.mapT |
    apply UniversalCode.leCardT |
    apply UniversalCode.eqCardT |
    apply UniversalCode.atom |
    apply UniversalCode.equal |
    apply UniversalCode.entry |
    apply UniversalCode.pair |
    apply UniversalCode.subset |
    apply UniversalCode.app |
    apply UniversalCode.successor |
    apply UniversalCode.kindEq |
    apply UniversalCode.both |
    apply UniversalCode.either |
    apply UniversalCode.iff |
    apply UniversalCode.neg |
    apply UniversalCode.imp |
    apply UniversalCode.some |
    apply UniversalCode.every |
    apply UniversalCode.index |
    apply UniversalCode.nil |
    apply UniversalCode.om |
    apply UniversalCode.oneCode |
    apply UniversalCode.twoCode |
    apply UniversalCode.natCode |
    apply UniversalCode.ap |
    apply UniversalCode.opair |
    apply UniversalCode.inc |
    apply UniversalCode.width |
    apply UniversalCode.memT |
    apply UniversalCode.eqT |
    apply UniversalCode.entryT |
    apply UniversalCode.subT)

theorem conditionC (d : Measured.Kind) (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => InternalTree.Condition M.toSets d (s j0) (s j1) (s j2)) := by
  unfold InternalTree.Condition 
  univTree11121


end UniversalCode

def IterandData (V : ZFCModel.{0}) (κ : Measured.Kind) (C E : V.obj) :=
  ∃ Φ N, Scale V.toSets Φ N ∧
    (∀ a, V.mem a C ↔ InternalTree.Condition V.toSets κ Φ N a) ∧
    ∀ a b, V.atPair E a b ↔ InternalTree.Condition V.toSets κ Φ N a ∧
      InternalTree.Condition V.toSets κ Φ N b ∧ InternalTree.Refines V.toSets a b

theorem uniform_iterand (κ : Measured.Kind) :
    UniversalCode (fun M s => IterandData M κ (s 0) (s 1)) := by
  unfold IterandData
  repeat' first | apply UniversalCode.scaleC | apply UniversalCode.conditionC |
    apply UniversalCode.refineC | apply UniversalCode.entry | apply UniversalCode.atom |
    apply UniversalCode.some | apply UniversalCode.both | apply UniversalCode.iff |
    apply UniversalCode.every

theorem iterand_exists (std : StandardApp V) (κ : Measured.Kind) :
    ∃ C E, IterandData V κ C E := by
  obtain ⟨Φ,N,sc⟩ := internal_tree_scale V
  obtain ⟨P⟩ := tree_code std κ Φ N
  exact ⟨P.carrier,P.edges,Φ,N,sc,P.valid,P.edge⟩

end
end IU11121.Spectra.FreshRows
