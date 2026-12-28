import IU11121RowsPreparedLimit
import IU11121RowsUniformOrder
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

variable {n₀ : Iℕ V}
variable {car : V.obj}

open IU16410.CohenRealization
namespace UniversalCode

macro "truncCProof11121" : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply UniversalCode.localC |
    apply UniversalCode.refineC |
    apply UniversalCode.conditionC |
    apply UniversalCode.treeC |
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


theorem truncC (d : Measured.Kind) (j0 j1 j2 j3 j4 j5 : ℕ) :
    UniversalCode (fun M s => Truncation M d (s j0) (s j1) (s j2) (s j3) (s j4) (s j5)) := by
  unfold Truncation 
  truncCProof11121

macro "attainCProof11121" : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply UniversalCode.truncC |
    apply UniversalCode.localC |
    apply UniversalCode.refineC |
    apply UniversalCode.conditionC |
    apply UniversalCode.treeC |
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


theorem attainC (d : Measured.Kind) (j0 j1 j2 j3 j4 j5 j6 : ℕ) :
    UniversalCode (fun M s => Attains M d (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6)) := by
  unfold Attains 
  attainCProof11121

macro "sustainCProof11121" : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply UniversalCode.attainC |
    apply UniversalCode.truncC |
    apply UniversalCode.localC |
    apply UniversalCode.refineC |
    apply UniversalCode.conditionC |
    apply UniversalCode.treeC |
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


theorem sustainC (d : Measured.Kind) (j0 j1 j2 j3 j4 j5 : ℕ) :
    UniversalCode (fun M s => Sustains M d (s j0) (s j1) (s j2) (s j3) (s j4) (s j5)) := by
  unfold Sustains 
  sustainCProof11121

macro "minNormCProof11121" : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply UniversalCode.sustainC |
    apply UniversalCode.attainC |
    apply UniversalCode.truncC |
    apply UniversalCode.localC |
    apply UniversalCode.refineC |
    apply UniversalCode.conditionC |
    apply UniversalCode.treeC |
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


theorem minNormC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => MinNorm M (s j0) (s j1) (s j2)) := by
  unfold MinNorm 
  minNormCProof11121

macro "guardCProof11121" : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply UniversalCode.minNormC |
    apply UniversalCode.sustainC |
    apply UniversalCode.attainC |
    apply UniversalCode.truncC |
    apply UniversalCode.localC |
    apply UniversalCode.refineC |
    apply UniversalCode.conditionC |
    apply UniversalCode.treeC |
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


theorem guardC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => Guarded M (s j0) (s j1) (s j2)) := by
  unfold Guarded 
  guardCProof11121


end UniversalCode

end
end IU11121.Spectra.FreshRows
