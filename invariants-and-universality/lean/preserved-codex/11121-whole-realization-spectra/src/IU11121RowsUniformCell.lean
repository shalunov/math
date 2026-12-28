import IU11121RowsUniformWord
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

macro "univWord11121" : tactic => `(tactic|
  repeat' first | exact (0 : Nat) | apply UniversalCode.prodC |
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

theorem growthC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => InternalTree.Growth M.toSets (s j0) (s j1) (s j2)) := by
  unfold InternalTree.Growth 
  univWord11121

theorem growthT (h0 : UTerm t0) (h1 : UTerm t1) (h2 : UTerm t2) :
    UniversalCode (fun M s => InternalTree.Growth M.toSets (t0 M s) (t1 M s) (t2 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      ∃ x2, x2 = t2 M s ∧
      InternalTree.Growth M.toSets x0 x1 x2) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    apply UniversalCode.some
    apply UniversalCode.both (h2 3 0)
    exact growthC 2 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem scaleC (j0 j1 : ℕ) :
    UniversalCode (fun M s => InternalTree.Scale M.toSets (s j0) (s j1)) := by
  unfold InternalTree.Scale InternalTree.Growth
  univWord11121

theorem childC (d : Measured.Kind) (j0 j1 j2 j3 j4 : ℕ) :
    UniversalCode (fun M s => InternalTree.Child M.toSets d (s j0) (s j1) (s j2) (s j3) (s j4)) := by
  unfold InternalTree.Child 
  univWord11121

theorem creatureC (d : Measured.Kind) (j0 j1 j2 j3 j4 j5 : ℕ) :
    UniversalCode (fun M s => InternalTree.Creature M.toSets d (s j0) (s j1) (s j2) (s j3) (s j4) (s j5)) := by
  unfold InternalTree.Creature 
  univWord11121

theorem checkC (d : Measured.Kind) (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => InternalTree.Check M.toSets d (s j0) (s j1) (s j2) (s j3)) := by
  unfold InternalTree.Check 
  univWord11121


end UniversalCode

end
end IU11121.Spectra.FreshRows
