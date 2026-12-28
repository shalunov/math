import IU11121RowsUniformMap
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

macro "univMap11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.mapping |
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

theorem prodC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => IU11121.ProdSet M.toSets (s j0) (s j1) (s j2)) := by
  unfold IU11121.ProdSet 
  univMap11121

theorem prodCT (h0 : UTerm t0) (h1 : UTerm t1) (h2 : UTerm t2) :
    UniversalCode (fun M s => IU11121.ProdSet M.toSets (t0 M s) (t1 M s) (t2 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      ∃ x2, x2 = t2 M s ∧
      IU11121.ProdSet M.toSets x0 x1 x2) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    apply UniversalCode.some
    apply UniversalCode.both (h2 3 0)
    exact prodC 2 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem addC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => IU11121.NatAdd M.toSets (s j0) (s j1) (s j2)) := by
  unfold IU11121.NatAdd IU11121.Disjoint IU11121.UnionOf
  univMap11121

theorem addCT (h0 : UTerm t0) (h1 : UTerm t1) (h2 : UTerm t2) :
    UniversalCode (fun M s => IU11121.NatAdd M.toSets (t0 M s) (t1 M s) (t2 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      ∃ x2, x2 = t2 M s ∧
      IU11121.NatAdd M.toSets x0 x1 x2) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    apply UniversalCode.some
    apply UniversalCode.both (h2 3 0)
    exact addC 2 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem mulC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => IU11121.NatMul M.toSets (s j0) (s j1) (s j2)) := by
  unfold IU11121.NatMul IU11121.ProdSet
  univMap11121

theorem mulCT (h0 : UTerm t0) (h1 : UTerm t1) (h2 : UTerm t2) :
    UniversalCode (fun M s => IU11121.NatMul M.toSets (t0 M s) (t1 M s) (t2 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      ∃ x2, x2 = t2 M s ∧
      IU11121.NatMul M.toSets x0 x1 x2) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    apply UniversalCode.some
    apply UniversalCode.both (h2 3 0)
    exact mulC 2 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem diffC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => IU11121.Diff M.toSets (s j0) (s j1) (s j2)) := by
  unfold IU11121.Diff 
  univMap11121

theorem diffCT (h0 : UTerm t0) (h1 : UTerm t1) (h2 : UTerm t2) :
    UniversalCode (fun M s => IU11121.Diff M.toSets (t0 M s) (t1 M s) (t2 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      ∃ x2, x2 = t2 M s ∧
      IU11121.Diff M.toSets x0 x1 x2) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    apply UniversalCode.some
    apply UniversalCode.both (h2 3 0)
    exact diffC 2 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem maskC (j0 j1 : ℕ) :
    UniversalCode (fun M s => InternalTree.Mask M.toSets (s j0) (s j1)) := by
  unfold InternalTree.Mask 
  univMap11121

theorem maskCT (h0 : UTerm t0) (h1 : UTerm t1) :
    UniversalCode (fun M s => InternalTree.Mask M.toSets (t0 M s) (t1 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      InternalTree.Mask M.toSets x0 x1) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    exact maskC 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem powC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => InternalTree.powerNat M.toSets (s j0) (s j1) (s j2)) := by
  unfold InternalTree.powerNat 
  univMap11121

theorem powCT (h0 : UTerm t0) (h1 : UTerm t1) (h2 : UTerm t2) :
    UniversalCode (fun M s => InternalTree.powerNat M.toSets (t0 M s) (t1 M s) (t2 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      ∃ x2, x2 = t2 M s ∧
      InternalTree.powerNat M.toSets x0 x1 x2) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    apply UniversalCode.some
    apply UniversalCode.both (h2 3 0)
    exact powC 2 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem nodeC (d : Measured.Kind) (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => InternalTree.Node M.toSets d (s j0) (s j1) (s j2)) := by
  unfold InternalTree.Node 
  univMap11121

theorem nodeCT (d : Measured.Kind) (h0 : UTerm t0) (h1 : UTerm t1) (h2 : UTerm t2) :
    UniversalCode (fun M s => InternalTree.Node M.toSets d (t0 M s) (t1 M s) (t2 M s)) := by
  have z : UniversalCode (fun M s => ∃ x0, x0 = t0 M s ∧
      ∃ x1, x1 = t1 M s ∧
      ∃ x2, x2 = t2 M s ∧
      InternalTree.Node M.toSets d x0 x1 x2) := by
    apply UniversalCode.some
    apply UniversalCode.both (h0 1 0)
    apply UniversalCode.some
    apply UniversalCode.both (h1 2 0)
    apply UniversalCode.some
    apply UniversalCode.both (h2 3 0)
    exact nodeC d 2 1 0
  exact z.congr fun _ _ _ => by simp only [exists_eq_left]

theorem cellC (j0 j1 j2 j3 j4 j5 : ℕ) :
    UniversalCode (fun M s => InternalTree.Cell M.toSets (s j0) (s j1) (s j2) (s j3) (s j4) (s j5)) := by
  unfold InternalTree.Cell 
  univMap11121


end UniversalCode

end
end IU11121.Spectra.FreshRows
