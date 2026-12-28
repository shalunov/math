import IU11121RowsGraftMass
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

def MinNorm (V : ZFCModel.{0}) (q U m : V.obj) :=
  ∀ x k n g P, V.mem x U → InternalTree.Cell V.toSets q x k n g P → V.sub m n

def Reached (V : ZFCModel.{0}) (κ : Measured.Kind) (N R l q U : V.obj) :=
  ∀ x k, V.mem x U → Node V.toSets κ N x k → V.sub l k →
    ∃ v w S, V.mem v U ∧ V.sub v x ∧ V.atPair R v w ∧ RootSlice V U q v S w

def BranchForm (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p B R l m s q U : V.obj)
    (side : Bool) :=
  InternalTree.Tree V.toSets κ Φ N q U s ∧ InternalTree.Refines V.toSets q p ∧
    if side then Norms V.toSets U q ∧ MinNorm V q U m ∧ Reached V κ N R l q U
    else NearNorm V p q U V.one ∧
      ∀ v k, V.mem v U → Node V.toSets κ N v k → V.mem k l → ¬V.mem v B

def BranchMass (V : ZFCModel.{0}) (κ : Measured.Kind) (N l s q U a b : V.obj) (side : Bool) :=
  if side then Sustains V κ N q U s a b else Attains V κ N q U s a b l

def BranchSuccess (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p B R l m s a b : V.obj)
    (side : Bool) :=
  a = V.empty ∨ ∃ q U, BranchForm V κ Φ N p B R l m s q U side ∧ BranchMass V κ N l s q U a b side

theorem dReached (std : StandardApp V) (κ : Measured.Kind) (N R l q U : Nat) :
    V.D (fun z => Reached V κ (z N) (z R) (z l) (z q) (z U)) := by
  unfold Reached RootSlice
  solveTree11121 std

theorem dBranchForm (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p B R l m s q U : Nat) (side : Bool) :
    V.D (fun z => BranchForm V κ (z Φ) (z N) (z p) (z B) (z R) (z l) (z m) (z s) (z q) (z U) side) := by
  unfold BranchForm
  cases side
  · simp only [Bool.false_eq_true,ite_false]
    unfold NearNorm
    apply D.both (codeTree std κ Φ N q U s)
    apply D.both (codeRefines std q p)
    solveTree11121 std
  simp only [ite_true]
  unfold MinNorm
  repeat' first | apply codeTree std | apply codeRefines std | apply codeNorms std | apply codeCell std | apply dReached std | apply D.both | apply D.every | apply D.imp | apply D.atom

theorem dBranchMass (std : StandardApp V) (κ : Measured.Kind)
    (N l s q U a b : Nat) (side : Bool) :
    V.D (fun z => BranchMass V κ (z N) (z l) (z s) (z q) (z U) (z a) (z b) side) := by
  cases side
  · exact dAttains std κ N q U s a b l
  exact dSustains std κ N q U s a b

theorem dBranchSuccess (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p B R l m s a b : Nat) (side : Bool) :
    V.D (fun z => BranchSuccess V κ (z Φ) (z N) (z p) (z B) (z R) (z l) (z m) (z s) (z a) (z b) side) := by
  unfold BranchSuccess
  repeat' first | apply dBranchForm std | apply dBranchMass std | apply D.either | apply D.some | apply D.both | apply lifteq | apply tIndex | apply tEmpty

end
end IU11121.Spectra.FreshRows
