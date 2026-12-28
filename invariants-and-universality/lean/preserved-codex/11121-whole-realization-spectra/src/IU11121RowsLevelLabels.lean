import IU11121RowsTaggedValues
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

def BranchRule (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N q x b : V.obj) :=
  ∀ v U r, InternalTree.Tree V.toSets κ Φ N v U r → InternalTree.Refines V.toSets v q →
    V.sub x r → InternalTree.Refines V.toSets v b

def LevelLabels (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N q T k X F : V.obj) :=
  V.mem k V.omega ∧
    (∃ U r l, InternalTree.Tree V.toSets κ Φ N q U r ∧ Node V.toSets κ N r l ∧ V.sub l k ∧
      ∀ x, V.mem x X ↔ V.mem x U ∧ Node V.toSets κ N x k) ∧
    ∀ x w, V.atPair F x w → ∃ b, V.atPair T w b ∧ BranchRule V κ Φ N q x b

theorem UniversalCode.branchRuleC (κ : Measured.Kind) (i j q x b : Nat) :
    UniversalCode (fun M z => BranchRule M κ (z i) (z j) (z q) (z x) (z b)) := by
  unfold BranchRule
  finiteCProof11121

theorem UniversalCode.levelLabelsC (κ : Measured.Kind) (i j q T k X F : Nat) :
    UniversalCode (fun M z => LevelLabels M κ (z i) (z j) (z q) (z T) (z k) (z X) (z F)) := by
  unfold LevelLabels
  repeat' first | apply UniversalCode.branchRuleC | apply UniversalCode.treeC |
    apply UniversalCode.nodeC | apply UniversalCode.every | apply UniversalCode.some |
    apply UniversalCode.both | apply UniversalCode.imp | apply UniversalCode.iff | apply UniversalCode.atom | univTree11121

theorem branchRuleD (std : StandardApp V) (κ : Measured.Kind) (i j q x b : Nat) :
    V.D (fun z => BranchRule V κ (z i) (z j) (z q) (z x) (z b)) := by
  obtain ⟨φ,h⟩ := UniversalCode.branchRuleC κ i j q x b
  exact ⟨φ,h V std⟩

end
end IU11121.Spectra.FreshRows
