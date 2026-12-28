import IU11121RowsAverageNode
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

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

def RowEstimate (V : ZFCModel.{0}) (κ : Measured.Kind)
    (Φ N p B l s J y a b e w h : V.obj) :=
  ScoreRow V κ Φ N p B l s J b h ∧
  ∃ t j i z u, UnitTotal V J h t ∧ NatMul V.toSets w a j ∧ NatMul V.toSets y j i ∧
    NatMul V.toSets y e z ∧ NatAdd V.toSets t z u ∧ V.sub i u

theorem dRowEstimate (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p B l s J y a b e w h : Nat) :
    V.D (fun z => RowEstimate V κ (z Φ) (z N) (z p) (z B) (z l) (z s) (z J) (z y)
      (z a) (z b) (z e) (z w) (z h)) := by
  unfold RowEstimate
  apply D.both
  · unfold ScoreRow
    apply D.both
    · solveTree11121 std
    unfold Survives BranchSuccess BranchForm BranchMass
    simp only [Bool.false_eq_true,ite_false]
    unfold NearNorm Attains Truncation
    solvePositive11121 std
  repeat' first | apply dUnitTotal | apply codeNatMul | apply codeNatAdd | apply D.some | apply D.both | apply D.sub

theorem row_estimate (fj : FiniteSet V J) {a b e w : Iℕ V} :
    RowEstimate V κ Φ N p B l s J (number V J).val a.val b.val e.val w.val h ↔
      ScoreRow V κ Φ N p B l s J b.val h ∧
      number V J * (w*a) ≤ unitTotal V J h + number V J*e := by
  constructor
  · rintro ⟨score,t,j,i,z,u,total,x,y,q,v,le⟩
    rw [unit_read fj score.1] at total
    rw [mul_iff] at x q
    subst j t z
    rw [mul_iff] at y
    rw [add_iff] at v
    subst i u
    exact ⟨score,ProductSpace.N.sub.mpr le⟩
  rintro ⟨score,bnd⟩
  exact ⟨score,_,_,_,_,_,(unit_read fj score.1).mpr rfl,mul_iff.mpr rfl,
    mul_iff.mpr rfl,mul_iff.mpr rfl,add_iff.mpr rfl,ProductSpace.N.sub.mp bnd⟩

def LevelMean (V : ZFCModel.{0}) (κ : Measured.Kind)
    (Φ N p T B l J y a b e f k : V.obj) :=
  ∀ s, V.mem s T → Node V.toSets κ N s k →
    ∃ h w C, V.atPair f s w ∧ C = V.app B k ∧ RowEstimate V κ Φ N p C l s J y a b e w h

def MeanBound (V : ZFCModel.{0}) (κ : Measured.Kind)
    (Φ N p T B l J y d t f k : V.obj) :=
  ∃ a b e, BudgetNumbers V d t k a b e ∧ LevelMean V κ Φ N p T B l J y a b e f k

theorem dMeanBound (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p T B l J y d t f k : Nat) :
    V.D (fun z => MeanBound V κ (z Φ) (z N) (z p) (z T) (z B) (z l) (z J) (z y)
      (z d) (z t) (z f) (z k)) := by
  unfold MeanBound LevelMean
  repeat' first | apply dBudgetNumbers | apply dRowEstimate std | apply codeNode std | apply D.atom | apply D.atPair | apply D.some | apply D.both | apply D.every | apply D.imp | apply lifteq | apply tApp std | apply tIndex

end
end IU11121.Spectra.FreshRows
