import IU11121RowsRealizeCredit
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

def Shares (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p B R l m s a b e w x y : V.obj) :=
  V.mem x V.omega ∧ V.mem y V.omega ∧ V.sub x b ∧ V.sub y b ∧
  BranchSuccess V κ Φ N p B R l m s x b false ∧
  BranchSuccess V κ Φ N p B R l m s y b true ∧
  ∃ u t z, NatMul V.toSets w a u ∧ NatAdd V.toSets x y t ∧ NatAdd V.toSets t e z ∧ V.sub u z

def LevelBudget (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p T B R l m f a b e k : V.obj) :=
  ∀ s, V.mem s T → Node V.toSets κ N s k → ∃ w x y, V.atPair f s w ∧
    Shares V κ Φ N p B R l m s a b e w x y

def BudgetNumbers (V : ZFCModel.{0}) (d t k a b e : V.obj) :=
  V.mem a V.omega ∧ V.mem b V.omega ∧ V.mem e V.omega ∧ b ≠ V.empty ∧
    ∃ u v h i, NatMul V.toSets a t u ∧ NatMul V.toSets u (V.succ d) v ∧
      NatMul V.toSets d b v ∧ powerNat V.toSets V.two k h ∧
      NatMul V.toSets h e i ∧ V.sub i b

theorem dShares (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p B R l m s a b e w x y : Nat) :
    V.D (fun z => Shares V κ (z Φ) (z N) (z p) (z B) (z R) (z l) (z m)
      (z s) (z a) (z b) (z e) (z w) (z x) (z y)) := by
  unfold Shares
  repeat' first | apply dBranchSuccess std | apply codeNatMul | apply codeNatAdd | apply D.sub | apply D.both | apply D.some | apply liftatom | apply tOmega | apply tIndex

theorem dLevelBudget (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p T B R l m f a b e k : Nat) :
    V.D (fun z => LevelBudget V κ (z Φ) (z N) (z p) (z T) (z B) (z R) (z l) (z m)
      (z f) (z a) (z b) (z e) (z k)) := by
  unfold LevelBudget
  repeat' first | apply dShares std | apply codeNode std | apply D.atom | apply D.atPair | apply D.both | apply D.some | apply D.every | apply D.imp

theorem dBudgetNumbers (V : ZFCModel.{0}) (d t k a b e : Nat) :
    V.D (fun z => BudgetNumbers V (z d) (z t) (z k) (z a) (z b) (z e)) := by
  unfold BudgetNumbers
  repeat' first | apply liftNatMul | apply liftpowerNat | apply D.sub | apply liftatom | apply lifteq | apply D.neg | apply D.both | apply D.some | apply tSucc | apply tOmega | apply tEmpty | apply tIndex

theorem shares_iff {a b e w x y : Iℕ V} :
    Shares V κ Φ N p B R l m s a.val b.val e.val w.val x.val y.val ↔
      x ≤ b ∧ y ≤ b ∧ BranchSuccess V κ Φ N p B R l m s x.val b.val false ∧
      BranchSuccess V κ Φ N p B R l m s y.val b.val true ∧ w*a ≤ x+y+e := by
  constructor
  · rintro ⟨_,_,xb,yb,hx,hy,u,t,z,mul,ad,az,le⟩
    rw [mul_iff] at mul
    rw [add_iff] at ad
    subst u t
    rw [add_iff] at az
    subst z
    exact ⟨xb,yb,hx,hy,le⟩
  rintro ⟨xb,yb,hx,hy,le⟩
  exact ⟨x.num,y.num,xb,yb,hx,hy,_,_,_,mul_iff.mpr rfl,plus_spec _ _,plus_spec _ _,le⟩

theorem numbers_iff {d t k a b e : Iℕ V} :
    BudgetNumbers V d.val t.val k.val a.val b.val e.val ↔
      0 < b ∧ a*t*(d+1) = d*b ∧ internalExp 2 k * e ≤ b := by
  constructor
  · rintro ⟨_,_,_,ne,u,v,h,i,mu,mv,md,pw,mi,le⟩
    rw [mul_iff] at mu md
    rw [binary_power] at pw
    subst u v h
    rw [← next_val,mul_iff] at mv
    rw [mul_iff] at mi
    subst i
    exact ⟨ProductSpace.N.pos.mpr ne,ProductSpace.N.ext mv.symm,le⟩
  rintro ⟨bp,eq,le⟩
  rw [BudgetNumbers,← next_val]
  exact ⟨a.num,b.num,e.num,ProductSpace.N.pos.mp bp,_,_,_,_,mul_iff.mpr rfl,
    mul_iff.mpr rfl,mul_iff.mpr (congrArg Subtype.val eq),binary_power.mpr rfl,mul_iff.mpr rfl,le⟩

end
end IU11121.Spectra.FreshRows
