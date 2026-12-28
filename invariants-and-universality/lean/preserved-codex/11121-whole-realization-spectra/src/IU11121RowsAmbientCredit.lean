import IU11121RowsReflectPlane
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
variable {R : V.obj} {side : Bool}

/-- Finite counts conditional on a tree prefix. The successful copies split between
children. The total copies split uniformly among all completions of the current mask. -/
structure AmbientCount (V : ZFCModel.{0}) (κ : Measured.Kind) (N p T B f g l : V.obj) : Prop where
  good : V.Map f T V.omega
  all : V.Map g T V.omega
  cap : ∀ s, V.mem s T → amountAt V f s ≤ amountAt V g s
  avoids : ∀ s, V.mem s T → V.mem s B → amountAt V f s = 0
  count : ∀ s k n d P A F, V.mem s T → InternalTree.Cell V.toSets p s k n d P → V.mem k l →
    ChildrenAt V κ N T s k A → Space V (arity V.toSets κ N k) F →
    Tally V A (amountAt V f) (amountAt V f s) ∧
    ∀ v, V.mem v A → amountAt V g v * number V F =
      amountAt V g s * internalExp 2 (number V d)

def AmbientCredit (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p B l s x y b e u : V.obj) :=
  V.mem u V.omega ∧ V.sub u b ∧ Survives V κ Φ N p B l s u b ∧
    ∃ t z w, NatMul V.toSets x b t ∧ NatAdd V.toSets u e z ∧ NatMul V.toSets y z w ∧ V.sub t w

theorem dAmbientCredit (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p B l s x y b e u : Nat) :
    V.D (fun z => AmbientCredit V κ (z Φ) (z N) (z p) (z B) (z l) (z s)
      (z x) (z y) (z b) (z e) (z u)) := by
  unfold AmbientCredit
  repeat' first | apply dSurvives std | apply codeNatMul | apply codeNatAdd |
    apply D.sub | apply D.both | apply D.some | apply liftatom | apply tIndex | apply tOmega

theorem ambient_credit_iff {x y b e u : Iℕ V} :
    AmbientCredit V κ Φ N p B l s x.val y.val b.val e.val u.val ↔
      u ≤ b ∧ Survives V κ Φ N p B l s u.val b.val ∧ x*b ≤ y*(u+e) := by
  constructor
  · rintro ⟨_,le,sv,t,z,w,m,a,d,q⟩
    rw [mul_iff] at m
    rw [add_iff] at a
    subst t z
    rw [mul_iff] at d
    subst w
    exact ⟨le,sv,q⟩
  rintro ⟨le,sv,h⟩
  exact ⟨u.num,le,sv,_,_,_,mul_iff.mpr rfl,plus_spec _ _,mul_iff.mpr rfl,h⟩

def AmbientLevel (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p T B l f g k : V.obj) :=
  ∃ b e, BudgetNumbers V V.empty V.empty k V.empty b e ∧
    ∀ s, V.mem s T → Node V.toSets κ N s k → ∃ x y u, V.atPair f s x ∧ V.atPair g s y ∧
      AmbientCredit V κ Φ N p B l s x y b e u

theorem dAmbientLevel (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p T B l f g k : Nat) :
    V.D (fun z => AmbientLevel V κ (z Φ) (z N) (z p) (z T) (z B) (z l)
      (z f) (z g) (z k)) := by
  unfold AmbientLevel
  apply D.some
  apply D.some
  apply D.both
  · unfold BudgetNumbers
    repeat' first | apply liftNatMul | apply liftpowerNat | apply D.sub | apply liftatom |
      apply lifteq | apply D.neg | apply D.both | apply D.some | apply tSucc | apply tOmega |
      apply tEmpty | apply tIndex
  repeat' first | apply dAmbientCredit std | apply codeNode std | apply D.atom |
    apply D.atPair | apply D.every | apply D.imp | apply D.both | apply D.some

end
end IU11121.Spectra.FreshRows
