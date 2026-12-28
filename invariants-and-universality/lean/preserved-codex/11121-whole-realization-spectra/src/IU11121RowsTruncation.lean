import IU11121RowsTreeHeight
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

def Truncation (V : ZFCModel.{0}) (κ : Measured.Kind) (N p T f b l : V.obj) :=
  V.Map f T V.omega ∧ V.mem b V.omega ∧ b ≠ V.empty ∧
    (∀ s, V.mem s T → V.sub (V.app f s) b) ∧
    ∀ s k n g P, V.mem s T → InternalTree.Cell V.toSets p s k n g P → V.mem k l →
      LocalBound V.toSets κ N T f s k g

def Attains (V : ZFCModel.{0}) (κ : Measured.Kind) (N p T r n d l : V.obj) :=
  ∃ f b x y, Truncation V κ N p T f b l ∧ NatMul V.toSets n b x ∧
    NatMul V.toSets d (V.app f r) y ∧ V.sub x y

def Sustains (V : ZFCModel.{0}) (κ : Measured.Kind) (N p T r n d : V.obj) :=
  ∀ l, V.mem l V.omega → Attains V κ N p T r n d l

theorem dAttains (std : StandardApp V) (κ : Measured.Kind) (N p T r n d l : Nat) :
    V.D (fun z => Attains V κ (z N) (z p) (z T) (z r) (z n) (z d) (z l)) := by
  unfold Attains Truncation
  solvePositive11121 std

theorem dSustains (std : StandardApp V) (κ : Measured.Kind) (N p T r n d : Nat) :
    V.D (fun z => Sustains V κ (z N) (z p) (z T) (z r) (z n) (z d)) := by
  unfold Sustains
  repeat' first | apply dAttains std | apply D.every | apply D.imp | apply liftatom | apply tIndex | apply tOmega

theorem num_recover (mn : V.mem n V.omega) : (number V n).val = n :=
  congrArg Subtype.val (number_val (show Iℕ V from ⟨n,mn⟩))

theorem trunc_bound (tr : Truncation V κ N p T f b l) (ms : V.mem s T) :
    number V (V.app f s) ≤ number V b :=
  number_mono (finite_num V tr.2.1) (tr.2.2.2.1 _ ms)

theorem trunc_pos (tr : Truncation V κ N p T f b l) : 0 < number V b :=
  ProductSpace.N.pos.mpr (by rw [num_recover tr.2.1];exact tr.2.2.1)

theorem attain_read (mr : V.mem r T) :
    Attains V κ N p T r α.val β.val l ↔
    ∃ f b, Truncation V κ N p T f b l ∧ α * number V b ≤ β * number V (V.app f r) := by
  constructor
  · rintro ⟨f,b,x,y,tr,mx,my,su⟩
    rw [← num_recover tr.2.1,mul_iff] at mx
    rw [← num_recover (tr.1.2 _ mr).1,mul_iff] at my
    subst x y
    exact ⟨f,b,tr,su⟩
  rintro ⟨f,b,tr,le⟩
  refine ⟨f,b,_,_,tr,?_,?_,le⟩
  · nth_rw 1 [← num_recover tr.2.1]
    exact mul_iff.mpr rfl
  nth_rw 1 [← num_recover (tr.1.2 _ mr).1]
  exact mul_iff.mpr rfl

theorem attain_mono (h : Attains V κ N p T r n d j) (sub : V.sub l j) :
    Attains V κ N p T r n d l := by
  obtain ⟨f,b,x,y,⟨mf,bm,pb,bd,loc⟩,mx,my,su⟩ := h
  exact ⟨f,b,x,y,⟨mf,bm,pb,bd,fun s k n g P ms c mk =>
    loc s k n g P ms c (sub _ mk)⟩,mx,my,su⟩

theorem sustain_le (mr : V.mem r T) (h : Sustains V κ N p T r α.val β.val) :
    α ≤ β := by
  obtain ⟨_,_,tr,le⟩ := (attain_read mr).mp (h _ V.laws.infinity.1.1)
  exact cancel_pos_right (le.trans
    (mul_le_mul_of_nonneg_left (trunc_bound tr mr) (ProductSpace.N.nonneg _))) (trunc_pos tr)

end
end IU11121.Spectra.FreshRows
