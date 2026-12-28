import IU11121RowsLimitWeight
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

def NearNorm (V : ZFCModel.{0}) (p q U e : V.obj) :=
  ∀ s k n g P, V.mem s U → InternalTree.Cell V.toSets q s k n g P →
    ∃ m h Q y, InternalTree.Cell V.toSets p s k m h Q ∧ NatAdd V.toSets n e y ∧ V.sub m y

def AvoidingTree (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p r B a b e j q : V.obj) :=
  ∃ U, InternalTree.Tree V.toSets κ Φ N q U r ∧ InternalTree.Refines V.toSets q p ∧
    NearNorm V p q U e ∧ Attains V κ N q U r a b j ∧
    ∀ s k, V.mem s U → Node V.toSets κ N s k → V.mem k j → ¬V.mem s B

theorem dNearNorm (std : StandardApp V) (p q U e : Nat) :
    V.D (fun z => NearNorm V (z p) (z q) (z U) (z e)) := by
  unfold NearNorm
  repeat' first | apply codeCell std | apply codeNatAdd | apply D.sub | apply D.atom | apply D.every | apply D.imp | apply D.some | apply D.both

theorem dAvoidingTree (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p r B a b e j q : Nat) :
    V.D (fun z => AvoidingTree V κ (z Φ) (z N) (z p) (z r) (z B) (z a) (z b) (z e) (z j) (z q)) := by
  unfold AvoidingTree
  repeat' first | apply codeTree std | apply codeRefines std | apply dNearNorm std | apply dAttains std | apply codeNode std | apply D.atom | apply D.every | apply D.neg | apply D.imp | apply D.some | apply D.both

theorem near_norms (old : InternalTree.Tree V.toSets κ Φ N p T r)
    (new : InternalTree.Tree V.toSets κ Φ N q U r)
    (le : InternalTree.Refines V.toSets q p) (norm : Norms V.toSets T p)
    (near : NearNorm V p q U δ.val) : Norms V.toSets U q := by
  intro i mi
  let d : Iℕ V := ⟨i,mi⟩
  obtain ⟨L,ml,h⟩ := norm _ (d+δ).num
  refine ⟨L,ml,?_⟩
  intro s k n g P ms cell kl
  obtain ⟨m,w,Q,y,cp,ad,sub⟩ := near _ _ _ _ _ ms cell
  have tr := join_sub (V:=V) (h _ _ _ _ _ (refined_domain old new le _ ms) cp kl) sub
  let a : Iℕ V := ⟨n,(cell_data new ms cell).2.1.1⟩
  have eq := (add_iff (A:=a) (B:=δ)).mp ad
  subst y
  exact ProductSpace.N.sub.mp (le_of_add_le_add_right (show d+δ ≤ a+δ from tr))

end
end IU11121.Spectra.FreshRows
