import IU11121RowsAllNodes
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

def FullEntry (V : ZFCModel.{0}) (κ : Measured.Kind) (N s y : V.obj) :=
  ∃ k P, Node V.toSets κ N s k ∧ FunctionBox V (arity V.toSets κ N k) V.two P ∧
    y = V.ordered k (V.ordered k (V.ordered V.empty P))

theorem full_entries (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (allT : ∀ x, V.mem x T ↔ ∃ i, Node V.toSets κ N x i) :
    ∃ p, V.Map p T (tower V V.omega 10) ∧
      ∀ s, V.mem s T → FullEntry V κ N s (V.app p s) := by
  obtain ⟨r,hr⟩ := V.relate T (tower V V.omega 10) (V.env N)
    (fun z => FullEntry V κ (z 2) (z 0) (z 1)) (by
      unfold FullEntry FunctionBox
      apply D.some
      apply D.some
      apply D.both
      · apply codeNode std
      solveTree11121 std)
  apply select hr
  intro s ms
  obtain ⟨k,nd⟩ := (allT s).mp ms
  obtain ⟨P,box⟩ := V.map_space (arity V.toSets κ N k) V.two
  have bound : V.mem P (tower V V.omega 4) :=
    (V.laws.power_spec _ _).mpr fun w mw => word_height sc nd.1 ((box _).mp mw)
  have up {x : V.obj} {j : Nat} (m : V.mem x V.omega) : V.mem x (tower V V.omega j) :=
    tower_mono (n:=0) V.omega_ord.1 (Nat.zero_le j) _ m
  refine ⟨_,?_,k,P,nd,box,rfl⟩
  exact paired (V:=V) (n:=8) (up nd.1) (paired (V:=V) (n:=6) (up nd.1)
    (paired (V:=V) (n:=4) (up V.laws.infinity.1.1) bound))

theorem unrestricted_creature (Φ : V.obj) (mk : V.mem k V.omega)
    (box : FunctionBox V (arity V.toSets κ N k) V.two P) :
    Creature V.toSets κ Φ N k k V.empty P := by
  have nil (x) : V.sub V.empty x := fun _ h => (V.laws.empty_spec _ h).elim
  have em : V.Map V.empty V.empty V.two :=
    ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim⟩
  refine ⟨mk,fun _ m => m,⟨_,nil _,em⟩,?_,fun w mw => ⟨(box w).mp mw,nil _⟩,
    fun _ => ⟨rfl,rfl⟩,fun _ => ⟨V.empty,V.laws.infinity.1.1,?_,sub_bound (M:=V) (nil _)⟩⟩
  · obtain ⟨w,mw,_⟩ := fixed_map (V:=V) (b:=V.two)
      ((V.mem_succ _ _).mpr (.inr rfl)) (arity V.toSets κ N k)
    intro e
    exact V.laws.empty_spec w (e ▸ (box w).mpr mw)
  have plus (l : Iℕ V) : NatAdd V.toSets l.val V.empty l.val :=
    (add_iff (A:=l) (B:=0)).mpr (by rw [add_zero])
  exact plus ⟨k,mk⟩

theorem full_shape (en : FullEntry V κ N s (V.app p s))
    (cell : InternalTree.Cell V.toSets p s k n g P) :
    Node V.toSets κ N s k ∧ n = k ∧ g = V.empty ∧
      FunctionBox V (arity V.toSets κ N k) V.two P := by
  obtain ⟨i,Q,nd,box,e⟩ := en
  unfold InternalTree.Cell at cell
  obtain ⟨rfl,h⟩ := ordered_inj (M:=V) (cell.symm.trans e)
  obtain ⟨rfl,h'⟩ := ordered_inj (M:=V) h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) h'
  exact ⟨nd,rfl,rfl,box⟩


end
end IU11121.Spectra.FreshRows
