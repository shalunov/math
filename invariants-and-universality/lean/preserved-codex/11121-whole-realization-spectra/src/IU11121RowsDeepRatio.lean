import IU11121RowsHeavyChild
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

theorem high_child (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (ms : V.mem s T) (nd : Node V.toSets κ N s k)
    (h : Sustains V κ N p T s α.val β.val) :
    ∃ v, Child V.toSets κ N T s k v ∧ Sustains V κ N p T v α.val β.val := by
  let w : Iℕ V := ⟨k,nd.1⟩
  obtain ⟨H,fh,all⟩ := node_height_bound sc (w+1+1)
  obtain ⟨A,rd⟩ := V.cut H (push N (push T (push s (V.env k))))
    (fun z => Child V.toSets κ (z 1) (z 2) (z 3) (z 4) (z 0)) (by solveTree11121 std)
  have fa := fin_sub fh (show V.sub A H from fun _ l => ((rd _).mp l).1)
  by_contra! no
  obtain ⟨j,mj⟩ := simultaneous_failure std fa (fun _ l => no _ ((rd _).mp l).2)
  obtain ⟨f,b,tr,le⟩ := (attain_read ms).mp (h _ (j + (w+1)).num)
  have wk : V.mem k (j + (w+1)).val := ProductSpace.N.lt.mp (lt_of_lt_of_le
    (plus_incr w ProductSpace.N.one_pos) (le_add_of_nonneg_left (ProductSpace.N.nonneg j)))
  obtain ⟨v,ch,gt⟩ := heavy_child std sc tree ms nd tr wk
  have mv := all _ _ _ ch.2.1 (by
    rw [next_val,next_val]
    exact (V.mem_succ _ _).mpr (.inr rfl))
  apply mj _ ((rd _).mpr ⟨mv,ch⟩)
  have below := le.trans (mul_le_mul_of_nonneg_left gt (ProductSpace.N.nonneg β))
  exact attain_mono ((attain_read ch.1).mpr ⟨f,b,tr,below⟩)
    (ProductSpace.N.sub.mp (le_add_of_nonneg_right (ProductSpace.N.nonneg (w+1))))

def DeepRatio (V : ZFCModel.{0}) (κ : Measured.Kind) (N p T a b l : V.obj) :=
  ∃ s k, V.mem s T ∧ Node V.toSets κ N s k ∧ V.sub l k ∧ Sustains V κ N p T s a b

theorem dDeepRatio (std : StandardApp V) (κ : Measured.Kind) (N p T a b l : Nat) :
    V.D (fun z => DeepRatio V κ (z N) (z p) (z T) (z a) (z b) (z l)) := by
  unfold DeepRatio
  repeat' first | apply dSustains std | apply codeNode std | apply D.sub | apply D.some | apply D.atom | apply D.both

theorem high_arbitrarily_deep (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (pos : InternalTree.Positive V.toSets κ N p T r) (dp : 0 < δ) (L : Iℕ V) :
    DeepRatio V κ N p T δ.val (δ+1).val L.val := by
  have ind := V.induct (push N (push p (push T (push δ.val (V.env (δ+1).val)))))
    (fun z => DeepRatio V κ (z 1) (z 2) (z 3) (z 4) (z 5) (z 0))
    (dDeepRatio std κ 1 2 3 4 5 0)
  refine ind ?_ ?_ _ L.num
  · obtain ⟨s,ms,h⟩ := high_node std sc tree pos dp
    obtain ⟨_,_,k,_,_,_,_,nd,_⟩ := tree.2.2 _ ms
    exact ⟨s,k,ms,nd,fun _ l => (V.laws.empty_spec _ l).elim,h⟩
  rintro j mj ⟨s,k,ms,nd,jk,h⟩
  obtain ⟨v,ch,hv⟩ := high_child std sc tree ms nd (α:=δ) (β:=δ+1) h
  refine ⟨v,V.succ k,ch.1,ch.2.1,?_,hv⟩
  let a : Iℕ V := ⟨j,mj⟩
  let b : Iℕ V := ⟨k,nd.1⟩
  have le : a+1 ≤ b+1 := add_le_add_left (show a ≤ b from jk) _
  rw [ProductSpace.N.sub,next_val,next_val] at le
  exact le

end
end IU11121.Spectra.FreshRows
