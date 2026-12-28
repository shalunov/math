import IU11121RowsScaleChildren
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

theorem cell_data (tree : InternalTree.Tree V.toSets κ Φ N p T r) (ms : V.mem s T)
    (cell : InternalTree.Cell V.toSets p s k n g P) :
    Node V.toSets κ N s k ∧ Creature V.toSets κ Φ N k n g P ∧
    ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k v ∧ V.app v k = w := by
  obtain ⟨_,_,j,l,h,Q,c,nd,cr,all⟩ := tree.2.2 s ms
  unfold InternalTree.Cell at c cell
  obtain ⟨rfl,e⟩ := ordered_inj (M:=V) (c.symm.trans cell)
  obtain ⟨rfl,e₁⟩ := ordered_inj (M:=V) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e₁
  exact ⟨nd,cr,all⟩

theorem scale_local (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (ms : V.mem s T) (nd : Node V.toSets κ N s k)
    (mf : V.Map f T V.omega) (old : LocalBound V.toSets κ N T f s k g)
    (d : Iℕ V) (bd : ∀ v, V.mem v T → V.sub (V.app u v) b)
    (val : V.app u s = (number V (V.app f s) * d).val)
    (ev : ∀ v, Child V.toSets κ N T s k v →
      V.app u v = (number V (V.app f v) * d).val) :
    LocalBound V.toSets κ N T u s k g := by
  intro h ck
  obtain ⟨D,S,dc,cs,A,pa,bnd⟩ := old _ ck
  obtain ⟨Y,cy⟩ := child_tickets std κ bd N s k h
  obtain ⟨B,pb⟩ := V.cartesian S d.val
  obtain ⟨C,pc⟩ := V.cartesian A d.val
  obtain ⟨Q,pq⟩ := V.cartesian D (V.app u s)
  have pr : V.Product D (V.app f s) A := pa
  have le := product_bound pc pb bnd (V.refl_bound _)
  refine ⟨D,Y,dc,cy,Q,pq,ZFCModel.trans ?_
    (ZFCModel.trans le (scale_children mf cs cy ev pb))⟩
  obtain ⟨F,sp⟩ := V.map_space (arity V.toSets κ N k) V.two
  have ff := finite_space (finite_num V (arity_number sc κ nd.1)) sp
  have fd := fin_sub ff (show V.sub D F from fun _ l => (sp _).mpr ((dc _).mp l).1)
  have fs := finite_num V (mf.2 _ ms).1
  have fa := finite_prod fd fs pr
  rw [val] at pq
  have fu := (number V (V.app f s) * d).finite
  rw [number_le (finite_prod fd fu pq) (finite_prod fa d.finite pc),
    prod_count fd fu pq,prod_count fa d.finite pc,prod_count fd fs pr,number_val,number_val,mul_assoc]

end
end IU11121.Spectra.FreshRows
