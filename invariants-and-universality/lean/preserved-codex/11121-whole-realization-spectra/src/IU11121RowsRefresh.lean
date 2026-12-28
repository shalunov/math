import IU11121RowsStepTrace
import IU11121RowsCountableFusion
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

variable {n₀ : Iℕ V}
variable {car : V.obj}

def PreparedTree (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N car p r : V.obj) (i : Iℕ V) :=
  ∃ T, FusionState V κ Φ N p car p T r i

theorem prepare_again (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (all : ∀ x, V.mem x car ↔ InternalTree.Condition V.toSets κ Φ N x)
    (stage : FusionState V κ Φ N P D p T r n₀) :
    PreparedTree V κ Φ N car p r n₀ := by
  obtain ⟨tree,nn,_,mass,l,ml,df⟩ := stage
  refine ⟨T,tree,nn,InternalTree.refl _ _,mass,l,ml,?_⟩
  intro x j mx nx lj
  obtain ⟨v,w,S,mv,vx,sl,X,u,k,_,_,_,_,cw,tr,tail⟩ := df x j mx nx lj
  obtain rfl := (slice_identity std sc tree mv sl tr).1
  refine ⟨v,w,X,mv,vx,sl,X,w,k,(all _).mpr cw,cw,?_,InternalTree.refl _ _,cw,tr,tail⟩
  obtain ⟨_,mw⟩ := tr.1
  obtain ⟨_,mp⟩ := tree.1
  rintro z ⟨y,zy⟩
  have mz := (pair_domain mw zy).1
  refine ⟨⟨_,(mp.2 _ ((sl.1 _).mp mz).1).2⟩,?_⟩
  intro i n g B h
  exact ⟨n,g,B,(slice_cell sl mz).mp h,fun _ m => m,fun _ m => m,fun _ m => m⟩

theorem first_read (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (all : ∀ x, V.mem x car ↔ InternalTree.Condition V.toSets κ Φ N x)
    (cond : InternalTree.Condition V.toSets κ Φ N p) (dense : DenseUnder V κ Φ N p D) :
    ∃ q U r, InternalTree.Refines V.toSets q p ∧ PreparedTree V κ Φ N car q r 0 ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ FiniteRead V κ Φ N q U D := by
  obtain ⟨q,U,r,state⟩ := start_fusion std sc cond dense
  have prep := prepare_again std sc all state
  obtain ⟨tree,_,qp,_,l,ml,df⟩ := state
  exact ⟨q,U,r,qp,prep,tree,finite_read std sc tree df ml tree (InternalTree.refl _ _)⟩

theorem next_read (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (all : ∀ x, V.mem x car ↔ InternalTree.Condition V.toSets κ Φ N x)
    (prep : PreparedTree V κ Φ N car p r n₀) (dense : DenseUnder V κ Φ N p D) :
    ∃ q U, Guarded V q p n₀.val ∧ PreparedTree V κ Φ N car q r (n₀+1) ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ FiniteRead V κ Φ N q U D := by
  obtain ⟨_,stage⟩ := prep
  obtain ⟨q,U,state,gd⟩ := renew_fusion std sc stage dense
  have new := prepare_again std sc all state
  obtain ⟨tree,_,_,_,l,ml,df⟩ := state
  exact ⟨q,U,gd,new,tree,finite_read std sc tree df ml tree (InternalTree.refl _ _)⟩

end
end IU11121.Spectra.FreshRows
