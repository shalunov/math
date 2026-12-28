import IU11121RowsGraftedNorm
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

theorem cell_unique (a : InternalTree.Cell V.toSets p s k n g P)
    (b : InternalTree.Cell V.toSets p s i j h Q) :
    k=i ∧ n=j ∧ g=h ∧ P=Q := by
  obtain ⟨e,e'⟩ := ordered_inj (M:=V) (a.symm.trans b)
  obtain ⟨f,f'⟩ := ordered_inj (M:=V) e'
  exact ⟨e,f,ordered_inj (M:=V) f'⟩

theorem grafted_order (old : InternalTree.Tree V.toSets κ Φ N p T r)
    (new : InternalTree.Tree V.toSets κ Φ N q U s)
    (ms : V.mem s T) (cp : InternalTree.Cell V.toSets p s k n g P)
    (cq : InternalTree.Cell V.toSets q s k m h Q) (mn : V.sub m n)
    (gh : V.sub g h) (qp : V.sub Q P)
    (br : BranchTrees V κ Φ N A π τ) (fu : ForkUnion V s A τ U)
    (sl : ∀ v, V.mem v A → RootSlice V U q v (V.app τ v) (V.app π v))
    (ref : ∀ v, V.mem v A → InternalTree.Refines V.toSets (V.app π v) p) :
    InternalTree.Refines V.toSets q p := by
  obtain ⟨_,mp⟩ := old.1
  obtain ⟨_,mq⟩ := new.1
  rintro x ⟨y,xy⟩
  rcases (fu _).mp (pair_domain mq xy).1 with rfl|⟨v,mv,xv⟩
  · refine ⟨⟨_,(mp.2 _ ms).2⟩,?_⟩
    intro i j a B cell
    obtain ⟨rfl,rfl,rfl,rfl⟩ := cell_unique cq cell
    exact ⟨n,g,P,cp,mn,gh,qp⟩
  obtain ⟨_,mf⟩ := (br _ mv).1
  obtain ⟨z,t⟩ := ref v mv x ⟨_,(mf.2 _ xv).2⟩
  exact ⟨z,fun _ _ _ _ cell => t _ _ _ _ ((slice_cell (sl _ mv) xv).mpr cell)⟩

theorem grafted_near (cp : InternalTree.Cell V.toSets p s k α.val g P)
    (cq : InternalTree.Cell V.toSets q s k β.val h Q) (mn : α ≤ β+δ)
    (fu : ForkUnion V s A τ U)
    (sl : ∀ v, V.mem v A → RootSlice V U q v (V.app τ v) (V.app π v))
    (near : ∀ v, V.mem v A → NearNorm V p (V.app π v) (V.app τ v) δ.val) :
    NearNorm V p q U δ.val := by
  intro x i j a B mx cell
  rcases (fu _).mp mx with rfl|⟨v,mv,xv⟩
  · obtain ⟨e₁,e₂,e₃,e₄⟩ := cell_unique cq cell
    rw [← e₁,← e₂]
    exact ⟨_,_,_,_,cp,plus_spec _ _,mn⟩
  exact near v mv _ _ _ _ _ xv ((slice_cell (sl _ mv) xv).mpr cell)

end
end IU11121.Spectra.FreshRows
