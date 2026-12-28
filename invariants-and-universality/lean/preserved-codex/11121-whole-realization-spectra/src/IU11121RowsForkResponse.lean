import IU11121RowsBranchChoice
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

theorem nested_slice (a : RootSlice V U q v T p) (b : RootSlice V T p x X f)
    (mx : V.mem x T) : RootSlice V U q x X f := by
  refine ⟨?_,fun y my => (b.2 _ my).trans (a.2 _ ((b.1 _).mp my).1)⟩
  intro y
  rw [b.1,a.1]
  exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,join_sub (V:=V) ((a.1 _).mp mx).2 t.2⟩,t.2⟩⟩

theorem fork_response (std : StandardApp V)
    {k n t : Iℕ V} (nd : Node V.toSets κ N s k.val)
    (orig : InternalTree.Cell V.toSets p s k.val (n+1).val g P)
    (cell : InternalTree.Cell V.toSets q s k.val t.val h Q)
    (lo : V.sub m t.val) (loss : n ≤ t) (below : V.mem k.val l) (fresh : ¬V.mem s B)
    (fa : FiniteSet V A) (fu : ForkUnion V s A τ U)
    (sl : ∀ v, V.mem v A → RootSlice V U q v (V.app τ v) (V.app π v))
    (tree : InternalTree.Tree V.toSets κ Φ N q U s) (ref : InternalTree.Refines V.toSets q p)
    (all : ∀ v, V.mem v A → BranchForm V κ Φ N p B R l m v (V.app π v) (V.app τ v) side) :
    BranchForm V κ Φ N p B R l m s q U side := by
  refine ⟨tree,ref,?_⟩
  cases side with
  | false =>
    have branch := fun v mv => (all v mv).2.2
    refine ⟨grafted_near orig cell (δ:=1) (add_le_add_left loss _) fu sl
      (fun _ m => (branch _ m).1),?_⟩
    intro x j mx nx mj
    rcases (fu _).mp mx with rfl|⟨v,mv,xv⟩
    · exact fresh
    exact (branch _ mv).2 x j xv nx mj
  | true =>
    have branch := fun v mv => (all v mv).2.2
    refine ⟨grafted_norm std nd tree fu fa sl (fun _ m => (branch _ m).1),?_,?_⟩
    · intro x j i a Z mx cx
      rcases (fu _).mp mx with rfl|⟨v,mv,xv⟩
      · have e := (cell_unique cell cx).2.1
        exact e ▸ lo
      exact (branch _ mv).2.1 _ _ _ _ _ xv ((slice_cell (sl _ mv) xv).mpr cx)
    intro x j mx nx lj
    rcases (fu _).mp mx with rfl|⟨v,mv,xv⟩
    · have e := node_level nx nd
      subst j
      exact (lt_irrefl k (ProductSpace.N.lt.mpr (lj _ below))).elim
    obtain ⟨y,w,S,my,yx,yw,rs⟩ := (branch _ mv).2.2 x j xv nx lj
    exact ⟨y,w,S,((sl _ mv).1 _).mp my |>.1,yx,yw,nested_slice (sl _ mv) rs my⟩

end
end IU11121.Spectra.FreshRows
