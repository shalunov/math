import IU11121RowsFrontCut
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

theorem child_of_before (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k) (bf : BeforeCut V A s)
    (fr : CutFront V κ N T A l) (ch : Child V.toSets κ N T s k x) :
    BeforeCut V A x ∨ V.mem x A := by
  by_cases h : ∃ v, V.mem v A ∧ V.sub v x
  · obtain ⟨v,mv,vx⟩ := h
    obtain ⟨i,nv,_⟩ := fr.2.2.2.1 _ mv
    let a : Iℕ V := ⟨k,nd.1⟩
    let b : Iℕ V := ⟨i,nv.1⟩
    have lt : a < b := lt_of_not_ge fun le =>
      bf ⟨_,mv,node_compare sc nv nd ch.2.1 vx ch.2.2 (ProductSpace.N.sub.mp le)⟩
    have ki := ProductSpace.N.sub.mp (step_le.mpr lt)
    rw [next_val] at ki
    have xv := node_compare sc ch.2.1 nv ch.2.1 (fun _ m => m) vx ki
    exact .inr ((V.laws.ext _ _ fun _ => ⟨vx _,xv _⟩) ▸ mv)
  exact .inl h

theorem front_children (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k) (bf : BeforeCut V A s)
    (fr : CutFront V κ N T A l) (br : BranchTrees V κ Φ N A π τ)
    (dom : GraftDomain V T A τ U) (sub : V.sub U T) (x) :
    Child V.toSets κ N T s k x ↔ Child V.toSets κ N U s k x := by
  refine ⟨fun h => ⟨(dom _).mpr ?_,h.2⟩,fun h => ⟨sub _ h.1,h.2⟩⟩
  rcases child_of_before sc nd bf fr h with bx|mx
  · exact .inl ⟨h.1,bx⟩
  exact .inr ⟨x,mx,(br _ mx).2.1⟩

def AboveCopy (V : ZFCModel.{0}) (T p A q : V.obj) :=
  ∀ x, V.mem x T → BeforeCut V A x → V.app q x = V.app p x

def AtFront (V : ZFCModel.{0}) (A U q τ π : V.obj) :=
  ∀ v, V.mem v A → RootSlice V U q v (V.app τ v) (V.app π v)

theorem front_graft (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (fr : CutFront V κ N T A l) (br : BranchTrees V κ Φ N A π τ)
    (dom : GraftDomain V T A τ U) (sub : V.sub U T) :
    ∃ q, InternalTree.Tree V.toSets κ Φ N q U r ∧ AboveCopy V T p A q ∧ AtFront V A U q τ π := by
  have labels {w X y} (tr : InternalTree.Tree V.toSets κ Φ N w X y)
      (x) (mx : V.mem x X) : V.mem (V.app w x) (tower V V.omega 10) := by
    obtain ⟨_,_,j,t,g,P,cell,nx,cx,_⟩ := tr.2.2 _ mx
    exact label_global sc (s:=x) (k:=j) ⟨nx,t,g,P,cx,cell⟩
  obtain ⟨q,mq,eq,sl⟩ := graft_function std sc fr br dom (g:=p) (σ:=π)
    (fun x m _ => labels tree _ m) (fun _ m => labels (br _ m))
  have mr : V.mem r U := by
    apply (dom _).mpr
    by_cases h : ∃ v, V.mem v A ∧ V.sub v r
    · obtain ⟨v,mv,vr⟩ := h
      have rv := (tree.2.2 _ (fr.2.1 _ mv)).1
      have e : v = r := V.laws.ext _ _ fun _ => ⟨vr _,rv _⟩
      subst v
      exact .inr ⟨r,mv,(br _ mv).2.1⟩
    exact .inl ⟨tree.2.1,h⟩
  refine ⟨q,⟨⟨_,mq⟩,mr,?_⟩,eq,sl⟩
  intro x mx
  have tx := sub _ mx
  obtain ⟨rx,cl,data⟩ := tree.2.2 _ tx
  refine ⟨rx,?_,?_⟩
  · intro y i ny ry yx
    apply (dom _).mpr
    by_cases h : ∃ v, V.mem v A ∧ V.sub v y
    · obtain ⟨v,mv,vy⟩ := h
      have xv := ((sl _ mv).1 _).mpr ⟨mx,join_sub (V:=V) vy yx⟩
      exact .inr ⟨_,mv,((br _ mv).2.2 _ xv).2.1 _ _ ny vy yx⟩
    exact .inl ⟨cl _ _ ny ry yx,h⟩
  rcases (dom x).mp mx with ⟨_,bf⟩|⟨v,mv,xv⟩
  · obtain ⟨j,n,g,P,cx,nx,cr,pos⟩ := data
    refine ⟨j,n,g,P,(eq _ tx bf).trans cx,nx,cr,?_⟩
    intro w
    rw [pos]
    exact exists_congr fun _ => and_congr_left fun _ => front_children sc nx bf fr br dom sub _
  obtain ⟨_,_,j,n,g,P,cx,nx,cr,pos⟩ := (br _ mv).2.2 _ xv
  refine ⟨j,n,g,P,(slice_cell (sl _ mv) xv).mp cx,nx,cr,?_⟩
  intro w
  rw [pos]
  exact exists_congr fun _ => and_congr_left fun _ => slice_child (sl _ mv) xv

end
end IU11121.Spectra.FreshRows
