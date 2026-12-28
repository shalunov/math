import IU11121RowsFusionDecision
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

theorem immediate_parent (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (mx : V.mem x T) (nd : Node V.toSets κ N x k) (ne : x ≠ r) :
    ∃ s i, V.mem s T ∧ Node V.toSets κ N s i ∧ V.mem i k ∧ Child V.toSets κ N T s i x := by
  obtain ⟨j,nr⟩ := labelled tree tree.2.1
  have rx := (tree.2.2 _ mx).1
  let a : Iℕ V := ⟨j,nr.1⟩
  let b : Iℕ V := ⟨k,nd.1⟩
  have lt : a < b := by
    refine lt_of_not_ge fun le => ne ?_
    have xr := node_compare sc nd nr nd (fun _ m => m) rx (ProductSpace.N.sub.mp le)
    exact V.laws.ext _ _ fun _ => ⟨xr _,rx _⟩
  obtain ⟨d,h⟩ := internal_gap (ge_one ((ProductSpace.N.nonneg _).trans_lt lt))
  rw [add_comm] at h
  have le : a ≤ d := by
    rw [h] at lt
    exact le_of_not_gt fun da => (not_le_of_gt lt) (step_le.mpr da)
  have db : d < b := (plus_incr _ ProductSpace.N.one_pos).trans_eq h.symm
  obtain ⟨s,ns,sx⟩ := node_truncate sc nd d.num (ProductSpace.N.sub.mp db.le)
  have rs := node_compare sc nr ns nd rx sx (ProductSpace.N.sub.mp le)
  have e : k = V.succ d.val := (congrArg Subtype.val h).trans (next_val d)
  exact ⟨s,d.val,(tree.2.2 _ mx).2.1 _ _ ns rs sx,ns,ProductSpace.N.lt.mp db,mx,e ▸ nd,sx⟩

theorem tree_labels_sub (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (old : InternalTree.Tree V.toSets κ Φ N p T r)
    (new : InternalTree.Tree V.toSets κ Φ N q U r)
    (eq : ∀ x, V.mem x T → V.mem x U → V.app p x = V.app q x) : V.sub T U := by
  obtain ⟨B,rd⟩ := V.cut V.omega (push T (push U (V.env N)))
    (fun z => ∃ x, V.mem x (z 1) ∧ ¬ V.mem x (z 2) ∧ Node V.toSets κ (z 3) x (z 0))
    (by solveTree11121 std)
  have bb (i) : V.mem i B ↔ V.mem i V.omega ∧ ∃ x, V.mem x T ∧ ¬ V.mem x U ∧
      Node V.toSets κ N x i := rd _
  intro y my
  by_contra no
  obtain ⟨j,ny⟩ := labelled old my
  obtain ⟨k,mk,minimal⟩ := V.laws.foundation B (nonempty_set ((bb j).mpr ⟨ny.1,y,my,no,ny⟩))
  obtain ⟨_,x,mx,bad,nx⟩ := (bb _).mp mk
  obtain ⟨s,i,ms,ns,ik,ch⟩ := immediate_parent sc old mx nx (fun e => bad (e.symm ▸ new.2.1))
  have us : V.mem s U := Classical.byContradiction fun h =>
    minimal _ ik ((bb _).mpr ⟨ns.1,s,ms,h,ns⟩)
  obtain ⟨_,_,t,n,g,P,cs,nd,_,pos⟩ := old.2.2 _ ms
  obtain rfl := node_level ns nd
  have cc : InternalTree.Cell V.toSets q s i n g P := (eq _ ms us).symm.trans cs
  obtain ⟨u,cu,e⟩ := ((cell_data new us cc).2.2 _).mp ((pos _).mpr ⟨x,ch,rfl⟩)
  exact bad ((child_unique sc ns cu ch e) ▸ cu.1)

theorem slice_identity (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (mv : V.mem v T) (sl : RootSlice V T p v S w)
    (tw : InternalTree.Tree V.toSets κ Φ N w X v) :
    X = S ∧ InternalTree.Refines V.toSets w p := by
  obtain ⟨U,q,sq,tq,_⟩ := slice_tree tree mv
  have US : U = S := V.laws.ext _ _ fun _ => (sq.1 _).trans (sl.1 _).symm
  subst U
  have e (x) (m : V.mem x S) := (sl.2 _ m).trans (sq.2 _ m).symm
  have xu := tree_labels_sub std sc tw tq (fun _ _ m => e _ m)
  have ux := tree_labels_sub std sc tq tw (fun _ m _ => (e _ m).symm)
  refine ⟨V.laws.ext _ _ fun _ => ⟨xu _,ux _⟩,?_⟩
  obtain ⟨_,mw⟩ := tw.1
  obtain ⟨_,mp⟩ := tree.1
  rintro x ⟨y,xy⟩
  have xs := xu _ (pair_domain mw xy).1
  have tx := ((sl.1 _).mp xs).1
  exact ⟨⟨_,(mp.2 _ tx).2⟩,fun _ n g P cell =>
    ⟨n,g,P,(sl.2 _ xs).symm.trans cell,fun _ m => m,fun _ m => m,fun _ m => m⟩⟩

end
end IU11121.Spectra.FreshRows
