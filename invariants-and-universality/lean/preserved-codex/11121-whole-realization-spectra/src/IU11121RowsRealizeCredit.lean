import IU11121RowsForkResponse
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

theorem positive_support (sc : Scale V.toSets Φ N) (nd : Node V.toSets κ N s k)
    (wx : WordTickets V κ N T f s k X)
    (fit : ∀ w, V.mem w Q ↔ V.mem w P ∧ V.sub g w ∧ ∃ i, V.atPair X w i)
    (fd : ForkDomain V κ N T s k Q A) (mv : V.mem v A) :
    V.app f v ≠ V.empty := by
  obtain ⟨cv,mw⟩ := (fd _).mp mv
  obtain ⟨_,_,i,h⟩ := (fit _).mp mw
  obtain ⟨u,j,cu,mj,eq⟩ := (wx _).mp h
  obtain rfl := child_unique sc nd cv cu (ordered_inj (M:=V) eq).1
  exact nonempty_set mj

theorem realize_credit (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {k n c : Iℕ V} (ms : V.mem s T) (cp : InternalTree.Cell V.toSets p s k.val (n+1).val g P)
    (lo : V.sub m n.val) (below : V.mem k.val l) (fresh : ¬V.mem s B)
    (sp : Space V (arity V.toSets κ N k.val) F)
    (mf : V.Map f T V.omega) (bd : ∀ v, V.mem v T → V.sub (V.app f v) β.val)
    (wx : WordTickets V κ N T f s k.val X)
    (lc : LocalCredit V κ Φ N g P X k (residualNorm k n κ) c)
    (bp : 0 < β) (maxC : c ≤ maskFactor k * (number V F * β))
    (succ : ∀ v, Child V.toSets κ N T s k.val v →
      BranchSuccess V κ Φ N p B R l m v (V.app f v) β.val side) :
    BranchSuccess V κ Φ N p B R l m s c.val (maskFactor k * (number V F * β)).val side := by
  rcases lc with e|⟨h,Q,cq,gh,qp,fit,credit⟩
  · exact .inl (congrArg Subtype.val e)
  obtain ⟨nd,cr,pos⟩ := cell_data tree ms cp
  obtain ⟨A,fd,fa⟩ := fork_domain std sc T Q s κ k.num
  obtain ⟨π,τ,all⟩ := branch_choice std sc tree (fun _ m => positive_support sc nd wx fit fd m)
    (fun _ v => succ _ ((fd _).mp v).1)
  have br : BranchTrees V κ Φ N A π τ := fun _ v => (all _ v).1.1
  obtain ⟨U,fu⟩ := fork_union std sc nd br
  obtain ⟨q,tr,cell,sl⟩ := grafted_tree std sc nd cq
    (fun _ h => (pos _).mp (qp _ h)) fd br fu
  have rng : n ≤ residualNorm k n κ ∧ residualNorm k n κ ≤ n+1 := by
    cases κ with
    | star => exact ⟨le_rfl,(plus_incr n ProductSpace.N.one_pos).le⟩
    | random =>
      have e : n+1 = k := ProductSpace.N.ext (cr.2.2.2.2.2.1 rfl).1
      exact ⟨(plus_incr n ProductSpace.N.one_pos).le.trans e.le,e.symm.le⟩
  have ref := grafted_order tree tr ms cp cell (ProductSpace.N.sub.mp rng.2)
    gh qp br fu sl (fun _ v => (all _ v).1.2.1)
  have form := fork_response std nd cp cell (join_sub (V:=V) lo (ProductSpace.N.sub.mp rng.1))
    rng.1 below fresh fa fu sl tr ref (fun _ v => (all _ v).1)
  have pf : V.sub P F := fun _ l => (sp _).mpr (cr.2.2.2.2.1 _ l).1
  refine .inr ⟨q,U,form,?_⟩
  have lift (j : V.obj) := graft_mass std sc nd sp pf pos mf bd wx fit credit fd fa br fu cell sl
    bp maxC (l:=j)
  cases side with
  | false => exact lift l (fun v mv => (all v mv).2)
  | true =>
    intro j mj
    exact lift j (fun v mv => (all v mv).2 j mj)

end
end IU11121.Spectra.FreshRows
