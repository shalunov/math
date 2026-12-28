import IU11121RowsForkUnion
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

theorem fork_children (sc : Scale V.toSets Φ N) (nd : Node V.toSets κ N s k)
    (fd : ForkDomain V κ N T s k Q A) (br : BranchTrees V κ Φ N A π τ)
    (fu : ForkUnion V s A τ U) (v : V.obj) :
    Child V.toSets κ N U s k v ↔ V.mem v A := by
  constructor
  · intro h
    rcases (fu v).mp h.1 with rfl|⟨w,mw,vw⟩
    · exact (child_strict sc nd h (fun _ m => m)).elim
    have cv := ((fd _).mp mw).1
    have wv := ((br _ mw).2.2 _ vw).1
    have vw' := node_compare sc h.2.1 cv.2.1 h.2.1 (fun _ m => m) wv (fun _ m => m)
    exact (V.laws.ext _ _ fun _ => ⟨wv _,vw' _⟩) ▸ mw
  intro mv
  exact ⟨(fu _).mpr (.inr ⟨v,mv,(br _ mv).2.1⟩),((fd _).mp mv).1.2⟩

theorem grafted_tree (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k) (cr : Creature V.toSets κ Φ N k n g Q)
    (pos : ∀ w, V.mem w Q → ∃ v, Child V.toSets κ N T s k v ∧ V.app v k = w)
    (fd : ForkDomain V κ N T s k Q A) (br : BranchTrees V κ Φ N A π τ)
    (fu : ForkUnion V s A τ U) :
    ∃ q, InternalTree.Tree V.toSets κ Φ N q U s ∧ InternalTree.Cell V.toSets q s k n g Q ∧
      ∀ v, V.mem v A → RootSlice V U q v (V.app τ v) (V.app π v) := by
  have lab := label_global sc (κ:=κ) (s:=s) (k:=k)
    (z:=V.ordered k (V.ordered n (V.ordered g Q))) ⟨nd,n,g,Q,cr,rfl⟩
  obtain ⟨q,mq,eq,sl⟩ := fork_function std sc nd fd br fu lab (σ:=π) (by
    intro v mv x mx
    obtain ⟨_,_,j,l,h,P,cell,nx,cx,_⟩ := (br _ mv).2.2 _ mx
    exact label_global sc (s:=x) (k:=j) ⟨nx,l,h,P,cx,cell⟩)
  have ms := (fu _).mpr (.inl rfl)
  refine ⟨q,⟨⟨_,mq⟩,ms,?_⟩,eq,sl⟩
  intro x mx
  rcases (fu _).mp mx with rfl|⟨v,mv,xv⟩
  · refine ⟨fun _ h => h,?_,k,n,g,Q,eq,nd,cr,?_⟩
    · intro u _ _ su us
      exact (V.laws.ext _ _ fun z => ⟨su z,us z⟩) ▸ ms
    intro w
    constructor
    · intro mw
      obtain ⟨v,ch,e⟩ := pos w mw
      exact ⟨v,(fork_children sc nd fd br fu _).mpr ((fd _).mpr ⟨ch,e.symm ▸ mw⟩),e⟩
    rintro ⟨v,ch,rfl⟩
    exact ((fd _).mp ((fork_children sc nd fd br fu _).mp ch)).2
  obtain ⟨vx,cl,j,l,h,P,cx,nx,crx,all⟩ := (br _ mv).2.2 _ xv
  have cv := ((fd _).mp mv).1
  refine ⟨join_sub (V:=V) cv.2.2 vx,?_,j,l,h,P,(slice_cell (sl _ mv) xv).mp cx,nx,crx,?_⟩
  · intro u i nu su ux
    rcases fork_segment sc nd cv nx nu su ux vx with rfl|vu
    · exact ms
    exact (fu _).mpr (.inr ⟨v,mv,cl _ _ nu vu ux⟩)
  intro w
  rw [all]
  exact exists_congr fun z => and_congr_left fun _ => slice_child (sl _ mv) xv

end
end IU11121.Spectra.FreshRows
