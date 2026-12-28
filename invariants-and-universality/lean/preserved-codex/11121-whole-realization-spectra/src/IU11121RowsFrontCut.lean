import IU11121RowsThinFront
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

def BeforeCut (V : ZFCModel.{0}) (A x : V.obj) :=
  ¬ ∃ v, V.mem v A ∧ V.sub v x

def GraftDomain (V : ZFCModel.{0}) (T A τ U : V.obj) :=
  ∀ x, V.mem x U ↔ (V.mem x T ∧ BeforeCut V A x) ∨ ∃ v, V.mem v A ∧ V.mem x (V.app τ v)

theorem front_disjoint (sc : Scale V.toSets Φ N) (fr : CutFront V κ N T A l)
    (nu : V.mem u A) (nv : V.mem v A) (nx : Node V.toSets κ N x k)
    (ux : V.sub u x) (vx : V.sub v x) : u = v := by
  obtain ⟨i,ni,_⟩ := fr.2.2.2.1 _ nu
  obtain ⟨j,nj,_⟩ := fr.2.2.2.1 _ nv
  let a : Iℕ V := ⟨i,ni.1⟩
  let b : Iℕ V := ⟨j,nj.1⟩
  rcases le_total a b with le|le
  · exact fr.2.2.2.2 _ _ nu nv (node_compare sc ni nj nx ux vx (ProductSpace.N.sub.mp le))
  exact (fr.2.2.2.2 _ _ nv nu (node_compare sc nj ni nx vx ux (ProductSpace.N.sub.mp le))).symm

theorem graft_domain (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (br : BranchTrees V κ Φ N A π τ) : ∃ U, GraftDomain V T A τ U := by
  obtain ⟨H,all⟩ := all_nodes std κ sc
  obtain ⟨U,rd⟩ := V.cut H (push T (push A (V.env τ)))
    (fun z => (V.mem (z 0) (z 1) ∧ BeforeCut V (z 2) (z 0)) ∨
      ∃ v, V.mem v (z 2) ∧ V.mem (z 0) (V.app (z 3) v))
    (by unfold BeforeCut;solveTree11121 std)
  refine ⟨U,fun x => (rd x).trans ⟨And.right,fun t => ⟨(all _).mpr ?_,t⟩⟩⟩
  rcases t with ⟨mx,_⟩|⟨v,mv,mx⟩
  · exact labelled tree mx
  exact branch_node br mv mx

theorem graft_in (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (br : BranchTrees V κ Φ N A π τ) (dom : GraftDomain V T A τ U)
    (ref : ∀ v, V.mem v A → InternalTree.Refines V.toSets (V.app π v) p) : V.sub U T := by
  intro x mx
  rcases (dom _).mp mx with h|⟨v,mv,xv⟩
  · exact h.1
  exact refined_domain tree (br _ mv) (ref _ mv) _ xv

theorem graft_slice (sc : Scale V.toSets Φ N) (fr : CutFront V κ N T A l)
    (br : BranchTrees V κ Φ N A π τ) (dom : GraftDomain V T A τ U)
    (mv : V.mem v A) (x : V.obj) :
    V.mem x (V.app τ v) ↔ V.mem x U ∧ V.sub v x := by
  refine ⟨fun mx => ⟨(dom _).mpr (.inr ⟨v,mv,mx⟩),((br _ mv).2.2 _ mx).1⟩,?_⟩
  rintro ⟨mx,vx⟩
  rcases (dom _).mp mx with h|⟨w,mw,xw⟩
  · exact (h.2 ⟨_,mv,vx⟩).elim
  obtain ⟨_,nx⟩ := branch_node br mw xw
  have e := front_disjoint sc fr mv mw nx vx ((br _ mw).2.2 _ xw).1
  exact e.symm ▸ xw

theorem graft_function (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (fr : CutFront V κ N T A l) (br : BranchTrees V κ Φ N A π τ) (dom : GraftDomain V T A τ U)
    (base : ∀ x, V.mem x T → BeforeCut V A x → V.mem (V.app g x) C)
    (part : ∀ v, V.mem v A → ∀ x, V.mem x (V.app τ v) → V.mem (V.app (V.app σ v) x) C) :
    ∃ f, V.Map f U C ∧ (∀ x, V.mem x T → BeforeCut V A x → V.app f x = V.app g x) ∧
      ∀ v, V.mem v A → RootSlice V U f v (V.app τ v) (V.app σ v) := by
  obtain ⟨R,rr⟩ := V.relate U C (push g (push A (push τ (V.env σ))))
    (fun z => (BeforeCut V (z 3) (z 0) → z 1 = V.app (z 2) (z 0)) ∧
      ∀ v, V.mem v (z 3) → V.mem (z 0) (V.app (z 4) v) → z 1 = V.app (V.app (z 5) v) (z 0))
    (by unfold BeforeCut;solveTree11121 std)
  obtain ⟨f,mf,ev⟩ := select rr (by
    intro x mx
    rcases (dom _).mp mx with ⟨mt,bf⟩|⟨v,mv,xv⟩
    · exact ⟨_,base _ mt bf,fun _ => rfl,fun w m h => (bf ⟨w,m,((br _ m).2.2 _ h).1⟩).elim⟩
    refine ⟨_,part _ mv _ xv,fun bf => (bf ⟨v,mv,((br _ mv).2.2 _ xv).1⟩).elim,?_⟩
    intro w mw xw
    obtain ⟨_,nx⟩ := branch_node br mv xv
    have e := front_disjoint sc fr mv mw nx ((br _ mv).2.2 _ xv).1 ((br _ mw).2.2 _ xw).1
    subst w
    rfl)
  exact ⟨f,mf,fun x mx bf => (ev _ ((dom x).mpr (.inl ⟨mx,bf⟩))).1 bf,
    fun v mv => ⟨graft_slice sc fr br dom mv,fun x mx =>
      ((ev _ ((dom x).mpr (.inr ⟨v,mv,mx⟩))).2 v mv mx).symm⟩⟩

end
end IU11121.Spectra.FreshRows
