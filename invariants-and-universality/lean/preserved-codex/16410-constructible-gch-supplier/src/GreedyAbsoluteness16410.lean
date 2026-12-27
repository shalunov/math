import GreedyStage16410
/-! An order on a constructible set with a constructible ordinal
isomorphism is wellordered even for arbitrary model subsets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Construct
open ZFCModel
variable {M : ZFCModel.{0}} {A r : M.obj}

theorem IWOrder.absolute (w : IWOrder M A r) (a : InL M A) (b : InL M r) :
    WOrder M A r := by
  obtain ⟨i,f,o,g,_,_,cmp⟩ := IWOrder.ordinal_graph (A := ⟨A,a⟩) (r := ⟨r,b⟩) w
  refine ⟨w.1,w.2.1,w.2.2.1,?_⟩
  rintro S sub ⟨z,m⟩
  obtain ⟨D,d⟩ := M.defineSet i.val (fun y => ∃ x, M.mem x S ∧ M.atPair f.val x y)
    (DP.some ((DP.mem (DF.here _) (DF.const _ S)).both
      (DP.atPair (DF.const _ f.val) (DF.here _) DF.input1)))
  have image (x) (h : M.mem x S) : M.mem (M.app f.val x) D :=
    (d _).mpr ⟨(g.2 x (sub _ h)).1,x,h,(g.2 x (sub _ h)).2⟩
  obtain ⟨j,t,k⟩ := M.laws.foundation D (nonempty_set (image z m))
  obtain ⟨_,x,e,q⟩ := (d _).mp t
  refine ⟨x,e,fun y n u => k _ ?_ (image y n)⟩
  rw [←map_at g q]
  exact (cmp y x (sub _ n) (sub _ e)).mp u

theorem absolute_wellorder_level (M : ZFCModel.{0}) (a : M.obj) (o : M.Ordinal a) :
    ∃ r, InL M r ∧ WOrder M (L M a) r := by
  obtain ⟨r,h,w⟩ := wellorder_level M a o
  exact ⟨r,h,w.absolute (inL_level o) h⟩

end IU16410.Construct
