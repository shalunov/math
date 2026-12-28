import IU11121RowsFrontGraft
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

theorem front_order (old : InternalTree.Tree V.toSets κ Φ N p T r)
    (new : InternalTree.Tree V.toSets κ Φ N q U r)
    (br : BranchTrees V κ Φ N A π τ) (dom : GraftDomain V T A τ U)
    (eq : AboveCopy V T p A q) (sl : AtFront V A U q τ π)
    (ref : ∀ v, V.mem v A → InternalTree.Refines V.toSets (V.app π v) p) :
    InternalTree.Refines V.toSets q p := by
  obtain ⟨_,mp⟩ := old.1
  obtain ⟨_,mq⟩ := new.1
  rintro x ⟨y,xy⟩
  rcases (dom _).mp (pair_domain mq xy).1 with ⟨tx,bf⟩|⟨v,mv,xv⟩
  · exact ⟨⟨_,(mp.2 _ tx).2⟩, fun _ n g P c =>
      ⟨n,g,P,(eq _ tx bf).symm.trans c,fun _ m => m,fun _ m => m,fun _ m => m⟩⟩
  obtain ⟨_,mf⟩ := (br _ mv).1
  obtain ⟨z,t⟩ := ref v mv x ⟨_,(mf.2 _ xv).2⟩
  exact ⟨z,fun _ _ _ _ cell => t _ _ _ _ ((slice_cell (sl _ mv) xv).mpr cell)⟩

theorem front_norm (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N q U r)
    (fr : CutFront V κ N T A l) (dom : GraftDomain V T A τ U)
    (sl : AtFront V A U q τ π)
    (norm : ∀ v, V.mem v A → Norms V.toSets (V.app τ v) (V.app π v)) :
    Norms V.toSets U q := by
  intro m mm
  obtain ⟨j,h⟩ := uniform_tail std (front_finite sc fr) norm ⟨m,mm⟩
  let b : Iℕ V := ⟨l,fr.1⟩
  refine ⟨_,(j+b).num,?_⟩
  intro x k n g P mx cell le
  rcases (dom x).mp mx with ⟨tx,bf⟩|⟨v,mv,xv⟩
  · exact (bf (fr.2.2.1 _ _ tx (cell_data tree mx cell).1 (join_sub (V:=V)
      (ProductSpace.N.sub.mp (le_add_of_nonneg_left (a:=b) (ProductSpace.N.nonneg j))) le))).elim
  exact h v mv _ _ _ _ _ xv ((slice_cell (sl _ mv) xv).mpr cell) (join_sub (V:=V)
    (ProductSpace.N.sub.mp (le_add_of_nonneg_right (a:=j) (ProductSpace.N.nonneg b))) le)

theorem cut_decisions {D₀ : V.obj} (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N q U r)
    (df : DecidingFront V κ Φ N p D₀ a b L m q U l) (ml : V.mem l V.omega) :
    ∃ A h, CutFront V κ N U A h ∧ ∀ v, V.mem v A →
      ∃ w S, RootSlice V U q v S w ∧ Deciding V κ Φ N p D₀ a b L m v w := by
  obtain ⟨B,rb⟩ := V.cut U
    (push U (push q (push Φ (push N (push p (push D₀ (push a (push b (push L (V.env m))))))))))
    (fun z => ∃ w S, RootSlice V (z 1) (z 2) (z 0) S w ∧
      Deciding V κ (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 0) w)
    (by
      apply D.some
      apply D.some
      apply D.both
      · unfold RootSlice
        solveTree11121 std
      apply dDeciding std)
  have th : Through V κ N U B l := by
    intro x j mx nx lj
    obtain ⟨v,w,S,mv,vx,sl,d⟩ := df _ _ mx nx lj
    exact ⟨v,(rb _).mpr ⟨mv,w,S,sl,d⟩,vx⟩
  obtain ⟨A,h,fr,sub⟩ := thin_front std sc tree (fun _ h => ((rb _).mp h).1) th ml
  exact ⟨A,h,fr,fun _ m => ((rb _).mp (sub _ m)).2⟩

end
end IU11121.Spectra.FreshRows
