import IU11121RowsFrontWeights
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

theorem front_mass (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (new : InternalTree.Tree V.toSets κ Φ N q U r)
    (fr : CutFront V κ N T A h) (br : BranchTrees V κ Φ N A π τ)
    (dom : GraftDomain V T A τ U) (sub : V.sub U T)
    (eq : AboveCopy V T p A q) (sl : AtFront V A U q τ π)
    (orig : Sustains V κ N p T r α.val β.val)
    (att : ∀ v, V.mem v A → Sustains V κ N (V.app π v) (V.app τ v) v γ.val δ.val)
    (gp : 0 < γ) (gd : γ ≤ δ) :
    Sustains V κ N q U r (α*γ).val (β*δ).val := by
  intro l ml
  obtain ⟨f,b,tr,mass⟩ := (attain_read tree.2.1).mp (orig _ ml)
  obtain ⟨a,g,σ,u,ap,tg,eg,all,mu,copy,parts,bd,vle⟩ :=
    front_weights std sc tree fr br dom tr (γ:=γ) (δ:=δ) (fun _ m => att _ m _ ml) gp gd
  have rl : V.sub (V.app g r) (V.app u r) := by
    by_cases before : BeforeCut V A r
    · rw [copy _ tree.2.1 before];exact fun _ m => m
    obtain ⟨v,mv,vr⟩ := Classical.byContradiction before
    have rv := (tree.2.2 _ (fr.2.1 _ mv)).1
    have e : v = r := V.laws.ext _ _ fun _ => ⟨vr _,rv _⟩
    subst v
    exact vle _ mv
  have le : number V (V.app f r)*(γ*a) ≤ number V (V.app u r) := by
    rw [ProductSpace.N.sub,num_recover (mu.2 _ new.2.1).1,← eg _ tree.2.1]
    exact rl
  apply (attain_read new.2.1).mpr
  let d := a*(δ*number V b)
  have dp : 0 < d := times_pos ap (times_pos (gp.trans_le gd) (trunc_pos tr))
  refine ⟨u,d.val,⟨mu,d.num,ProductSpace.N.pos.mp dp,bd,?_⟩,?_⟩
  · intro x k n h P mx cell mk
    rcases (dom x).mp mx with ⟨tx,bf⟩|⟨v,mv,xv⟩
    · have nd := (cell_data new mx cell).1
      refine dominate_local std (tg.2.2.2.2 _ _ _ _ _ tx ((eq x tx bf).symm.trans cell) mk)
        bd (copy _ tx bf) ?_
      intro y ch
      refine ⟨(front_children sc nd bf fr br dom sub _).mp ch,?_⟩
      rcases child_of_before sc nd bf fr ch with by'|my
      · rw [copy _ ch.1 by'];exact fun _ m => m
      exact vle _ my
    exact lift_branch_local (sl _ mv) (parts _ mv) xv
      ((all _ mv).2.2.2.2 _ _ _ _ _ xv ((slice_cell (sl _ mv) xv).mpr cell) mk)
  rw [number_val]
  calc
    _ = (α*number V b)*(γ*a*δ) := by unfold d;ring
    _ ≤ (β*number V (V.app f r))*(γ*a*δ) :=
      mul_le_mul_of_nonneg_right mass (ProductSpace.N.nonneg _)
    _ = β*δ*(number V (V.app f r)*(γ*a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left le (ProductSpace.N.nonneg _)

theorem join_front (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (fr : CutFront V κ N T A h) (br : BranchTrees V κ Φ N A π τ)
    (ref : ∀ v, V.mem v A → InternalTree.Refines V.toSets (V.app π v) p)
    (norm : ∀ v, V.mem v A → Norms V.toSets (V.app τ v) (V.app π v))
    (orig : Sustains V κ N p T r α.val β.val)
    (att : ∀ v, V.mem v A → Sustains V κ N (V.app π v) (V.app τ v) v γ.val δ.val)
    (gp : 0 < γ) (gd : γ ≤ δ) :
    ∃ q U, InternalTree.Tree V.toSets κ Φ N q U r ∧ Norms V.toSets U q ∧
      InternalTree.Refines V.toSets q p ∧ GraftDomain V T A τ U ∧
      AboveCopy V T p A q ∧ AtFront V A U q τ π ∧
      Sustains V κ N q U r (α*γ).val (β*δ).val := by
  obtain ⟨U,dom⟩ := graft_domain std sc tree br
  have sub := graft_in tree br dom ref
  obtain ⟨q,new,eq,sl⟩ := front_graft std sc tree fr br dom sub
  exact ⟨q,U,new,front_norm std sc new fr dom sl norm,front_order tree new br dom eq sl ref,
    dom,eq,sl,front_mass std sc tree new fr br dom sub eq sl orig att gp gd⟩

end
end IU11121.Spectra.FreshRows
