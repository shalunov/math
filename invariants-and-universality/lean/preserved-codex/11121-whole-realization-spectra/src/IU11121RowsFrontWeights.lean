import IU11121RowsFrontOrder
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

theorem dominate_local (std : StandardApp V)
    (old : LocalBound V.toSets κ N T f s k g)
    (bd : ∀ v, V.mem v U → V.sub (V.app u v) b)
    (eq : V.app u s = V.app f s)
    (le : ∀ v, Child V.toSets κ N T s k v → Child V.toSets κ N U s k v ∧
      V.sub (V.app f v) (V.app u v)) : LocalBound V.toSets κ N U u s k g := by
  intro h chk
  obtain ⟨D,S,rd,cs,P,prod,a,ma,inj⟩ := old _ chk
  obtain ⟨Y,cy⟩ := child_tickets std κ bd N s k h
  have sy : V.sub S Y := by
    intro z mz
    obtain ⟨v,i,ch,sub,mi,e⟩ := (cs _).mp mz
    exact (cy _).mpr ⟨v,i,(le _ ch).1,sub,(le _ ch).2 _ mi,e⟩
  exact ⟨D,Y,rd,cy,P,eq.symm ▸ prod,a,⟨ma.1,fun _ m =>
    ⟨sy _ (ma.2 _ m).1,(ma.2 _ m).2⟩⟩,inj⟩

theorem front_weights (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (fr : CutFront V κ N T A h) (br : BranchTrees V κ Φ N A π τ)
    (dom : GraftDomain V T A τ U)
    (tr : Truncation V κ N p T f b l)
    (att : ∀ v, V.mem v A → Attains V κ N (V.app π v) (V.app τ v) v γ.val δ.val l)
    (gp : 0 < γ) (gd : γ ≤ δ) :
    ∃ (a : Iℕ V) (g σ u : V.obj), 0 < a ∧
      Truncation V κ N p T g (number V b * (γ*a)).val l ∧
      (∀ x, V.mem x T → V.app g x = (number V (V.app f x)*(γ*a)).val) ∧
      (∀ v, V.mem v A →
        Truncation V κ N (V.app π v) (V.app τ v) (V.app σ v) (a*(δ*number V b)).val l) ∧
      V.Map u U V.omega ∧ AboveCopy V T g A u ∧ AtFront V A U u τ σ ∧
      (∀ x, V.mem x U → V.sub (V.app u x) (a*(δ*number V b)).val) ∧
      (∀ v, V.mem v A → V.sub (V.app g v) (V.app u v)) := by
  obtain ⟨R,rr⟩ := V.relate A V.omega (V.env γ.val)
    (fun z => z 1 = z 2) (by sets16410)
  obtain ⟨j,mj,ev⟩ := select rr (fun _ _ => ⟨_,γ.num,rfl⟩)
  obtain ⟨_,nr⟩ := labelled tree tree.2.1
  obtain ⟨_,fu⟩ := fork_union std sc nr br
  have eq (v) (mv : V.mem v A) : V.app j v = γ.val := ev _ mv
  obtain ⟨a,σ,ap,all⟩ := common_weights std sc br (front_finite sc fr) fu
    (fun _ mv => (mj.2 _ mv).1) (by intro v mv;rw [eq _ mv];exact att _ mv)
    (β:=δ) (gp.trans_le gd) (trunc_pos tr)
  obtain ⟨g,tg,eg⟩ := multiply_trunc std sc tree tr (times_pos gp ap)
  obtain ⟨u,mu,copy,sl⟩ := graft_function std sc fr br dom
    (fun _ m _ => (tg.1.2 _ m).1) (σ:=σ) (fun _ m _ x => ((all _ m).1.1.2 _ x).1)
  refine ⟨a,g,σ,u,ap,tg,eg,fun _ m => (all _ m).1,mu,copy,sl,?_,?_⟩
  · intro x mx
    rcases (dom _).mp mx with ⟨tx,bf⟩|⟨v,mv,xv⟩
    · rw [copy _ tx bf]
      refine join_sub (V:=V) (tg.2.2.2.1 _ tx) (ProductSpace.N.sub.mp ?_)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right gd ap.le)
        (ProductSpace.N.nonneg (number V b))).trans_eq (by ring)
    rw [← (sl _ mv).2 _ xv]
    exact (all _ mv).1.2.2.2.1 _ xv
  intro v mv
  have root := (br _ mv).2.1
  have ge := (all _ mv).2
  rw [eq _ mv,number_val] at ge
  have nv := ((all _ mv).1.1.2 _ root).1
  rw [eg _ (fr.2.1 _ mv),← (sl _ mv).2 _ root,← num_recover nv,← ProductSpace.N.sub]
  exact (mul_le_mul_of_nonneg_right (trunc_bound tr (fr.2.1 _ mv))
    (times_pos gp ap).le).trans ((le_of_eq (by ring)).trans ge)

end
end IU11121.Spectra.FreshRows
