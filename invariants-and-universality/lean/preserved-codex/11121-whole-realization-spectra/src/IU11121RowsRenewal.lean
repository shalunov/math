import IU11121RowsRenewBranch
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

def Guarded (V : ZFCModel.{0}) (q p i : V.obj) :=
  InternalTree.Refines V.toSets q p ∧ ∀ x z k m g Q, V.atPair q x z →
    InternalTree.Cell V.toSets q x k m g Q → V.app q x = V.app p x ∨ V.sub i m

theorem guarded_trans (a : Guarded V q p j) (b : Guarded V p r i) (le : V.sub i j) :
    Guarded V q r i := by
  refine ⟨InternalTree.trans _ a.1 b.1,?_⟩
  intro x z k m g Q zx c
  rcases a.2 _ _ _ _ _ _ zx c with e|h
  · obtain ⟨_,xz⟩ := (a.1 x ⟨z,zx⟩).1
    rcases b.2 _ _ k m g Q xz (e.symm.trans c) with h|h
    · exact .inl (e.trans h)
    exact .inr h
  exact .inr (join_sub (V:=V) le h)

theorem renew_fusion (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {n : Iℕ V} (stage : FusionState V κ Φ N P D p T r n)
    (dense : DenseUnder V κ Φ N P E) :
    ∃ q U, FusionState V κ Φ N P E q U r (n+1) ∧ Guarded V q p n.val := by
  obtain ⟨tree,_,ref,mass,l,ml,df⟩ := stage
  obtain ⟨A,h,fr,all⟩ := cut_decisions std sc tree df ml
  obtain ⟨π,τ,f,mf,branch⟩ := renewal_choice std sc tree (A:=A) (P:=P) (D₀:=E)
    (a:=(fusionBase n*2+1).val) (b:=(fusionBase n*2+2).val) (m:=n.val)
    (t:=(fusionHigh (n+1)).val) (z:=(fusionHigh (n+1)+1).val) (L:=(n+1+6).val)
    (M:=n+1+1) (by
      intro v mv
      obtain ⟨w,S,sl,dec⟩ := all v mv
      exact renew_branch std sc tree ref dense (fr.2.1 _ mv) sl dec)
  have br : BranchTrees V κ Φ N A π τ := fun _ m => (branch _ m).1
  let d := fusionBase n
  have gd : d*2+1 ≤ d*2+2 := (plus_incr (d*2+1) ProductSpace.N.one_pos).le.trans_eq (by ring)
  obtain ⟨q,U,new,nn,qp,dom,copy,sl,ms⟩ := join_front std sc tree fr br
    (fun _ m => (branch _ m).2.1) (fun _ m => (branch _ m).2.2.1) mass
    (γ:=d*2+1) (δ:=d*2+2) (fun _ m => (branch _ m).2.2.2.2.1)
    (next_pos _) gd
  refine ⟨q,U,⟨new,nn,InternalTree.trans _ qp ref,?_,?_⟩,qp,?_⟩
  · have one : 0 < (4:Iℕ V) :=
      (two_positive V).trans_le ((le_add_of_nonneg_right (a:=2)
        (two_positive V).le).trans_eq (by ring))
    have pb : 0 < d*2+2 := (next_pos (d*2)).trans_le gd
    apply reduce_sustained new.2.1 ms (times_pos (times_pos one (exp_pos (two_positive V) n)) pb)
    unfold d fusionBase
    rw [exp_next]
    exact le_of_eq (by ring)
  · obtain ⟨j,bd⟩ := numeric_image_bound (front_finite sc fr) mf
    let b : Iℕ V := ⟨h,fr.1⟩
    refine ⟨_,(j+b).num,?_⟩
    intro x k mx nd le
    rcases (dom x).mp mx with ⟨tx,bf⟩|⟨v,mv,xv⟩
    · exact (bf (fr.2.2.1 _ _ tx nd (join_sub (V:=V)
        (ProductSpace.N.sub.mp (le_add_of_nonneg_left (a:=b) (ProductSpace.N.nonneg j))) le))).elim
    have fj := (ord_mem V.omega_ord j.num).1 _ (bd _ mv)
    have jk : V.sub j.val k := join_sub (V:=V)
      (ProductSpace.N.sub.mp (le_add_of_nonneg_right (a:=j) (ProductSpace.N.nonneg b))) le
    obtain ⟨y,w,S,my,yx,sy,dec⟩ :=
      (branch _ mv).2.2.2.2.2 _ _ xv nd (join_sub (V:=V) fj jk)
    exact ⟨y,w,S,((sl _ mv).1 _ |>.mp my).1,yx,nested_slice (sl _ mv) sy my,dec⟩
  obtain ⟨_,mq⟩ := new.1
  intro x z k m g Q zx c
  rcases (dom x).mp (pair_domain mq zx).1 with ⟨tx,bf⟩|⟨v,mv,xv⟩
  · exact .inl (copy _ tx bf)
  exact .inr ((branch _ mv).2.2.2.1 _ _ _ _ _ xv ((slice_cell (sl _ mv) xv).mpr c))

end
end IU11121.Spectra.FreshRows
