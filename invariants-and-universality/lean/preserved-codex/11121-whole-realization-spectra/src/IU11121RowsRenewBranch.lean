import IU11121RowsSliceIdentity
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

def fusionBase (n : Iℕ V) := internalExp 2 n

def fusionHigh (n : Iℕ V) := 32 * fusionBase n

def FusionState (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N P D p T r : V.obj) (n : Iℕ V) :=
  InternalTree.Tree V.toSets κ Φ N p T r ∧ Norms V.toSets T p ∧
    InternalTree.Refines V.toSets p P ∧
    Sustains V κ N p T r (fusionBase n+1).val (4*fusionBase n).val ∧
    ∃ l, V.mem l V.omega ∧ DecidingFront V κ Φ N P D (fusionHigh n).val
      (fusionHigh n+1).val (n+6).val (n+1).val p T l

theorem start_fusion (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cond : InternalTree.Condition V.toSets κ Φ N P) (dense : DenseUnder V κ Φ N P D) :
    ∃ p T r, FusionState V κ Φ N P D p T r 0 := by
  obtain ⟨w,q,U,r,k,l,mk,lk,ml,wp,qw,_,tree,nd,nn,_,mass,df⟩ :=
    choose_dense_front std sc cond dense 6 0
  refine ⟨q,U,r,tree,nn,InternalTree.trans _ qw wp,?_,l,ml,change_decisions df wp ?_ ?_⟩
  · have m : Sustains V κ N q U r (1:Iℕ V).val (2:Iℕ V).val := by rw [model_two];exact mass
    apply reduce_sustained tree.2.1 m (two_positive V)
    unfold fusionBase
    rw [exp_zero]
    exact le_of_eq (by ring)
  · apply fusion_exp
    rw [ProductSpace.N.sub,num_recover mk]
    have b : (0:Iℕ V)+5 ≤ 6 := (plus_incr (0+5:Iℕ V) ProductSpace.N.one_pos).le.trans_eq (by ring)
    exact join_sub (V:=V) (ProductSpace.N.sub.mp b) lk
  rw [zero_add]
  exact join_sub (V:=V) lk (fun _ h => (V.mem_succ _ _).mpr (.inl h))

theorem renew_branch (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {n : Iℕ V} (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (ref : InternalTree.Refines V.toSets p P) (dense : DenseUnder V κ Φ N P E)
    (mv : V.mem v T) (sl : RootSlice V T p v S w)
    (dec : Deciding V κ Φ N P D (fusionHigh n).val (fusionHigh n+1).val
      (n+6).val (n+1).val v w) :
    ∃ q U, Renewal V κ Φ N P E p v (fusionBase n*2+1).val (fusionBase n*2+2).val n.val
      V.omega (fusionHigh (n+1)).val (fusionHigh (n+1)+1).val ((n+1)+6).val ((n+1)+1).val q U := by
  obtain ⟨X,u,k,_,_,up,wu,_,tw,nn,nv,nk,mass,mn⟩ := dec
  have wp := (slice_identity std sc tree mv sl tw).2
  have dense' : DenseUnder V κ Φ N w E :=
    fun _ c rw' => dense _ c (InternalTree.trans _ (InternalTree.trans _ rw' wp) ref)
  let j : Iℕ V := ⟨k,nv.1⟩
  have nj : n+1+5 ≤ j := by rw [show n+1+5 = n+6 by ring];exact ProductSpace.N.sub.mpr nk
  have small : n+5 ≤ j :=
    (plus_incr (n+5) ProductSpace.N.one_pos).le.trans ((le_of_eq (by ring)).trans nj)
  have dp := exp_pos (two_positive V) n
  have allowance := fusion_allowance dp (le_refl (fusionHigh n)) (fusion_exp small)
  obtain ⟨q,U,l,ml,_,tr,norm,qw,minN,ms,df⟩ :=
    dense_front std sc tw nn dense' (k:=j) nv (m:=n) mn (n+1+6) (n+1+1)
      ((plus_incr n ProductSpace.N.one_pos).le.trans (plus_incr _ ProductSpace.N.one_pos).le)
      mass (next_pos _) (next_pos (fusionBase n*2)) (δ:=fusionBase n*2+2) allowance
  exact ⟨q,U,tr,InternalTree.trans _ qw wp,norm,minN,ms,l,ml,
    change_decisions df (InternalTree.trans _ wu up) (fusion_exp nj) (fun _ m => m)⟩

end
end IU11121.Spectra.FreshRows
