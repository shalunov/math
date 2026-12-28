import IU11121RowsDecisionLabels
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

def DecidingFront (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p D a b L m q U l : V.obj) :=
  ∀ x j, V.mem x U → Node V.toSets κ N x j → V.sub l j →
    ∃ v w S, V.mem v U ∧ V.sub v x ∧ RootSlice V U q v S w ∧
      Deciding V κ Φ N p D a b L m v w

theorem dense_front (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (norm : Norms V.toSets T p)
    (dense : DenseUnder V κ Φ N p D)
    {m k : Iℕ V} (nd : Node V.toSets κ N r k.val)
    (minimum : MinNorm V p T (m+1).val) (L M : Iℕ V) (mm : m ≤ M)
    (orig : Sustains V κ N p T r α.val β.val)
    (bp : 0 < β) (gp : 0 < γ)
    (slack : β * (internalExp 2 k*γ + 3*δ) ≤ internalExp 2 k*α*δ) :
    ∃ q U l, V.mem l V.omega ∧ InternalTree.Condition V.toSets κ Φ N q ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ Norms V.toSets U q ∧
      InternalTree.Refines V.toSets q p ∧ MinNorm V q U m.val ∧
      Sustains V κ N q U r γ.val δ.val ∧
      DecidingFront V κ Φ N p D (internalExp 2 k).val (internalExp 2 k+1).val L.val M.val q U l := by
  obtain ⟨B,roots,meet⟩ := unavoidable_roots std sc tree dense L M (exp_pos (two_positive V) k)
  obtain ⟨R,opt,labels⟩ := decision_labels std sc roots (ProductSpace.N.sub.mp mm)
  obtain ⟨q,U,l,ml,cq,tr,nn,ref,minN,mass,reached⟩ :=
    captured std sc tree norm nd minimum orig bp gp slack opt meet
  refine ⟨q,U,l,ml,cq,tr,nn,ref,minN,mass,?_⟩
  intro x j mx nx lj
  obtain ⟨v,w,S,mv,vx,rw,rs⟩ := reached x j mx nx lj
  exact ⟨v,w,S,mv,vx,rs,labels _ _ rw⟩

theorem choose_dense_front (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cond : InternalTree.Condition V.toSets κ Φ N p) (dense : DenseUnder V κ Φ N p D)
    (L M : Iℕ V) :
    ∃ w q U r k l, V.mem k V.omega ∧ V.sub L.val k ∧ V.mem l V.omega ∧
      InternalTree.Refines V.toSets w p ∧ InternalTree.Refines V.toSets q w ∧
      InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Tree V.toSets κ Φ N q U r ∧
      Node V.toSets κ N r k ∧ Norms V.toSets U q ∧ MinNorm V q U M.val ∧
      Sustains V κ N q U r V.one V.two ∧
      DecidingFront V κ Φ N w D (internalExp 2 (number V k)).val
        (internalExp 2 (number V k)+1).val (V.succ k) (M+1).val q U l := by
  obtain ⟨w,T,r,k,wp,_,tree,norm,nd,lo,high,minN⟩ :=
    high_refinement std sc cond (L+8) (M+1) (δ:=8)
      (show 0 < (8:Iℕ V) by exact lt_of_lt_of_le (two_positive V) ((le_add_of_nonneg_right (a:=(2:Iℕ V)) (ProductSpace.N.nonneg 6)).trans_eq (by ring)))
  let j := number V k
  have kj : j.val = k := num_recover nd.1
  have lj : L+8 ≤ j := by rw [ProductSpace.N.sub,kj];exact lo
  have lk := (le_add_of_nonneg_right (a:=L) (ProductSpace.N.nonneg 8)).trans lj
  have big : 8 ≤ internalExp 2 j :=
    ((le_add_of_nonneg_left (a:=(8:Iℕ V)) (ProductSpace.N.nonneg L)).trans lj).trans (binary_dominates j).le
  have dense' : DenseUnder V κ Φ N w D := fun x cx xw => dense x cx (InternalTree.trans _ xw wp)
  have nj : Node V.toSets κ N r j.val := by rw [kj];exact nd
  have slack : (8+1) * (internalExp 2 j*1+3*2) ≤ internalExp 2 j*(8:Iℕ V)*2 := by
    calc
      _ = 9*internalExp 2 j + 54 := by ring
      _ ≤ 9*internalExp 2 j + 7*8 := add_le_add_right (by
        exact (le_add_of_nonneg_right (a:=(54:Iℕ V)) (two_positive V).le).trans_eq (by ring)) _
      _ ≤ 9*internalExp 2 j + 7*internalExp 2 j :=
        add_le_add_right (mul_le_mul_of_nonneg_left big (ProductSpace.N.nonneg _)) _
      _ = _ := by ring
  obtain ⟨q,U,l,ml,cq,tq,nq,qw,mq,rat,fr⟩ :=
    dense_front std sc tree norm dense' nj (m:=M) minN (j+1) (M+1)
      (plus_incr _ ProductSpace.N.one_pos).le high (next_pos 8) ProductSpace.N.one_pos (δ:=2) slack
  rw [next_val j,kj] at fr
  rw [model_two] at rat
  exact ⟨w,q,U,r,k,l,nd.1,by rw [← kj];exact lk,ml,wp,qw,cq,tq,nd,nq,mq,rat,fr⟩

end
end IU11121.Spectra.FreshRows
