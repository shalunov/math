import IU11121RowsCaptureBound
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

theorem captured (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (norm : Norms V.toSets T p)
    {m k : Iℕ V} (nd : Node V.toSets κ N r k.val)
    (minimum : MinNorm V p T (m+1).val)
    (orig : Sustains V κ N p T r α.val β.val)
    (bp : 0 < β) (gp : 0 < γ)
    (slack : β * (internalExp 2 k*γ + 3*δ) ≤ internalExp 2 k*α*δ)
    (opt : RootOptions V κ Φ N p B R m.val (internalExp 2 k).val)
    (meet : ∀ q U v, InternalTree.Condition V.toSets κ Φ N q → InternalTree.Refines V.toSets q p →
      InternalTree.Tree V.toSets κ Φ N q U v → ∃ s, V.mem s U ∧ V.mem s B) :
    ∃ q U l, V.mem l V.omega ∧ InternalTree.Condition V.toSets κ Φ N q ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ Norms V.toSets U q ∧
      InternalTree.Refines V.toSets q p ∧ MinNorm V q U m.val ∧
      Sustains V κ N q U r γ.val δ.val ∧ Reached V κ N R l q U := by
  let d := internalExp (V:=V) 2 k
  have dp := exp_pos (two_positive V) k
  obtain ⟨j,mj,block⟩ := finite_barrier std sc tree norm meet ProductSpace.N.one_pos d 1
  let J : Iℕ V := ⟨j,mj⟩
  let L := k+J
  have kl : k ≤ L := le_add_of_nonneg_right (ProductSpace.N.nonneg _)
  have jl : J ≤ L := le_add_of_nonneg_left (ProductSpace.N.nonneg _)
  obtain ⟨f,t,tr,wt⟩ := (attain_read tree.2.1).mp (orig _ L.num)
  let z := number V t
  have bounds : number V (V.app f r) ≤ z := trunc_bound tr tree.2.1
  have tr' : Truncation V κ N p T f z.val L.val := by
    unfold z
    rw [num_recover tr.2.1]
    exact tr
  obtain ⟨a,b,e,x,y,pos,eq,small,_,_,avo,hit,sum⟩ :=
    root_budget std sc tree nd minimum opt tr' kl
  have av := avoid_ceiling (d:=d) (x:=x) (b:=b) (block L.val L.num jl) avo
  have le := capture_bound bp dp slack wt bounds eq small av sum
  rcases hit with zero|⟨q,U,⟨tq,qp,nn,lo,done⟩,mass⟩
  · have e0 : y = 0 := ProductSpace.N.ext zero
    rw [e0,mul_zero] at le
    exact ((times_pos gp pos).not_ge le).elim
  have result := sustain_smaller (κ:=κ) (N:=N) (p:=q) tq.2.1 pos (le.trans_eq (mul_comm δ y)) mass
  exact ⟨q,U,L.val,L.num,⟨U,r,tq,nn,sustained_positive tq.2.1 gp result⟩,
    tq,nn,qp,lo,result,done⟩

end
end IU11121.Spectra.FreshRows
