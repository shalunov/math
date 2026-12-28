import IU11121RowsFiniteRead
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

def PredenseFinite (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N q D : V.obj) :=
  ∃ B, V.sub B D ∧ FiniteSet V B ∧
    ∀ p, InternalTree.Condition V.toSets κ Φ N p → InternalTree.Refines V.toSets p q →
      ∃ w u, V.mem w B ∧ InternalTree.Condition V.toSets κ Φ N w ∧
        InternalTree.Condition V.toSets κ Φ N u ∧
        InternalTree.Refines V.toSets u p ∧ InternalTree.Refines V.toSets u w

theorem read_predense (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N q U r) (rd : FiniteRead V κ Φ N q U D) :
    PredenseFinite V κ Φ N q D := by
  obtain ⟨l,B,ml,sub,fin,deep⟩ := rd
  refine ⟨B,sub,fin,?_⟩
  intro p cp pq
  obtain ⟨u,Y,s,k,up,cu,tr,_,ns,lk,_⟩ :=
    high_refinement std sc cp ⟨l,ml⟩ 0 ProductSpace.N.one_pos
  have uq := InternalTree.trans _ up pq
  obtain ⟨w,mw,cw,all⟩ := deep _ _ (refined_domain tree tr uq _ tr.2.1) ns lk
  exact ⟨w,u,mw,cw,cu,up,all _ _ _ tr uq (fun _ m => m)⟩

theorem countable_fusion (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cond : InternalTree.Condition V.toSets κ Φ N P) (mf : V.Map F V.omega X)
    (dense : ∀ i, V.mem i V.omega → DenseUnder V κ Φ N P (V.app F i)) :
    ∃ q U r, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q P ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ Norms V.toSets U q ∧
      Sustains V κ N q U r (1:Iℕ V).val (4:Iℕ V).val ∧
      ∀ i, V.mem i V.omega → FiniteRead V κ Φ N q U (V.app F i) ∧
        PredenseFinite V κ Φ N q (V.app F i) := by
  obtain ⟨r,f,run⟩ := fusion_history std sc cond mf dense
  obtain ⟨q,U,tr,nn,ms,cq,qp,all⟩ := fusion_limit std sc run
  refine ⟨q,U,r,cq,qp,tr,nn,ms,?_⟩
  intro i mi
  let n : Iℕ V := ⟨i,mi⟩
  obtain ⟨_,old,_,_,_,_,ml,df⟩ := (run.2 n).1
  have rd := finite_read std sc old df ml tr (all n).1
  exact ⟨rd,read_predense std sc tr rd⟩

theorem high_reading (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cond : InternalTree.Condition V.toSets κ Φ N P) (mf : V.Map F V.omega X)
    (dense : ∀ i, V.mem i V.omega → DenseUnder V κ Φ N P (V.app F i))
    (L m : Iℕ V) (dp : 0 < δ) :
    ∃ q U s k, InternalTree.Refines V.toSets q P ∧ InternalTree.Condition V.toSets κ Φ N q ∧
      InternalTree.Tree V.toSets κ Φ N q U s ∧ Norms V.toSets U q ∧
      Node V.toSets κ N s k ∧ V.sub L.val k ∧
      Sustains V κ N q U s δ.val (δ+1).val ∧ MinNorm V q U m.val ∧
      ∀ i, V.mem i V.omega → FiniteRead V κ Φ N q U (V.app F i) := by
  obtain ⟨p,T,r,cp,pp,tr,_,_,all⟩ := countable_fusion std sc cond mf dense
  obtain ⟨q,U,s,k,qp,cq,tree,nn,ns,lk,ms,floor⟩ := high_refinement std sc cp L m dp
  refine ⟨q,U,s,k,InternalTree.trans _ qp pp,cq,tree,nn,ns,lk,ms,floor,?_⟩
  intro i mi
  obtain ⟨l,B,ml,sub,fb,rd⟩ := (all i mi).1
  refine ⟨l,B,ml,sub,fb,?_⟩
  intro x j mx nx lj
  obtain ⟨w,mw,cw,h⟩ := rd _ _ (refined_domain tr tree qp _ mx) nx lj
  exact ⟨w,mw,cw,fun _ _ _ t v => h _ _ _ t (InternalTree.trans _ v qp)⟩

end
end IU11121.Spectra.FreshRows
