import IU11121RowsSliceMass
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

theorem refined_domain (old : InternalTree.Tree V.toSets κ Φ N p T r)
    (new : InternalTree.Tree V.toSets κ Φ N q U s) (le : InternalTree.Refines V.toSets q p) :
    V.sub U T := by
  obtain ⟨_,mp⟩ := old.1
  obtain ⟨_,mq⟩ := new.1
  intro v mv
  obtain ⟨⟨_,e⟩,_⟩ := le v ⟨_,(mq.2 _ mv).2⟩
  exact (pair_domain mp e).1

def DecisionRoot (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p D a b l m s : V.obj) :=
  ∃ q U w k, V.mem w D ∧ InternalTree.Condition V.toSets κ Φ N w ∧
    InternalTree.Refines V.toSets w p ∧ InternalTree.Refines V.toSets q w ∧
    InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Tree V.toSets κ Φ N q U s ∧
    Norms V.toSets U q ∧ Node V.toSets κ N s k ∧ V.sub l k ∧ Sustains V κ N q U s a b ∧
    ∀ v j n g P, V.mem v U → InternalTree.Cell V.toSets q v j n g P → V.sub m n

theorem dDecisionRoot (std : StandardApp V) (κ : Measured.Kind) (Φ N p d a b l m s : Nat) :
    V.D (fun z => DecisionRoot V κ (z Φ) (z N) (z p) (z d) (z a) (z b) (z l) (z m) (z s)) := by
  unfold DecisionRoot
  repeat' first | apply dSustains std | apply codeCondition std | apply codeTree std | apply codeNorms std | apply codeCell std | apply codeRefines std | apply codeNode std | apply D.sub | apply D.some | apply D.atom | apply D.both | apply D.every | apply D.imp

def DenseUnder (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p D : V.obj) :=
  ∀ q, InternalTree.Condition V.toSets κ Φ N q → InternalTree.Refines V.toSets q p →
    ∃ w, V.mem w D ∧ InternalTree.Condition V.toSets κ Φ N w ∧ InternalTree.Refines V.toSets w q

theorem unavoidable_roots (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (dense : DenseUnder V κ Φ N p D) (L m : Iℕ V) (dp : 0 < δ) :
    ∃ B, (∀ s, V.mem s B ↔ V.mem s T ∧
      DecisionRoot V κ Φ N p D δ.val (δ+1).val L.val m.val s) ∧
      ∀ q U v, InternalTree.Condition V.toSets κ Φ N q → InternalTree.Refines V.toSets q p →
        InternalTree.Tree V.toSets κ Φ N q U v → ∃ s, V.mem s U ∧ V.mem s B := by
  obtain ⟨B,rd⟩ := V.cut T
    (push Φ (push N (push p (push D (push δ.val (push (δ+1).val (push L.val (V.env m.val))))))))
    (fun z => DecisionRoot V κ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 0))
    (dDecisionRoot std κ 1 2 3 4 5 6 7 8 0)
  refine ⟨B,rd,?_⟩
  intro q U v cq qp tq
  obtain ⟨w,mw,cw,wq⟩ := dense q cq qp
  obtain ⟨u,A,s,k,uw,cu,tu,nu,ns,lk,h,lo⟩ := high_refinement std sc cw L m dp
  have su := refined_domain tq tu (InternalTree.trans _ uw wq) s tu.2.1
  exact ⟨s,su,(rd _).mpr ⟨refined_domain tree tq qp s su,
    u,A,w,k,mw,cw,InternalTree.trans _ wq qp,uw,cu,tu,nu,ns,lk,h,lo⟩⟩

end
end IU11121.Spectra.FreshRows
