import IU11121RowsUnboundedTests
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

def AboveNode (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p t q : V.obj) :=
  InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
  ∃ U s, InternalTree.Tree V.toSets κ Φ N q U s ∧ V.sub t s

def LivePrefix (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p T t s : V.obj) :=
  V.mem t T ∧ V.sub t s ∧ ∃ q, AboveNode V κ Φ N p t q

theorem dAboveNode (std : StandardApp V) (κ : Measured.Kind) (Φ N p t q : Nat) :
    V.D (fun z => AboveNode V κ (z Φ) (z N) (z p) (z t) (z q)) := by
  unfold AboveNode
  repeat' first | apply codeCondition std | apply codeRefines std | apply codeTree std |
    apply D.both | apply D.some | apply D.sub

theorem dLivePrefix (std : StandardApp V) (κ : Measured.Kind) (Φ N p T t s : Nat) :
    V.D (fun z => LivePrefix V κ (z Φ) (z N) (z p) (z T) (z t) (z s)) := by
  unfold LivePrefix
  repeat' first | apply dAboveNode std | apply D.both | apply D.some | apply D.sub | apply D.atom

theorem above_mono (ts : V.sub t s) (h : AboveNode V κ Φ N p s q) : AboveNode V κ Φ N p t q := by
  obtain ⟨cq,qp,U,r,tr,sr⟩ := h
  exact ⟨cq,qp,U,r,tr,fun _ m => sr _ (ts _ m)⟩

theorem longest_live (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cp : InternalTree.Condition V.toSets κ Φ N p)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (ms : V.mem s T) :
    ∃ q, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      ∀ t, LivePrefix V κ Φ N p T t s → AboveNode V κ Φ N p t q := by
  obtain ⟨k,ns⟩ := labelled tree ms
  let l : Iℕ V := ⟨k,ns.1⟩
  obtain ⟨A,cut⟩ := V.cut (V.succ k) (push Φ (push N (push p (push T (V.env s)))))
    (fun z => ∃ t, LivePrefix V κ (z 1) (z 2) (z 3) (z 4) t (z 5) ∧ Node V.toSets κ (z 2) t (z 0))
    (by apply D.some; apply D.both; apply dLivePrefix std; apply codeNode std)
  have bd (t i) (nt : Node V.toSets κ N t i) (ts : V.sub t s) : V.mem i (V.succ k) := by
    let j : Iℕ V := ⟨i,nt.1⟩
    have lt : j < l+1 := lt_of_le_of_lt (show j ≤ l from length_sub nt ns ts)
      (lt_add_of_pos_right _ ProductSpace.N.one_pos)
    rw [ProductSpace.N.lt,next_val] at lt
    exact lt
  obtain ⟨j,nr⟩ := labelled tree tree.2.1
  have rs := (tree.2.2 _ ms).1
  have mr : V.mem j A := (cut _).mpr ⟨bd _ _ nr rs,r,
    ⟨tree.2.1,rs,p,cp,InternalTree.refl _ _,T,r,tree,fun _ m => m⟩,nr⟩
  obtain ⟨i,mi,max⟩ := maximum_bounded (α:=l) mr (fun _ m => ((cut _).mp m).1)
  obtain ⟨_,u,⟨_,us,q,hq⟩,nu⟩ := (cut _).mp mi
  refine ⟨q,hq.1,hq.2.1,?_⟩
  intro t ht
  obtain ⟨d,nt⟩ := labelled tree ht.1
  have md : V.mem d A := (cut _).mpr ⟨bd _ _ nt ht.2.1,t,ht,nt⟩
  exact above_mono (node_compare sc nt nu ns ht.2.1 us (max _ md)) hq

end
end IU11121.Spectra.FreshRows
