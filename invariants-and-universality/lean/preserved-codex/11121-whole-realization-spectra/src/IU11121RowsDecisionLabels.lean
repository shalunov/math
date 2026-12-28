import IU11121RowsCaptured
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

def Deciding (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p D a b l m s q : V.obj) :=
  ∃ U w k, V.mem w D ∧ InternalTree.Condition V.toSets κ Φ N w ∧
    InternalTree.Refines V.toSets w p ∧ InternalTree.Refines V.toSets q w ∧
    InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Tree V.toSets κ Φ N q U s ∧
    Norms V.toSets U q ∧ Node V.toSets κ N s k ∧ V.sub l k ∧ Sustains V κ N q U s a b ∧
    MinNorm V q U m

theorem dMinNorm (std : StandardApp V) (q U m : Nat) :
    V.D (fun z => MinNorm V (z q) (z U) (z m)) := by
  unfold MinNorm
  solveTree11121 std

theorem dDeciding (std : StandardApp V) (κ : Measured.Kind) (Φ N p d a b l m s q : Nat) :
    V.D (fun z => Deciding V κ (z Φ) (z N) (z p) (z d) (z a) (z b) (z l) (z m) (z s) (z q)) := by
  unfold Deciding
  repeat' first | apply dSustains std | apply dMinNorm std | apply codeCondition std | apply codeTree std | apply codeNorms std | apply codeRefines std | apply codeNode std | apply D.sub | apply D.some | apply D.atom | apply D.both

theorem decision_labels (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (roots : ∀ s, V.mem s B ↔ V.mem s T ∧ DecisionRoot V κ Φ N p D δ.val (δ+1).val l m s)
    (le : V.sub n m) :
    ∃ R, RootOptions V κ Φ N p B R n δ.val ∧ ∀ s q, V.atPair R s q →
      Deciding V κ Φ N p D δ.val (δ+1).val l m s q := by
  obtain ⟨H,all⟩ := all_nodes std κ sc
  obtain ⟨J,pr⟩ := V.cartesian H (tower V V.omega 10)
  obtain ⟨R,rr⟩ := V.relate T (V.power J)
    (push Φ (push N (push p (push D (push δ.val (push (δ+1).val (push l (V.env m))))))))
    (fun z => Deciding V κ (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 0) (z 1))
    (dDeciding std κ 5 6 7 8 9 10 11 12 0 1)
  refine ⟨R,?_,?_⟩
  · intro s ms
    obtain ⟨mt,q,h⟩ := (roots _).mp ms
    change Deciding V κ Φ N p D δ.val (δ+1).val l m s q at h
    have d := h
    obtain ⟨U,w,k,_,_,wp,qw,_,tr,nn,_,_,mass,floor⟩ := h
    have qj := (V.laws.power_spec _ _).mpr (shaped_bounded sc pr all (tree_shaped tr))
    rw [next_val] at mass
    exact ⟨q,U,(rr.2 _ _ mt qj).mpr d,tr,InternalTree.trans _ qw wp,nn,
      fun _ _ _ _ _ x c => join_sub (V:=V) le (floor _ _ _ _ _ x c),mass⟩
  intro s q h
  obtain ⟨v,w,mv,mw,e⟩ := rr.1 _ h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  exact (rr.2 _ _ mv mw).mp h

end
end IU11121.Spectra.FreshRows
