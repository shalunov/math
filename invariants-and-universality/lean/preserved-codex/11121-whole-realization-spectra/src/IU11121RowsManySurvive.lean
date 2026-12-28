import IU11121RowsSurvivalCut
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

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

theorem many_survive (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {k h : Iℕ V} (nd : Node V.toSets κ N r k.val) (kh : k ≤ h)
    (large : 16 ≤ internalExp 2 k) (norm : MinNorm V p T (1:Iℕ V).val)
    (mass : Sustains V κ N p T r (1:Iℕ V).val (2:Iℕ V).val)
    (sys : MeanSystem V κ N T B J h 1) :
    ∃ G, V.sub G J ∧ number V J ≤ 8*number V G ∧
      ∀ i, V.mem i G → ∀ l, V.mem l V.omega →
        CutPass V κ Φ N p r (V.app (V.app B k.val) i) (1:Iℕ V).val (16:Iℕ V).val V.one l := by
  obtain ⟨m,all⟩ := common_survival_cut std κ Φ N p r (V.app B k.val)
    (1:Iℕ V).val (16:Iℕ V).val V.one sys.1
  let l := h+m
  have hl : h ≤ l := le_add_of_nonneg_right (ProductSpace.N.nonneg _)
  have ml : m ≤ l := le_add_of_nonneg_left (ProductSpace.N.nonneg _)
  obtain ⟨f,t,tr,orig⟩ := (attain_read tree.2.1).mp (mass _ l.num)
  have tn := tr.2.1
  let a : Iℕ V := ⟨t,tn⟩
  obtain ⟨x,b,e,u,bp,eq,small,row,avg⟩ := root_mean std sc tree nd norm sys (t:=a) tr hl kh
  obtain ⟨G,sub,high,cap⟩ := score_mark sys.1 row.1 (fun _ j => (row.2 _ j).1) (β:=b) 16
  have err := (mul_le_mul_of_nonneg_right large (ProductSpace.N.nonneg e)).trans small
  have orig' : 1*a ≤ 2*amountAt V f r := by
    rw [show a = number V t from (number_val a).symm]
    exact orig
  refine ⟨G,sub,count_marked bp eq orig' err avg cap,?_⟩
  intro i mi
  have mj := sub _ mi
  have sv := (row.2 _ mj).2
  rw [← num_recover (row.1.2 _ mj).1] at sv
  exact all _ mj (cut_pass_mono (high_score_pass bp sv (high _ mi)) (ProductSpace.N.sub.mp ml))

theorem many_refinements (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    {k h : Iℕ V} (nd : Node V.toSets κ N r k.val) (kh : k ≤ h)
    (large : 16 ≤ internalExp 2 k) (norm : MinNorm V p T (1:Iℕ V).val)
    (mass : Sustains V κ N p T r (1:Iℕ V).val (2:Iℕ V).val)
    (sys : MeanSystem V κ N T B J h 1) :
    ∃ G, V.sub G J ∧ number V J ≤ 8*number V G ∧
      ∀ i, V.mem i G → ∃ q U, InternalTree.Condition V.toSets κ Φ N q ∧
        InternalTree.Refines V.toSets q p ∧ InternalTree.Tree V.toSets κ Φ N q U r ∧
        Disjoint V.toSets U (V.app (V.app B k.val) i) := by
  obtain ⟨G,sub,good,all⟩ := many_survive std sc tree nd kh large norm mass sys
  exact ⟨G,sub,good,fun _ m => avoiding_limit std sc tree nn
    (δ:=1) (β:=16) ProductSpace.N.one_pos (all _ m)⟩

end
end IU11121.Spectra.FreshRows
