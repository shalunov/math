import IU11121RowsGraftWeights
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

theorem graft_mass (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {k c : Iℕ V} (nd : Node V.toSets κ N s k.val)
    (sp : Space V (arity V.toSets κ N k.val) F) (pf : V.sub P F)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k.val v ∧ V.app v k.val = w)
    (mf : V.Map f T V.omega) (bd : ∀ v, V.mem v T → V.sub (V.app f v) β.val)
    (wx : WordTickets V κ N T f s k.val X)
    (fit : ∀ w, V.mem w Q ↔ V.mem w P ∧ V.sub g w ∧ ∃ i, V.atPair X w i)
    (credit : ∀ h, Check V.toSets κ N k.val g h → c ≤ maskFactor k * weightBelow V X h)
    (fd : ForkDomain V κ N T s k.val Q A) (fa : FiniteSet V A)
    (br : BranchTrees V κ Φ N A π τ) (fu : ForkUnion V s A τ U)
    (cell : InternalTree.Cell V.toSets q s k.val n g Q)
    (sl : ∀ v, V.mem v A → RootSlice V U q v (V.app τ v) (V.app π v))
    (bp : 0 < β) (maxC : c ≤ maskFactor k * (number V F * β))
    (att : ∀ v, V.mem v A → Attains V κ N (V.app π v) (V.app τ v) v (V.app f v) β.val l) :
    Attains V κ N q U s c.val (maskFactor k * (number V F * β)).val l := by
  have fp := space_pos (finite_num V (arity_number sc κ k.num)) sp
  let d := number V F * maskFactor k
  have dp : 0 < d := times_pos fp (exp_pos (two_positive V) _)
  obtain ⟨a,σ,ap,all⟩ := common_weights std sc br fa fu
    (fun v mv => (mf.2 _ ((fd _).mp mv).1.1).1) att bp dp
  let b := a*(β*d)
  have eq : maskFactor k * (number V F * β) = β*d := by unfold d;ring
  have ch := fork_children sc nd fd br fu
  obtain ⟨u,mu,root,parts⟩ := fork_function std sc nd fd br fu (a*c).num
    (σ:=σ) (fun v mv _ mx => ((all v mv).1.1.2 _ mx).1)
  have bound (v) (mv : V.mem v U) : V.sub (V.app u v) b.val := by
    rcases (fu _).mp mv with rfl|⟨w,mw,vw⟩
    · rw [root]
      exact ProductSpace.N.sub.mp (mul_le_mul_of_nonneg_left (maxC.trans_eq eq) ap.le)
    rw [← (parts _ mw).2 _ vw]
    exact (all _ mw).1.2.2.2.1 _ vw
  have floor (v) (mv : V.mem v A) : number V (V.app f v)*(a*d) ≤ number V (V.app u v) := by
    rw [← (parts _ mv).2 _ (br _ mv).2.1]
    exact (all _ mv).2
  have localRoot := graft_local std sc nd sp pf pos mf bd wx fit credit fd ch mu
    (α:=b) bound root floor
  have ms := (fu s).mpr (.inl rfl)
  apply (attain_read ms).mpr
  refine ⟨u,b.val,⟨mu,b.num,ProductSpace.N.pos.mp (times_pos ap (times_pos bp dp)),bound,?_⟩,?_⟩
  · intro x j m h Z mx cx mj
    rcases (fu _).mp mx with rfl|⟨v,mv,xv⟩
    · obtain ⟨e,_,e',_⟩ := cell_unique cell cx
      rw [← e,← e']
      exact localRoot
    exact lift_branch_local (sl _ mv) (parts _ mv) xv
      ((all _ mv).1.2.2.2.2 _ _ _ _ _ xv ((slice_cell (sl _ mv) xv).mpr cx) mj)
  rw [root,number_val,number_val,eq]
  unfold b
  exact le_of_eq (by ring)

end
end IU11121.Spectra.FreshRows
