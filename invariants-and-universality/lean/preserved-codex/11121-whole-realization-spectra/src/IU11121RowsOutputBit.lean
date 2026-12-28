import IU11121RowsBitMasks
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

theorem two_output_bits (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets .star Φ N p T r)
    {k n : Iℕ V} (ms : V.mem s T) (cp : InternalTree.Cell V.toSets p s k.val (n+1).val g P)
    (lo : V.sub m n.val) (below : V.mem k.val l) (fresh : ¬V.mem s B) (fresh' : ¬V.mem s C)
    (sp : Space V (V.app N k.val) F) (su : V.sub u (V.app N k.val)) (mg : V.Map g u V.two)
    (mi : V.mem i (V.app N k.val)) (no : ¬V.mem i u)
    (mf : V.Map f T V.omega) (bd : ∀ v, V.mem v T → V.sub (V.app f v) β.val)
    (wx : WordTickets V .star N T f s k.val X) (bp : 0 < β)
    (left : ∀ v, Child V.toSets .star N T s k.val v → V.app (V.app v k.val) i = V.empty →
      BranchSuccess V .star Φ N p B R l m v (V.app f v) β.val false)
    (right : ∀ v, Child V.toSets .star N T s k.val v → V.app (V.app v k.val) i = V.one →
      BranchSuccess V .star Φ N p C R l m v (V.app f v) β.val false) :
    ∃ x y : Iℕ V, x ≤ maskFactor k * (number V F * β) ∧
      y ≤ maskFactor k * (number V F * β) ∧
      BranchSuccess V .star Φ N p B R l m s x.val (maskFactor k * (number V F * β)).val false ∧
      BranchSuccess V .star Φ N p C R l m s y.val (maskFactor k * (number V F * β)).val false ∧
      2 * (maskFactor k * weightBelow V X g) ≤ x + y + 4*(number V F * β) := by
  obtain ⟨_,cr,pos⟩ := cell_data tree ms cp
  have ts : TicketSet V F β.val X := by
    intro z mz
    obtain ⟨v,j,ch,mj,rfl⟩ := (wx _).mp mz
    have mw := (pos _).mpr ⟨v,ch,rfl⟩
    exact ⟨_,_,(sp _).mpr (cr.2.2.2.2.1 _ mw).1,bd _ ch.1 _ mj,rfl⟩
  obtain ⟨h,t,ck,ct,lh,ht,split⟩ := bit_masks sc sp β.finite ts su mg mi no
  have word (v) (ch : Child V.toSets .star N T s k.val v) :
      V.Map (V.app v k.val) (V.app N k.val) V.two :=
    ch.2.1.2.2 _ ((V.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨x,xb,xs,xl⟩ := checked_realization std sc tree ms cp lo below fresh sp mf bd wx
    ck bp (R:=R) (side:=false) (fun _ ch le => left _ ch (map_at (word _ ch) (le _ lh)))
  obtain ⟨y,yb,ys,yl⟩ := checked_realization std sc tree ms cp lo below fresh' sp mf bd wx
    ct bp (R:=R) (side:=false) (fun _ ch le => right _ ch (map_at (word _ ch) (le _ ht)))
  refine ⟨x,y,xb,yb,xs,ys,?_⟩
  rw [← mul_assoc,mul_comm 2,mul_assoc,split,mul_add]
  exact (add_le_add xl yl).trans_eq (by ring)

end
end IU11121.Spectra.FreshRows
