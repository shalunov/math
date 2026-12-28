import IU11121RowsSplitCredit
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

def LocalCredit (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N g P X : V.obj)
    (k n c : Iℕ V) :=
  c = 0 ∨ ∃ s Q, Creature V.toSets κ Φ N k.val n.val s Q ∧ V.sub g s ∧ V.sub Q P ∧
    (∀ w, V.mem w Q ↔ V.mem w P ∧ V.sub s w ∧ ∃ j, V.atPair X w j) ∧
    ∀ h, Check V.toSets κ N k.val s h → c ≤ maskFactor k * weightBelow V X h

theorem star_credit (sc : Scale V.toSets Φ N) {k n r : Iℕ V}
    (cr : Creature V.toSets .star Φ N k.val (n+1).val g P)
    (sp : Space V (V.app N k.val) F) (bf : FiniteSet V b) (bp : 0 < number V b)
    (ts : TicketSet V P b X) (de : maskFactor k = 1 + r) :
    ∃ c : Iℕ V, LocalCredit V .star Φ N g P X k n c ∧
      r * weightBelow V X g ≤ c + number V F * number V b := by
  rcases le_total (number V F * number V b) (maskFactor k * weightBelow V X g) with l|l
  · have ck : Check V.toSets .star N k.val g g :=
      (star_check sc k).mpr ⟨cr.2.2.1,fun _ h => h,le_add_of_nonneg_right (ProductSpace.N.nonneg _)⟩
    obtain ⟨s,Q,cs,_,gs,qp,read,gain,stable⟩ := star_refinement sc cr ck sp bf bp ts l
    have le := mul_le_mul_of_nonneg_left gain (ProductSpace.N.nonneg r)
    refine ⟨r * weightBelow V X s,.inr ⟨s,Q,cs,gs,qp,read,?_⟩,
      le.trans (le_add_of_nonneg_right (ProductSpace.N.nonneg _))⟩
    intro h test
    have lo := (stable _ test).1
    apply le_of_add_le_add_right (a:=weightBelow V X s)
    exact (show r * weightBelow V X s + weightBelow V X s = maskFactor k * weightBelow V X s
      by rw [de];ring).le.trans lo
  refine ⟨0,.inl rfl,?_⟩
  rw [zero_add]
  exact (mul_le_mul_of_nonneg_right (show r ≤ maskFactor k by
    rw [de];exact le_add_of_nonneg_left ProductSpace.N.one_pos.le) (ProductSpace.N.nonneg _)).trans l

theorem star_split (sc : Scale V.toSets Φ N) {k n x : Iℕ V}
    (cr : Creature V.toSets .star Φ N k.val (n+1).val g P)
    (sp : Space V (V.app N k.val) F) (bf : FiniteSet V b) (bp : 0 < number V b)
    (ts : TicketSet V P b X) (tt : TicketSet V P b Y)
    (enough : number V F * number V b ≤ splitFactor k * x)
    (cover : x ≤ weightBelow V X g + weightBelow V Y g) :
    ∃ c u : Iℕ V, LocalCredit V .star Φ N g P X k n c ∧ LocalCredit V .star Φ N g P Y k n u ∧
      splitFactor k * (maskFactor k * x) ≤ splitFactor k * (c+u) + maskFactor k * x := by
  have dp : 0 < maskFactor k := exp_pos (two_positive V) _
  obtain ⟨r,de⟩ := internal_gap (ge_one dp)
  obtain ⟨c,lc,left⟩ := star_credit sc cr sp bf bp ts de
  obtain ⟨u,lu,right⟩ := star_credit sc cr sp bf bp tt de
  exact ⟨c,u,lc,lu,combine_credit (mask_margin k) de enough cover left right⟩

end
end IU11121.Spectra.FreshRows
