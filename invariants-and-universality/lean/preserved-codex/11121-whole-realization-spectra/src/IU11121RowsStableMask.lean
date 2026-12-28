import IU11121RowsMaskEstimates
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

theorem stable_mask (mf : FiniteSet V m) (sp : Space V m F) (bf : FiniteSet V b)
    (bp : 0 < number V b) (ts : TicketSet V F b X) (ms : Mask V.toSets m g) (k : Iℕ V)
    (large : number V F * number V b ≤ maskFactor k * weightBelow V X g) :
    ∃ s, Mask V.toSets m s ∧ V.sub g s ∧ number V s ≤ number V g + maskAllowance k ∧
      weightBelow V X g ≤ weightBelow V X s ∧
      ∀ h, Mask V.toSets m h → V.sub s h → number V h ≤ number V s + maskLimit k →
        maskFactor k * weightBelow V X s ≤ maskFactor k * weightBelow V X h + weightBelow V X s ∧
        maskFactor k * weightBelow V X h ≤ maskFactor k * weightBelow V X s + weightBelow V X s := by
  let c := maskLimit k
  let d := maskFactor k
  let a := maskAllowance k
  let t := number V F * number V b
  have cp : 0 < c := exp_pos (two_positive V) _
  have dp : 0 < d := exp_pos (two_positive V) _
  have ap : 0 < a := times_pos cp (times_pos (times_pos dp dp) dp)
  have tp : 0 < t := times_pos (space_pos mf sp) bp
  obtain ⟨s,sm,gs,best⟩ := cost_minimum mf sp bf ts ms a (β:=t) rfl
  obtain ⟨gain,budget⟩ := mask_estimates (best g ms (fun _ l => l))
    (number_mono (mask_fin mf sm) gs) (weight_bound mf sp bf ts sm) ap tp
  have upper : ∀ h, Mask V.toSets m h → V.sub s h → number V h ≤ number V s + c →
      a * weightBelow V X h ≤ a * weightBelow V X s + c*t :=
    fun h mh sh le => mask_stability (best h mh (join_sub (V:=V) gs sh)) le
  have total : t ≤ d * weightBelow V X s :=
    large.trans (mul_le_mul_of_nonneg_left gain dp.le)
  refine ⟨s,sm,gs,budget,gain,?_⟩
  intro h mh sh le
  obtain ⟨n,eq⟩ := internal_gap (number_mono (mask_fin mf mh) sh)
  have nc : n ≤ c := le_of_add_le_add_left (eq.symm.le.trans le)
  have low := loss_bound mf sp bf ts sm upper n nc h mh sh eq
  have low' := low.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (binary_mono nc) (ProductSpace.N.nonneg _)) _)
  obtain ⟨down,up⟩ := mask_small_error cp dp (a:=a) rfl total low'
  exact ⟨down,up (upper _ mh sh le)⟩

end
end IU11121.Spectra.FreshRows
