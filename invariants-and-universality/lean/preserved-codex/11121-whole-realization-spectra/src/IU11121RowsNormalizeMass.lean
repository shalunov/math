import IU11121RowsPureSufficient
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


theorem division_le (cm : Cut V.toSets m) {x y : Amount V}
    (xy : x ≤ y) (ym : V.sub y.val m) (dx : IU11122.CutDivision V m x.val u)
    (dy : IU11122.CutDivision V m y.val v) :
    V.sub u v ∧ (u = v → x = y) := by
  obtain ⟨z,hz⟩ := amount_gap xy
  have zy : z ≤ y := hz ▸ le_add_of_nonneg_left (amount_nonneg x)
  obtain ⟨w,dw⟩ := IU11122.division_set (V := V) m z.val
  have cu := IU11122.division_cut x.cut (join_sub (show V.sub x.val y.val from xy) ym) dx
  have cv := IU11122.division_cut y.cut ym dy
  have cw := IU11122.division_cut z.cut (join_sub (show V.sub z.val y.val from zy) ym) dw
  let U : Amount V := ⟨u,cu⟩
  let W : Amount V := ⟨w,cw⟩
  let Y : Amount V := ⟨v,cv⟩
  have sum := (amount_read U W Y).mp (IU11122.division_add cm x.cut z.cut y.cut cu cw dx dw dy
    ((amount_read x z y).mpr hz))
  refine ⟨show U ≤ Y from sum ▸ le_add_of_nonneg_right (amount_nonneg W),fun eq => ?_⟩
  have zw : W = 0 := add_left_cancel ((sum.trans (amount_eq eq).symm).trans (add_zero U).symm)
  have zz : z = 0 := amount_eq ((IU11122.division_empty_iff cm z.cut dw).mp (congrArg Amount.val zw))
  rw [zz,add_zero] at hz
  exact hz

theorem division_cancel (cm : Cut V.toSets m) (cx : Cut V.toSets x) (cy : Cut V.toSets y)
    (xm : V.sub x m) (ym : V.sub y m)
    (dx : IU11122.CutDivision V m x u) (dy : IU11122.CutDivision V m y u) : x = y := by
  let X : Amount V := ⟨x,cx⟩
  let Y : Amount V := ⟨y,cy⟩
  rcases le_total X Y with h|h
  · exact congrArg Amount.val ((division_le cm h ym dx dy).2 rfl)
  exact congrArg Amount.val ((division_le cm h xm dy dx).2 rfl).symm

theorem lebesgue_value (lb : Leb V.toSets i b μ) (ct : Cut V.toSets t)
    (le : V.sub t (V.app μ i)) : ∃ a, V.mem a b ∧ V.app μ a = t := by
  have pr := lb.2.1
  by_cases zero : t = V.empty
  · exact ⟨_,sigma_empty pr.1,pr.2.2.2.1.trans zero.symm⟩
  by_cases full : t = V.app μ i
  · exact ⟨_,pr.1.2.1,full.symm⟩
  obtain ⟨o,uo,val⟩ := lb.1.1
  have mt : V.mem t i := (val t).mpr ⟨ct,zero,by rw [same_unit uo pr.2.2.2.2.1]; exact ⟨le,full⟩⟩
  obtain ⟨a,ray⟩ := ray_at V i t
  exact ⟨a,lb.1.2.2.1 a ⟨_,mt,ray⟩,lb.2.2 t _ mt ray⟩

end
end IU11121.Spectra.FreshRows
