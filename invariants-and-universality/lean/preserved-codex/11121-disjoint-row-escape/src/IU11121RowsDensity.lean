import IU11121RowsTensor
import IU11121FreshLaw
import IU11121CutClosure
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

theorem positive_local (P : Data V j x b c f g) (hp : Positive V.toSets b g p)
    (ha : 0 < α) (gap : α < β) :
    ∃ B s, V.mem B b ∧ FiniteSubset V.toSets s j ∧ Controls V x B s ∧
      ∀ y e, ¬ V.mem (frac α β) y → CutProduct V (V.app g B) y (V.app g e) →
        ∀ d, Cap V B p d → ¬ V.sub (V.app g d) (V.app g e) := by
  obtain ⟨a,h,ap,bp,mp⟩ := P.above_zero hp
  let N' := 6*β+2
  let m := h*N'
  have op := next_pos (6*β+1)
  have nm : 0 < N' := by simpa only [N',show (2 : N V) = 1+1 by norm_num,add_assoc] using op
  have pm : 0 < m := times_pos bp nm
  obtain ⟨B,t,hB,q,df,small⟩ := P.approx_field hp.1 mp pm
  have hb := P.field hB
  obtain ⟨_,s,fin,ctrl⟩ := (P.led.1 B).mp hB
  refine ⟨B,s,hb,fin,ctrl,fun y e ny prod d cap sub => ?_⟩
  have hd := P.cap hb hp.1 cap
  have rest : Diff V.toSets B d t := by
    intro z
    rw [df,cap]
    exact and_congr_right fun hz => not_congr (and_iff_right hz).symm
  have rem := (P.partition_cost hb hd (fun _ hz => ((cap _).mp hz).1) rest pm).2
  have low : N' ≤ idx V (V.app g B) m + 1 := by
    apply le_of_not_gt
    intro bad
    have lt := times_lt bad bp
    have lb : h*N' ≤ a*m := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (ge_one ap) (N.nonneg m)
    rw [mul_comm h] at lb
    exact lt.not_ge (lb.trans (fraction_bound (P.cut hb) bp pm q))
  have cb := scale_bound prod ha (ha.trans gap) ny pm
  have le := idx_mono (P.cut hd) prod.2.2.1 pm sub
  have b1 := mul_le_mul_of_nonneg_right le (N.nonneg β)
  have b2 := mul_le_mul_of_nonneg_right rem (N.nonneg β)
  have b3 := mul_le_mul_of_nonneg_left (step_le.mpr gap)
    (N.nonneg (idx V (V.app g B) m+1))
  have b4 := mul_le_mul_of_nonneg_right small (N.nonneg β)
  unfold cost at b2 b4
  unfold N' at low
  simp only [add_mul,mul_add,mul_one,one_mul] at b1 b2 b3 b4 cb
  rw [show 2*β = β+β by ring] at b2
  rw [show 6*β = β+β+β+β+β+β by ring] at low
  have positiveOne : (0 : N V) < 1 := by exact N.pos.mpr (one_ne V.laws)
  rw [show (2 : N V) = 1+1 by norm_num] at low
  grind only

end
end IU11121.Spectra.FreshRows
