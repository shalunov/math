import IU11121FreshProjected
import IU11121TensorExact
import IU11121DensityField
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

theorem scale_right {a d e v w : V.obj}
    (h : CutProduct V a d e) (k : CutProduct V a v w) (le : V.sub d v) : V.sub e w := by
  intro q hq
  obtain ⟨A,B,ha,hb,rfl⟩ := read_pos (h.2.2.1.2.1 _ hq).1
  obtain ⟨m,hm,r⟩ := (h.2.2.2 A B ha hb).mp hq
  have low := idx_mono h.2.1 k.2.1 hm le
  exact (k.2.2.2 A B ha hb).mpr ⟨m,hm,r.trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low (N.nonneg _)) (N.nonneg _))⟩

theorem scale_bound (h : CutProduct V x y z) (ha : 0 < α) (hb : 0 < β)
    (nr : ¬ V.mem (frac α β) y) (hm : 0 < M) :
    idx V z M * β ≤ (idx V x M + 1) * α := by
  rcases below_grid h.2.2.1 hm with e|e
  · rw [e,zero_mul]; exact N.nonneg _
  have pos : 0 < idx V z M := by
    obtain ⟨A,B,ha',_,eq⟩ := read_pos (h.2.2.1.2.1 _ e).1
    have en := (ordered_inj (M := V) eq).1
    exact (show idx V z M = A from N.ext en).symm ▸ ha'
  obtain ⟨m,om,prod⟩ := (h.2.2.2 _ _ pos hm).mp e
  have le : idx V y m * β ≤ α*m :=
    le_of_not_gt fun gt => nr (fraction_lower h.2.1 ha hb om gt)
  have small : idx V z M * β * m < idx V x m * (M * α) := by
    apply (times_iff om).mp
    calc
      _ = idx V z M * (m*m) * β := by ring
      _ < idx V x m * idx V y m * M * β := times_lt prod hb
      _ = idx V x m * M * (idx V y m * β) := by ring
      _ ≤ idx V x m * M * (α * m) := mul_le_mul_of_nonneg_left le (N.nonneg _)
      _ = _ := by ring
  have q := fraction_lower h.1 (times_pos pos hb) (times_pos hm ha) om small
  have b := fraction_bound h.1 (times_pos hm ha) hm q
  apply le_of_not_gt
  intro bad
  exact b.not_gt (by simpa only [mul_comm M α,mul_assoc] using times_lt bad hm)

end
end IU11121.Spectra.FreshRows
