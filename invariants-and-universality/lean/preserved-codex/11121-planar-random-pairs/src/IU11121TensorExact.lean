import IU11121TensorBounds
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

theorem tensor_witness (cz : Cut V.toSets z) (hb : 0 < B)
    (mem : V.mem (frac A B) z)
    (high : ∀ m : N V, 0 < m → idx V z m*m ≤ idx V x m * idx V y m + 7*m) :
    ∃ M : N V, 0 < M ∧ A*(M*M) < idx V x M * idx V y M * B := by
  obtain ⟨_,r,mr,lt⟩ := cz.2.1 _ mem
  obtain ⟨c,d,_,dp,rfl⟩ := read_pos (cz.2.1 _ mr).1
  have small := (frac_lt hb dp).mp lt
  let k : N V := 7+1
  let m := B*d*(k+1)
  have hm := times_pos (times_pos hb dp) (next_pos k)
  have t : c*B*(k+1) ≤ idx V z m+1 := by
    apply le_of_not_gt
    intro bad
    have eq : c*B*(k+1)*d = c*m := by unfold m; ring
    exact (times_lt bad dp).not_ge (eq.symm ▸ fraction_bound cz dp hm mr)
  have low : A*d*(k+1)+7 < idx V z m := by
    have gap := (gap_scale small k).trans_le t
    unfold k at *
    grind only
  have sharp := (times_lt low hm).trans_le (high m hm)
  rw [add_mul] at sharp
  have short : A*d*(k+1)*m < idx V x m * idx V y m := by grind only
  exact ⟨m,hm,by rw [show A*(m*m) = A*d*(k+1)*m*B by unfold m; ring]; exact times_lt short hb⟩

theorem tensor_member (cz : Cut V.toSets z) (ha : 0 < A) (hb : 0 < B) (hm : 0 < M)
    (lt : A*(M*M) < C*B)
    (low : ∀ L : N V, 0 < L → C*L ≤ idx V z (M*M*L) + 1) :
    V.mem (frac A B) z := by
  have hl := times_pos hb (next_pos (1 : N V))
  have h := low _ hl
  rw [← mul_assoc C] at h
  have gap := (gap_scale lt 1).trans_le h
  have l : A*(M*M)*(1+1) < idx V z (M*M*(B*(1+1))) := by grind only
  apply fraction_lower cz ha hb (times_pos (times_pos hm hm) hl)
  rw [show A*(M*M*(B*(1+1))) = A*(M*M)*(1+1)*B by ring]
  exact times_lt l hb

variable {b' c' f' g' : V.obj}
theorem axes_independent (P : Data V j x b c f g) (Q : Data V i y b' c' f' g')
    (Lx : Lens V j x i y h p) (Ly : Lens V j x i y l q)
    (apart : ApartAxes V i h l)
    (ha : V.mem a b') (hd : V.mem d b') (he : V.mem e b)
    (me : Parallel V x p q a d e) :
    CutProduct V (V.app g' a) (V.app g' d) (V.app g e) := by
  refine ⟨Q.cut ha,Q.cut hd,P.cut he,?_⟩
  intro A B ap bp
  constructor
  · exact fun m => tensor_witness (P.cut he) bp m
      (fun _ => axis_upper P Q Lx Ly apart ha hd he me)
  rintro ⟨M,hm,lt⟩
  exact tensor_member (P.cut he) ap bp hm lt
    (fun _ => axis_scaled P Q Lx Ly apart ha hd he me hm)

end
end IU11121.ProductSpace
