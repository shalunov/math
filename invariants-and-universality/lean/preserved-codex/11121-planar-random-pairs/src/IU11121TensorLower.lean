import IU11121PlaneTests
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

/-- A single internal denominator suffices to read the product lower
cut. Both approximants are the largest numerators below their cuts
(with zero as default) at that denominator. -/
def CutProduct (V : ZFCModel.{0}) (x y z : V.obj) :=
  Cut V.toSets x ∧ Cut V.toSets y ∧ Cut V.toSets z ∧
  ∀ A B : N V, 0 < A → 0 < B →
    (V.mem (frac A B) z ↔ ∃ M : N V, 0 < M ∧ A*(M*M) < idx V x M * idx V y M * B)

theorem tensor_grid {G H : N V}
    (hf : 0 < F) (hh : 0 < H) (wa : Weight E F x) (wd : Weight G H y)
    (wt : Weight (E*G) (F*H) t) (qa : V.mem (frac A M) x) (qd : V.mem (frac C M) y)
    (hm : 0 < M) (hk : 0 < K) :
    A*C*K ≤ idx V t (M*M*K) := by
  have l := (frac_lt hm hf).mp ((wa _).mp qa).2
  have r := (frac_lt hm hh).mp ((wd _).mp qd).2
  have ap := frac_pos_left ((wa _).mp qa).1
  have cp := frac_pos_left ((wd _).mp qd).1
  have lt : A*C*(F*H) < E*G*(M*M) := by
    rw [show E*G*(M*M) = E*M*(G*M) by ring,show A*C*(F*H) = A*F*(C*H) by ring]
    exact (times_lt l (times_pos cp hh)).trans (by
      rw [mul_comm,mul_comm (E*M)]; exact times_lt r ((times_pos ap hf).trans l))
  have m := times_pos (times_pos hm hm) hk
  apply below_max (weight_cut (times_pos hf hh) wt) m
  apply (wt _).mpr
  refine ⟨positive (times_pos (times_pos ap cp) hk) m,(frac_lt m (times_pos hf hh)).mpr ?_⟩
  rw [mul_right_comm,← mul_assoc (E*G)]
  exact times_lt lt hk

def ApartAxes (V : ZFCModel.{0}) (i h l : V.obj) :=
  ∀ a d, V.mem a i → V.mem d i → V.app h a ≠ V.app l d

variable {b' c' f' g' : V.obj}
variable (P : Data V j x b c f g) (Q : Data V i y b' c' f' g')
    (Lx : Lens V j x i y h p) (Ly : Lens V j x i y l q)
    (apart : ApartAxes V i h l)
include P Q Lx Ly apart

theorem axis_finite (ha : V.mem a c') (hd : V.mem d c')
    (me : ∀ o, V.mem o e ↔ V.mem o x ∧ V.mem (V.app p o) a ∧ V.mem (V.app q o) d)
    (qa : V.mem (frac A M) (V.app g' a)) (qd : V.mem (frac C M) (V.app g' d))
    (hm : 0 < M) (hk : 0 < K) :
    V.mem e b ∧ A*C*K ≤ cost V g e (M*M*K) := by
  obtain ⟨r,pr⟩ := project_event (V := V) Lx.mp a
  obtain ⟨hr,eq⟩ := Lx.field_exact P Q ha pr
  obtain ⟨_,v,fi,dep⟩ := (Q.led.1 _).mp ha
  obtain ⟨w,wj,sw⟩ := join_slots (finite_zero V j) fi Lx.mh Lx.ih
  have ctrl := view_support P.alg.1 Q.alg.1 Lx.mh Lx.mp Lx.view pr fi.1 dep wj.1 sw.right
  have dis : Away V l i w := by
    intro n hn h
    obtain bad | ⟨z,hz,eq⟩ := (sw _).mp h
    · exact V.laws.empty_spec _ bad
    exact apart z n (fi.1 _ hz) hn eq
  have mix : Mix V r x q d e := by intro o; rw [me,pr]; tauto
  obtain ⟨ec,_,_,_,_,hf,hh,wr,wl,we⟩ := Ly.field_mass P Q hr hd wj ctrl dis mix
  rw [eq] at wr
  exact ⟨P.field ec,tensor_grid hf hh wr wl we qa qd hm hk⟩

end
end IU11121.ProductSpace
