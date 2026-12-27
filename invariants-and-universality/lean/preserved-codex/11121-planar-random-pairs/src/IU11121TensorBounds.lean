import IU11121TensorGrid
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

theorem unit_grid (cx : Cut V.toSets x) (one : UnitOne V.toSets x) (hm : 0 < M) :
    idx V x M < M ∧ M ≤ idx V x M + 1 := by
  have val (n : N V) (hn : 0 < n) : V.mem (frac n M) x ↔ n < M := by
    rw [one,and_iff_right (positive hn hm)]
    change RatLT V.toSets (frac n M) (frac 1 1) ↔ _
    rw [frac_lt hm N.one_pos,mul_one,one_mul]
  refine ⟨?_,le_of_not_gt (fun h => over_grid cx hm ((val _ (next_pos _)).mpr h))⟩
  rcases below_grid cx hm with z|hz
  · rwa [z]
  exact (val _ (frac_pos_left (cx.2.1 _ hz).1)).mp hz

theorem parallel_bound {J T : N V} (hm : 0 < M) (im : A ≤ M) (comp : M ≤ C+D+2+1)
    (lo : A*D ≤ T+1) (sum : E+T ≤ J+1)
    (up : J ≤ (A+1)*M) (scale : B*M ≤ E+1) :
    B*M ≤ A*C+7*M := by
  have le := mul_le_mul_of_nonneg_left comp (N.nonneg A)
  have om := ge_one hm
  rw [show A*(C+D+2+1) = A*C + A*D + A + A + A by ring] at le
  rw [add_mul,one_mul] at up
  rw [show (7:N V)*M = M+M+M+M+M+M+M by ring]
  grind only

variable {b' c' f' g' : V.obj}
variable (P : Data V j x b c f g) (Q : Data V i y b' c' f' g')
    (Lx : Lens V j x i y h p) (Ly : Lens V j x i y l q)
    (apart : ApartAxes V i h l)
include P Q Lx Ly apart

theorem axis_upper (ha : V.mem a b') (hd : V.mem d b') (he : V.mem e b)
    (me : Parallel V x p q a d e) (hm : 0 < M) :
    cost V g e M * M ≤ cost V g' a M * cost V g' d M + 7*M := by
  obtain ⟨r,pr⟩ := project_event (V := V) Lx.mp a
  obtain ⟨hr,er⟩ := Lx.law P Q ha pr
  obtain ⟨t,dt⟩ := difference V.laws r e
  obtain ⟨s,ds⟩ := difference V.laws y d
  have hs := Q.diff Q.alg.2.1.2.1 hd ds
  have read : Parallel V x p q a s t := by
    intro o
    rw [dt,pr,me,ds]
    exact ⟨fun m => ⟨m.1.1,m.1.2,(Ly.mp.2 _ m.1.1).1,fun v => m.2 ⟨m.1.1,m.1.2,v⟩⟩,
      fun m => ⟨⟨m.1,m.2.1⟩,fun h => m.2.2.2 h.2.2⟩⟩
  have lo := axis_grid P Q Lx Ly apart ha hs (P.diff hr he dt) read hm
  have sum := (P.partition_cost hr he (fun o ho => (pr o).mpr
    ⟨((me o).mp ho).1,((me o).mp ho).2.1⟩) dt (times_pos hm hm)).1
  have full := unit_grid (Q.cut Q.alg.2.1.2.1) Q.full hm
  have bnd := (Q.cm ha Q.alg.2.1.2.1 (Q.sub ha) hm).trans full.1.le
  have comp := (Q.partition_cost Q.alg.2.1.2.1 hd (Q.sub hd) ds hm).2
  unfold cost at *
  rw [er] at sum
  exact parallel_bound hm bnd (full.2.trans (add_le_add_left comp 1)) lo sum
    (rescale (Q.cut ha) hm hm).2 (rescale (P.cut he) hm hm).1

end
end IU11121.ProductSpace
