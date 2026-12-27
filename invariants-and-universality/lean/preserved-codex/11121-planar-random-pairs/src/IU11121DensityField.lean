import IU11121ViewLaw
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable (P : Data V j x b c f g)
include P

theorem Data.above_zero (ha : Positive V.toSets b g a) :
    ∃ A B : N V, 0 < A ∧ 0 < B ∧ V.mem (frac A B) (V.app g a) := by
  obtain ⟨q,hq⟩ := inhabited_of_ne (V := V) ha.2
  obtain ⟨l,m,hl,hm,rfl⟩ := read_pos ((P.cut ha.1).2.1 _ hq).1
  exact ⟨l,m,hl,hm,hq⟩

theorem Data.approx_field (ha : V.mem a b) (hq : V.mem q (V.app g a)) (hm : 0 < M) :
    ∃ d t, V.mem d c ∧ V.mem q (V.app g d) ∧ Diff V.toSets d a t ∧
      cost V g t M ≤ (1+1)+1 := by
  obtain ⟨s,op,asub,le⟩ := P.open_bound ha hm
  have hs := P.open_event op
  obtain ⟨e,de⟩ := difference V.laws s a
  have he := P.diff hs ha de
  have bound : cost V g e M ≤ (1+1)+1 := by
    have k := (P.partition_cost hs ha asub de hm).1
    grind only
  obtain ⟨l,ml,il,ul⟩ := op
  have cov : Covers V c a l := ⟨ml,il,fun r h => (ul _).mp (asub _ h)⟩
  obtain ⟨n,hn,m⟩ := under P.led (P.ext.2 _ ha) cov hq
  have hd := (ml.2 _ hn).1
  obtain ⟨t,dt⟩ := difference V.laws (V.app l n) a
  refine ⟨_,t,hd,by rwa [P.same hd],dt,(P.cm (P.diff (P.field hd) ha dt) he ?_ hm).trans bound⟩
  intro z hz
  obtain ⟨h,k⟩ := (dt _).mp hz
  exact (de _).mpr ⟨(ul _).mpr ⟨n,hn,h⟩,k⟩

theorem Data.cover_cost (ha : V.mem a b) (hd : V.mem d b) (ht : V.mem t b)
    (cover : ∀ z, V.mem z t → V.mem z a ∨ V.mem z d) (hm : 0 < M) :
    cost V g t M ≤ cost V g a M + cost V g d M + allowance V :=
  (le_add_of_nonneg_right (N.nonneg _)).trans (P.submod ha hd ht (event_empty P.alg) cover
    (fun _ h => (V.laws.empty_spec _ h).elim) (fun _ h => (V.laws.empty_spec _ h).elim) hm)

def loss (V : ZFCModel.{0}) : N V := ((1+1)+1)+((1+1)+1)+allowance V+allowance V

theorem Data.tiny_mix (ha : V.mem a b) (hd : V.mem d b) (ht : V.mem t b)
    (hs : V.mem s b) (nil : V.app g s = V.empty)
    (lo : cost V g a M ≤ (1+1)+1) (hi : cost V g d M ≤ (1+1)+1)
    (cover : ∀ z, V.mem z t → (V.mem z a ∨ V.mem z d) ∨ V.mem z s) (hm : 0 < M) :
    cost V g t M ≤ loss V := by
  obtain ⟨w,hw,un⟩ := event_cup P.alg ha hd
  have l := P.cover_cost hw hs ht (fun z h => (cover z h).imp_left (un z).mpr) hm
  have r := P.union_bound ha hd un hm
  have zero : cost V g s M = 0 := by
    have cut := P.cut hs
    unfold cost
    rw [nil] at cut ⊢
    exact idx_zero V hm cut
  unfold loss
  grind only

omit P in
theorem tensor_high {G H : N V} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (hf : 0 < F) (hh : 0 < H) (wa : Weight E F x) (wd : Weight G H y)
    (wt : Weight (E*G) (F*H) t) (qa : V.mem (frac A B) x) (qd : V.mem (frac C D) y)
    (K : N V) : K+1 ≤ idx V t (B*D*(K+1)) := by
  have l : F < E*B := by
    have b := (frac_lt hb hf).mp ((wa _).mp qa).2
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right (ge_one ha) hf.le) b
  have r : H < G*D := by
    have b := (frac_lt hd hh).mp ((wd _).mp qd).2
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right (ge_one hc) hh.le) b
  have lt : F*H < E*G*(B*D) := by
    rw [show E*G*(B*D) = E*B*(G*D) by ring]
    exact (times_lt l hh).trans (by rw [mul_comm, mul_comm (E*B)]; exact times_lt r (hf.trans l))
  have hm := times_pos (times_pos hb hd) (next_pos K)
  apply below_max (weight_cut (times_pos hf hh) wt) hm
  apply (wt _).mpr
  refine ⟨positive (next_pos K) hm,(frac_lt hm (times_pos hf hh)).mpr ?_⟩
  rw [mul_comm (K+1),← mul_assoc]
  exact times_lt lt (next_pos K)

end
end IU11121.ProductSpace
