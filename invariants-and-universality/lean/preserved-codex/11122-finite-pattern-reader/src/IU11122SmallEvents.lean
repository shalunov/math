import IU11122FactorMeasure
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

def Small (V : ZFCModel.{0}) (μ a m : V.obj) : Prop :=
  ¬ V.mem (V.ordered V.one m) (V.app μ a)

theorem small_lower (pr : Probability V.toSets x b μ) (ma : V.mem a b) (md : V.mem d b)
    (s : V.sub a d) (h : Small V μ d n) : Small V μ a n :=
  fun h' => h (measure_mono pr ma md s _ h')

theorem double_pos (hm : 0 < M) : 0 < M+M := add_pos hm hm

theorem small_grid (pr : Probability V.toSets x b μ) (ma : V.mem a b)
    (hm : 0 < M) (h : Small V μ a M.val) : idx V (V.app μ a) M = 0 := by
  symm
  apply grid_eq (pr.2.2.1 _ ma) hm
  exact ⟨V.laws.infinity.1.1,.inl rfl,h⟩

theorem small_half (pr : Probability V.toSets x b μ) (ma : V.mem a b)
    (hm : 0 < M) (h : Small V μ a (M+M).val) : Small V μ a M.val := by
  intro k
  exact h ((pr.2.2.1 _ ma).2.2 _ _ (positive N.one_pos (double_pos hm)) k
    ((frac_lt (A := 1) (C := 1) (double_pos hm) hm).mpr (by simpa using plus_incr M hm)))

theorem small_cup (pr : Probability V.toSets x b μ) (ma : V.mem a b) (md : V.mem d b)
    (un : UnionOf V.toSets a d t) (hm : 0 < M)
    (sa : Small V μ a (M+M).val) (sd : Small V μ d (M+M).val) :
    Small V μ t M.val := by
  obtain ⟨v,dv⟩ := difference V.laws d a
  have mv := pr.1.2.2.1 _ _ _ md ma dv
  have sv := small_lower pr mv md (fun i h => ((dv i).mp h).1) sd
  have dis : Disjoint V.toSets a v := fun i h l => ((dv i).mp l).2 h
  have join : UnionOf V.toSets a v t := by
    intro i
    rw [un i,dv i]
    tauto
  rcases pr.2.2.2.2.2.1 _ _ _ ma mv dis join with ⟨_,eq⟩|⟨_,eq⟩|⟨_,_,_,spec⟩
  · unfold Small
    rw [← eq]
    exact small_half pr mv hm sv
  · unfold Small
    rw [← eq]
    exact small_half pr ma hm sa
  intro h
  have l := witness_bound (pr.2.2.1 _ ma) (pr.2.2.1 _ mv) (double_pos hm) hm
    (A := 1) ((spec _).mp h).2
  rw [small_grid pr ma (double_pos hm) sa,small_grid pr mv (double_pos hm) sv] at l
  exact l.ne (by ring)

theorem small_remainder (pr : Probability V.toSets x b μ)
    (mf : V.Map f V.omega b) (inc : Inc V.toSets f) (un : UnionSeq V.toSets f a)
    (hm : 0 < M) :
    ∃ n t, V.mem n V.omega ∧ V.mem t b ∧ Diff V.toSets a (V.app f n) t ∧ Small V μ t M.val := by
  have ma := pr.1.2.2.2 _ _ mf un
  have cut := pr.2.2.1
  let K : N V := 1+1+1
  have kp : 0 < K := next_pos _
  have hp := times_pos hm kp
  have reach : ∃ n, V.mem n V.omega ∧
      idx V (V.app μ a) (M*K) ≤ idx V (V.app μ (V.app f n)) (M*K) := by
    rcases below_grid (cut _ ma) hp with e|h
    · exact ⟨_,V.laws.infinity.1.1,by rw [e]; exact N.nonneg _⟩
    obtain ⟨n,hn,m⟩ := (pr.2.2.2.2.2.2 _ _ mf inc un _).mp h
    exact ⟨n,hn,below_max (cut _ (mf.2 _ hn).1) hp m⟩
  obtain ⟨n,hn,l⟩ := reach
  obtain ⟨t,dt⟩ := difference V.laws a (V.app f n)
  have mn := (mf.2 _ hn).1
  have mt := pr.1.2.2.1 _ _ _ ma mn dt
  have dis : Disjoint V.toSets (V.app f n) t := fun i h z => ((dt i).mp z).2 h
  have ju : UnionOf V.toSets (V.app f n) t a := by
    intro i
    rw [dt i]
    have : V.mem i (V.app f n) → V.mem i a := fun h => (un i).mpr ⟨n,hn,h⟩
    tauto
  have ad := pr.2.2.2.2.2.1 _ _ _ mn mt dis ju
  have bound : idx V (V.app μ t) (M*K) ≤ 1 := by
    apply le_of_not_gt
    intro h
    exact (plus_strict h _).not_ge ((sum_grid (cut _ mn) (cut _ mt) (cut _ ma) ad hp).1.trans
      (add_le_add_left l _))
  refine ⟨n,t,hn,mt,dt,?_⟩
  intro h
  have r := fraction_bound (cut _ mt) hm hp (A := 1) h
  rw [one_mul] at r
  have k := (mul_comm K M).le.trans r
  have lt : idx V (V.app μ t) (M*K)+1 < K :=
    (add_le_add_left bound 1).trans_lt (plus_incr _ N.one_pos)
  exact (times_lt lt hm).not_ge k

end
end IU11122
