import IU11122EveryPrefix

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

theorem low_tail (hd : Dyadic V d) (hf : BinaryRun V u f) (lim : BinaryLimit V d f y)
    (n : N V) (zeros : Tail V u n.val false) :
    Principal V (plusQ (digitNum hf n) (hd.width n)) y := by
  intro q
  rw [binary_spec hd hf lim]
  refine ⟨?_,fun h => ⟨n,h⟩⟩
  rintro ⟨m,h⟩
  refine lessQ_mono (hd.pos m) (hd.pos n) ?_ h
  rcases le_total m n with le|le
  · exact (nested2 hf hd le).1
  refine track_induct hf hd false true n m le ?_
  intro i ni
  have no : ¬ Dig V u i.val := fun hit => Bool.false_ne_true
    ((zeros _ i.num (fun t => ni.not_gt (N.lt.mpr t))).mp hit)
  exact ((digit_step hf i).resolve_left (fun h => no h.1)).2.le

theorem rise_after (hd : Dyadic V d) (hf : BinaryRun V u f) (lim : BinaryLimit V d f y)
    {n m : N V} (le : n ≤ m) (hit : Dig V u m.val) :
    V.mem (plusQ (digitNum hf n) (hd.width n)) y := by
  apply (binary_spec hd hf lim).mpr
  refine ⟨m+1,(lessQ_pp (hd.pos n) (hd.pos (m+1))).mpr ?_⟩
  have lo := (nested2 hf hd le).1
  have eq := ((digit_step hf m).resolve_right (fun h => h.1 hit)).2
  rw [hd.step,eq,mul_add,add_mul,add_mul,one_mul]
  exact (add_le_add lo lo).trans_lt (plus_incr _ (hd.pos n))

theorem low_end (hd : Dyadic V d) (hf : BinaryRun V u f) (lim : BinaryLimit V d f y)
    (n : N V) :
    ¬ V.mem (plusQ (digitNum hf n) (hd.width n)) y ↔ Tail V u n.val false := by
  constructor
  · intro no i mi ni
    let m : N V := ⟨i,mi⟩
    have le : n ≤ m := le_of_not_gt fun l => ni (N.lt.mp l)
    exact iff_of_false (fun h => no (rise_after hd hf lim le h)) Bool.false_ne_true
  intro z h
  have l := (lessQ_pp (hd.pos n) (hd.pos n)).mp ((low_tail hd hf lim n z _).mp h)
  exact l.false

theorem prefix_ray (hd : Dyadic V d) (hf : BinaryRun V u f) (lim : BinaryLimit V d f y)
    (n a : N V) :
    V.mem (plusQ a (hd.width n)) y ↔
      a < digitNum hf n ∨ (a = digitNum hf n ∧ ¬ Tail V u n.val false) := by
  rcases lt_trichotomy a (digitNum hf n) with l|eq|l
  · exact iff_of_true ((binary_spec hd hf lim).mpr
      ⟨n,(lessQ_pp (hd.pos n) (hd.pos n)).mpr (times_lt l (hd.pos n))⟩) (.inl l)
  · subst a
    rw [lt_self_iff_false,false_or,and_iff_right rfl,← low_end hd hf lim n,not_not]
  apply iff_of_false
  · intro m
    have h := binary_upper hd hf lim m n
    exact ((times_iff (hd.pos n)).mp ((lessQ_pp (hd.pos n) (hd.pos n)).mp h)).not_ge (step_le.mpr l)
  exact fun h => h.elim l.not_gt (fun e => l.ne e.1.symm)

theorem low_canonical (hd : Dyadic V d) (hf : BinaryRun V u f) (lim : BinaryLimit V d f y)
    (n : N V) :
    Principal V (plusQ (digitNum hf n) (hd.width n)) y ↔ Tail V u n.val false := by
  refine ⟨fun h => (low_end hd hf lim n).mp ?_,low_tail hd hf lim n⟩
  exact fun m => ((lessQ_pp (hd.pos n) (hd.pos n)).mp ((h _).mp m)).false

end
end IU11122
