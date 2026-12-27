import IU11122QuadGrid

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

theorem four_pos (V : ZFCModel.{0}) : (0 : N V) < ((1+1)*(1+1)) :=
  times_pos (next_pos _) (next_pos _)

theorem nest_step (hd : Dyadic V d) (hf : PathRun V b f) (hp : PosRat V.toSets q) (i : N V) :
    (RatLT V.toSets q (bandRat hd hf false i) →
      RatLT V.toSets q (bandRat hd hf false (i+1))) ∧
    (RatLT V.toSets q (bandRat hd hf true (i+1)) →
      RatLT V.toSets q (bandRat hd hf true i)) := by
  obtain ⟨a,m,_,pm,rfl⟩ := read_pos hp
  unfold bandRat
  simp only [Bool.false_eq_true,ite_false,ite_true,frac_lt pm (scale_positive hd i),
    frac_lt pm (scale_positive hd (i+1))]
  let k : N V := (1+1)*(1+1)
  have pk : 0 < k := four_pos V
  have l : numerator4 hf i*k ≤ numerator4 hf (i+1) := by
    have eq : numerator4 hf i*k = quad (numerator4 hf i) := by unfold k quad; ring
    rw [eq]
    rcases num_step hf i with ⟨_,h⟩|⟨_,h⟩
    · rw [h]; exact ((plus_incr _ N.one_pos).trans (plus_incr _ N.one_pos)).le
    rw [h]
  have u : numerator4 hf (i+1)+1 ≤ (numerator4 hf i+1)*k := by
    have eq : (numerator4 hf i+1)*k = quad (numerator4 hf i)+1+1+1+1 := by unfold k quad; ring
    rw [eq]
    rcases num_step hf i with ⟨_,h⟩|⟨_,h⟩
    · rw [h]; exact (plus_incr _ N.one_pos).le
    rw [h]; exact ((plus_incr _ N.one_pos).trans
      ((plus_incr _ N.one_pos).trans (plus_incr _ N.one_pos))).le
  have eq : a * scale4 hd (i+1) = a * scale4 hd i * k := by rw [scale_step]; unfold k quad; ring
  rw [eq]
  constructor
  · intro h
    exact (times_lt h pk).trans_le (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right l pm.le)
  intro h
  apply (times_iff pk).mp
  exact h.trans_le (by rw [mul_right_comm (numerator4 hf i+1)]; exact mul_le_mul_of_nonneg_right u pm.le)

def Beyond (V : ZFCModel.{0}) (hi : Bool) (d f i q : V.obj) :=
  ∃ r, BandPoint V hi d f i r ∧ (if hi then ¬ RatLT V.toSets q r else RatLT V.toSets q r)

theorem dBeyond (V : ZFCModel.{0}) (hi : Bool) (d f i q : Nat) :
    V.D (fun s => Beyond V hi (s d) (s f) (s i) (s q)) := by
  unfold Beyond
  apply D.some
  apply D.both (dBandPoint V hi (d+1) (f+1) (i+1) 0)
  cases hi
  · exact dLt V (q+1) 0
  exact D.neg (dLt V (q+1) 0)

theorem beyond_iff (hd : Dyadic V d) (hf : PathRun V b f) (hi : Bool) (i : N V) :
    Beyond V hi d f i.val q ↔ if hi then ¬ RatLT V.toSets q (bandRat hd hf hi i)
      else RatLT V.toSets q (bandRat hd hf hi i) := by
  unfold Beyond
  simp only [band_spec hd hf hi i,exists_eq_left]

theorem nest (hd : Dyadic V d) (hf : PathRun V b f) (hp : PosRat V.toSets q)
    (hi : Bool) {i j : N V} (ij : i ≤ j) (h : Beyond V hi d f i.val q) :
    Beyond V hi d f j.val q := by
  have ind := V.induct (push i.val (push d (push f (V.env q)))) (fun z =>
    ¬ V.mem (z 0) (z 1) → Beyond V hi (z 2) (z 3) (z 0) (z 4)) (by
      apply D.imp (D.neg (D.atom V 0 1)); exact dBeyond V hi 2 3 0 4)
  have alln : ∀ n, V.mem n V.omega → ¬ V.mem n i.val → Beyond V hi d f n q := by
    apply ind
    · intro n
      have eq := le_antisymm (le_of_not_gt (show ¬ (0 : N V) < i from fun t => n (N.lt.mp t))) (N.nonneg i)
      rw [eq] at h; exact h
    intro n mn ih lt
    let m : N V := ⟨n,mn⟩
    change Beyond V hi d f (V.succ m.val) q
    rw [← next_val]
    have l : i ≤ m+1 := le_of_not_gt (fun t => lt (by
      change V.mem (V.succ m.val) i.val; rw [← next_val]; exact N.lt.mp t))
    rcases l.eq_or_lt with eq|st
    · rw [← eq]; exact h
    have le : i ≤ m := le_of_not_gt fun g => st.not_ge (step_le.mpr g)
    have z := (beyond_iff hd hf hi m).mp (ih (fun t => le.not_gt (N.lt.mpr t)))
    apply (beyond_iff hd hf hi (m+1)).mpr
    cases hi
    · exact (nest_step hd hf hp m).1 z
    exact mt (nest_step hd hf hp m).2 z
  exact alln _ j.num (fun e => ij.not_gt (N.lt.mpr e))

def Limit4 (V : ZFCModel.{0}) (ω d f y : V.obj) :=
  ∀ q, V.mem q y ↔ PosRat V.toSets q ∧ ∃ i, V.mem i ω ∧ Beyond V false d f i q

theorem dLimit4 (V : ZFCModel.{0}) (ω d f y : Nat) :
    V.D (fun z => Limit4 V (z ω) (z d) (z f) (z y)) := by
  unfold Limit4
  repeat' first | apply dBeyond | apply dRat | apply D.atom | apply D.both | apply D.iff |
    apply D.some | apply D.every

theorem limit4_spec (hd : Dyadic V d) (hf : PathRun V b f) (lim : Limit4 V V.omega d f y) :
    V.mem q y ↔ PosRat V.toSets q ∧ ∃ i : N V, RatLT V.toSets q (bandRat hd hf false i) := by
  refine (lim _).trans (and_congr_right fun _ => ?_)
  exact ⟨fun ⟨i,mi,h⟩ => ⟨⟨i,mi⟩,(beyond_iff hd hf false ⟨i,mi⟩).mp h⟩,
    fun ⟨i,h⟩ => ⟨_,i.num,(beyond_iff hd hf false i).mpr h⟩⟩

theorem band_upper (hd : Dyadic V d) (hf : PathRun V b f) (lim : Limit4 V V.omega d f y)
    (mq : V.mem q y) (i : N V) : RatLT V.toSets q (bandRat hd hf true i) := by
  obtain ⟨pq,j,h⟩ := (limit4_spec hd hf lim).mp mq
  by_contra no
  let m := max i j
  have l := (beyond_iff hd hf false m).mp
    (nest hd hf pq false (le_max_right i j) ((beyond_iff hd hf false j).mpr h))
  have k := (beyond_iff hd hf true m).mp
    (nest hd hf pq true (le_max_left i j) ((beyond_iff hd hf true i).mpr no))
  obtain ⟨a,c,_,pc,rfl⟩ := read_pos pq
  exact k ((frac_lt pc (scale_positive hd m)).mpr (((frac_lt pc (scale_positive hd m)).mp
    (show RatLT V.toSets (frac a c) (frac (numerator4 hf m) (scale4 hd m)) from l)).trans
      (times_lt (plus_incr _ N.one_pos) pc)))

end
end IU11122
