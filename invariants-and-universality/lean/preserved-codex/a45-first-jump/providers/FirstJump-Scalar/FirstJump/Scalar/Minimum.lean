import FirstJump.Scalar.Projection
import Mathlib.Order.PiLex

open Set
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR.Binary (num num_eq bounds)

namespace FirstJump.Scalar
noncomputable section
variable {x m r w z u : Tape} {K : Set Tape}

def Least (K : Set Tape) (w : Tape) := w ∈ K ∧ ∀ z ∈ K, toLex w ≤ toLex z

theorem val_mono (h : toLex w ≤ toLex z) : val w ≤ val z := by
  rcases h.eq_or_lt with eq | lt
  · exact (congrArg val (congrArg ofLex eq)).le
  obtain ⟨i,hi,l⟩ := lt
  change ∀ j < i, w j = z j at hi
  change w i < z i at l
  have e : num w (i+1)+1 = num z (i+1) := by
    rw [num,num,num_eq hi,tapeNat,tapeNat]
    cases a : w i <;> cases b : z i <;> simp [a,b] at l ⊢
    exact (show ¬(true < false) by decide) l |>.elim
  have t : (num w (i+1):ℝ)+1 = num z (i+1) := by exact_mod_cast e
  exact (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 2^(i+1))).mp
    ((bounds w (i+1)).2.trans (t.le.trans (bounds z (i+1)).1))

theorem strict_at_irrational (hi : Irrational (val z)) (h : toLex w < toLex z) :
    val w < val z := by
  refine lt_of_le_of_ne (val_mono h.le) (fun e => h.ne ?_)
  exact congrArg toLex (expansion_unique hi e)

theorem earlier_images (hi : Irrational (val z)) (hz : Rel r z m)
    (h : toLex w < toLex z) (hu : Rel r w u) : toLex u < toLex m := by
  have lt := ψ_strictMonoOn r (val_mem w) (val_mem z) (strict_at_irrational hi h)
  rw [Rel] at hz hu
  exact lt_of_not_ge fun ge => lt.not_ge (hz.ge.trans ((val_mono ge).trans hu.le))

theorem least_pullback (hk : Least K m) (hz : Rel r z m) (hi : Irrational (val z)) :
    Least (pullback r K) z := by
  refine ⟨⟨m,hk.1,hz⟩,?_⟩
  rintro w ⟨u,hu,hr⟩
  exact le_of_not_gt (fun h => (earlier_images hi hz h hr).not_ge (hk.2 _ hu))

theorem unique_preimage (hi : Irrational (val z)) (hz : Rel r z m) (hw : Rel r w m) :
    w = z :=
  expansion_unique hi ((ψ_bijOn r).injOn (val_mem w) (val_mem z) (Eq.trans (Eq.symm hw) hz))

theorem random_preimage_unique (hr : ActualTuringLe r x) (hm : MartinLofRelative x m) :
    ∃ z, Rel r z m ∧ MartinLofRelative x z ∧ ∀ w, Rel r w m → w = z := by
  obtain ⟨z,hz,h⟩ := random_preimage hr hm
  exact ⟨z,hz,h,fun _ => unique_preimage (random_irrational h) hz⟩

theorem random_minimum (hr : ActualTuringLe r x) (hm : MartinLofRelative x m)
    (hk : Least K m) :
    ∃ z, Least (pullback r K) z ∧ Rel r z m ∧ MartinLofRelative x z ∧
      Irrational (val z) ∧ T r z = m ∧ ∀ w, Rel r w m → w = z := by
  obtain ⟨z,hz,h,uniq⟩ := random_preimage_unique hr hm
  have hi := random_irrational h
  exact ⟨z,least_pullback hk hz hi,hz,h,hi,
    expansion_unique (random_irrational hm) (Eq.trans (T_rel r z) (Eq.symm hz)),uniq⟩

end
end FirstJump.Scalar
