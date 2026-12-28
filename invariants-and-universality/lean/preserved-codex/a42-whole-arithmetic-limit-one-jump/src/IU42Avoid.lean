/-
Unconditional avoidance of the deterministic centers. The conull set
proved here will subsequently be intersected with the positive-measure
concentration event. No conditioning on that event is used.
-/
import IU42Probability

open IUA11.Game MeasureTheory Set Filter
open InvariantsUniversality.JPCube
set_option autoImplicit false
noncomputable section
namespace IUA42.IntervalGame

theorem measurable_flip (b : Tape) : Measurable (flipBy b) :=
  Measurable.of_eval fun i =>
    (measurable_of_countable fun v => Bool.xor v (b i)).comp (measurable_pi_apply i)

theorem fair_flip (b : Tape) : fairHaar.map (flipBy b) = fairHaar := by
  let f := fun i a => Bool.xor a (b i)
  change (Measure.infinitePi (fun _ : ℕ => fairBit9416)).map (fun x i => f i (x i)) = _
  rw [Measure.infinitePi_map_pi _ (f := f) (fun _ => measurable_of_countable _)]
  have h (i : ℕ) : fairBit9416.map (f i) = fairBit9416 := fairBit9416_xor _
  simp_rw [h]
  rfl

def forbidden (s : Strategy) (a : Tape) (n c : ℕ) : Set Tape :=
  {r | Hits (selection (against s (join a r)) n) (3 * width n) c}

theorem forbidden_meas (s : Strategy) (a : Tape) (n c : ℕ) :
    MeasurableSet (forbidden s a n c) :=
  mArg (selection_meas s a n) fun I => Hits I (3 * width n) c

theorem forbidden_mass {s : Strategy} {a : Tape}
    (hg : ∀ r, Legal (against s (join a r))) (n c : ℕ) :
    fairHaar.real (forbidden s a n c) ≤ (1/2 : ℝ)^n := by
  let D := forbidden s a n c
  let E := fun w : Word n => flipBy (mask w) ⁻¹' D
  have hm : MeasurableSet D := forbidden_meas _ _ _ _
  have hsum := Prob.sum_disjoint (A := E) fairHaar
    (fun w => hm.preimage (measurable_flip (mask w)))
    (fun v w r hv hw => disjoint_flips s a r (hg r) hv hw)
  have he (w : Word n) : fairHaar.real (E w) = fairHaar.real D := by
    rw [measureReal_def,measureReal_def]
    unfold E
    rw [← Measure.map_apply (measurable_flip _) hm,fair_flip]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have hcard : Fintype.card (Word n) = 2^n := by simp [Word]
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat,mul_comm] at hsum
  rw [div_pow,one_pow]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr hsum

def badRound (s : Strategy) (a : Tape) (c : SeqNat) (n : ℕ) :=
  ⋃ m ∈ Finset.range (n+1), forbidden s a n (c m)

theorem bad_mass {s : Strategy} {a : Tape}
    (hg : ∀ r, Legal (against s (join a r))) (c : SeqNat) (n : ℕ) :
    fairHaar.real (badRound s a c n) ≤ ((n:ℝ)+1)*(1/2:ℝ)^n := by
  have h₁ := measureReal_biUnion_finset_le (μ := fairHaar)
    (Finset.range (n+1)) (fun m => forbidden s a n (c m))
  refine le_trans h₁ (le_trans (Finset.sum_le_sum (fun m _ => forbidden_mass hg n (c m))) ?_)
  simp

theorem avoid_all {s : Strategy} {a : Tape}
    (hg : ∀ r, Legal (against s (join a r))) (c : SeqNat) :
    ∀ᵐ r ∂fairHaar, Late fun n => ∀ m ≤ n,
      ¬ Hits (selection (against s (join a r)) n) (3 * width n) (c m) := by
  have hg1 : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have hsum : Summable fun n : ℕ => ((n:ℝ)+1)*(1/2 : ℝ)^n := by
    simpa only [add_mul,one_mul,pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hg1).add
        (summable_geometric_of_norm_lt_one hg1)
  have hs : Summable fun n => fairHaar.real (badRound s a c n) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (bad_mass hg c) hsum
  filter_upwards [Prob.avoid hs] with r hr
  exact hr.mono fun n hn m hm h =>
    hn (Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm),h⟩⟩)

theorem safe_of_close {h : Tape → SeqNat} {z : Play} {v : Tape} {c : SeqNat}
    (hd : BoundedDiff h) (he : Same (result z) v)
    (hc : Late fun m => Near (width m) (h v m) (c m))
    (ha : Late fun n => ∀ m ≤ n, ¬ Hits (selection z n) (3 * width n) (c m)) :
    Safe h z := by
  obtain ⟨K,hK⟩ := hd he
  obtain ⟨N,hN⟩ := ha
  refine (hc.and ((Late.above K).and (Late.above N))).mono ?_
  intro m hm n hn hit
  obtain ⟨t,ht,⟨hl,hr⟩⟩ := hit
  have hm1 := hm.1
  have hm2 := (hK m).mono (width_large hm.2.1)
  have hw := width_mono hn
  apply hN n (le_trans hm.2.2 hn) m hn
  refine ⟨t,ht,?_⟩
  unfold Near at *
  omega

end IUA42.IntervalGame
