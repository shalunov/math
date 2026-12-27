import DGNativeTerminalBudget
import DGNativePredictEvent
namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Symbolic Branch Decoration
open Nested.DualGauge Nested.Variable
open Finset Filter MeasureTheory Set Topology
open scoped Classical ENNReal
noncomputable section
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩
variable (T : Trees) (e : Tolerances)
local notation "q" => widthAt T e
local notation "L" => Nested.DualGauge.copies T e

private theorem reflected_eval (w v : List Letter) (hw : 0 < w.length) (S : Set Paired.TapePair) :
    ((reflectedLaw w v hw : Measure Paired.TapePair) S).toReal =
      (w.length:ℝ)⁻¹ * ∑ i ∈ Finset.range w.length, if reflectedCenter w v i ∈ S then (1:ℝ) else 0 := by
  change (( (w.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range w.length,
    Measure.dirac (reflectedCenter w v i) : Measure Paired.TapePair) S).toReal = _
  rw [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : reflectedCenter w v i ∈ S <;> simp [Measure.dirac_apply, h]

theorem reflected_measure_of_protected_le (n : Nat) (j k : Row T n)
    (P : Fin (q n) → Prop) (S : Set Paired.TapePair)
    (h : ∀ i : Fin (q n), P i →
      reflectedCenter (twisted T e n j) (twisted T e n k) i.val ∉ S) :
    ((reflectedLaw (twisted T e n j) (twisted T e n k)
      (by rw [size_twisted]; exact (angleAt T e n).pos) : Measure Paired.TapePair) S).toReal
      ≤ failFraction P := by
  let w := twisted T e n j
  let v := twisted T e n k
  have hw : w.length=q n := size_twisted T e n j
  change ((reflectedLaw w v _ : Measure Paired.TapePair) S).toReal ≤ _
  rw [reflected_eval,hw]
  change (q n:ℝ)⁻¹ * (∑ i ∈ Finset.range (q n), if reflectedCenter w v i ∈ S then (1:ℝ) else 0) ≤
    (failCount P : ℝ)/(q n)
  rw [← Fin.sum_univ_eq_sum_range,div_eq_mul_inv,mul_comm (failCount P : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hE : ∑ i : Fin (q n), (if ¬ P i then (1:ℝ) else 0) = (failCount P : ℝ) := by
    rw [Finset.sum_boole]
    rfl
  rw [← hE]
  apply Finset.sum_le_sum
  intro i _
  by_cases hp : P i
  · rw [ite_eq_right (h i hp),ite_eq_right (by simpa using hp)]
  · rw [ite_eq_left hp]
    split <;> norm_num

private theorem copies_large (n : Nat) : 5≤L n :=
  Nat.le_trans (by decide) (enough_copies T e n)

private theorem copies_dyadic (n : Nat) : 5/(L n:ℝ) ≤ (1/2:ℝ)^n := by
  have hh := deep T e n
  have h0 : 0 < 2^n := Nat.pow_pos (by decide)
  have h1 : 24*2^n ≤ L n := (Nat.le_div_iff_mul_le h0).mp hh
  have h2 : 5*(2^n : Nat) ≤ L n :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) h1
  have h2' : 5*(2:ℝ)^n ≤ L n := by exact_mod_cast h2
  rw [div_pow,one_pow,div_le_div_iff₀ (by exact_mod_cast (show 0<L n by have h := copies_large T e n; omega) :
    0 < (L n:ℝ)) (by positivity)]
  simpa using h2'

private theorem p_dyadic (n : Nat) : 2/(Scale.p (n+1):ℝ) ≤ (1/2:ℝ)^n := by
  have hb := Scale.p_bound n
  have hR := many_R n
  have h0 : 2*(2^n : Nat) ≤ Scale.p (n+1) := by
    linarith [Nat.mul_le_mul_right (2^n : Nat) (by decide : 2≤128)]
  have h0' : 2*(2:ℝ)^n ≤ Scale.p (n+1) := by exact_mod_cast h0
  rw [div_pow,one_pow,div_le_div_iff₀ (by exact_mod_cast Scale.p_pos (n+1)) (by positivity)]
  simpa using h0'

private theorem dyadic_sum (lo d : Nat) :
    (∑ i ∈ Finset.range d, (1/2:ℝ)^(lo+i)) ≤ 2*(1/2:ℝ)^lo := by
  induction d generalizing lo with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    have h : (∑ i ∈ Finset.range d, (1/2:ℝ)^(lo+(i+1))) ≤ 2*(1/2:ℝ)^(lo+1) := by
      calc
        _ = ∑ i ∈ Finset.range d, (1/2:ℝ)^(lo+1+i) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          omega
        _ ≤ _ := ih (lo+1)
    rw [pow_succ] at h
    rw [Nat.add_zero]
    linarith

private theorem protection_tail (lo d : Nat) :
    (∑ i ∈ Finset.range d, 5/(L (lo+i):ℝ)) ≤ 2*(1/2:ℝ)^lo :=
  (Finset.sum_le_sum (fun i _ => copies_dyadic T e (lo+i))).trans (dyadic_sum lo d)

private theorem failFraction_finCongr {A B : Nat} (h : A=B) (P : Fin B → Prop) :
    failFraction (fun i : Fin A => P (finCongr h i)) = failFraction P := by
  subst B
  rfl

theorem finite_reflected_prediction_error (m n d D : Nat) (hH : n+2=(m+1)+d)
    (hbirth : Variable.rank T m+1 ≤ Variable.rank T (m+1))
    (g : Branch.Vector) (hp : parity g=1)
    (hg : ∀ l, n+2≤l → l<n+2+D → present T l (Variable.rank T m) g)
    (j k : Row T (n+2+D))
    (hAct : π T (hbirth.trans (rank_mono T (by omega : m+1≤n+2+D))) k =
      move T (hbirth.trans (rank_mono T (by omega : m+1≤n+2+D))) g
        (π T (hbirth.trans (rank_mono T (by omega : m+1≤n+2+D))) j)) :
    ((reflectedLaw (twisted T e (n+2+D) j) (twisted T e (n+2+D) k)
      (by rw [size_twisted]; exact (angleAt T e (n+2+D)).pos) : Measure Paired.TapePair)
      (finitePredictOk T e n (Variable.rank T m+1)
        (hbirth.trans (rank_mono T (by omega : m+1≤n+2))) g)ᶜ).toReal ≤
      4*(1/2:ℝ)^m := by
  let P := fun u : Fin (q (n+2)) => protectedInterval T e (m+1) (terminalCentral T e m) d
    (finCongr (congrArg (q) hH) u)
  have H := reflected_measure_of_protected_le T e (n+2+D) j k
    (protectedInterval T e (n+2) P D)
    (finitePredictOk T e n (Variable.rank T m+1)
      (hbirth.trans (rank_mono T (by omega : m+1≤n+2))) g)ᶜ
    (fun i hi hneg => hneg (finite_reflected_predictor_event T e m n d D hH hbirth g hp hg j k i hAct hi))
  have htail := fail_interval_fraction T e (n+2) P D (fun n _ => copies_large T e n)
  have htail' := fail_interval_fraction T e (m+1) (terminalCentral T e m) d (fun n _ => copies_large T e n)
  have hP : failFraction P = failFraction (protectedInterval T e (m+1) (terminalCentral T e m) d) :=
    failFraction_finCongr (congrArg (q) hH) _
  have hterminal := fail_terminal_fraction T e m (copies_large T e m)
  have ha := protection_tail T e (n+2) D
  have hb := protection_tail T e (m+1) d
  have hc := copies_dyadic T e m
  have he := p_dyadic m
  have hd : (1/2:ℝ)^(n+2) ≤ (1/2:ℝ)^(m+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_succ (1/2:ℝ) m] at hd hb
  rw [hP] at htail
  linarith
end
end ToralAbC.Nested.Descent.Shift.Paired.Native
