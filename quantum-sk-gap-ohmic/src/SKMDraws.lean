module
public import SKMHeatGF
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}

open Function

theorem distinct_count (n m : ℕ) :
    (Finset.univ.filter (fun t : Fin n → Fin m => Injective t)).card = m.descFactorial n := by
  let e : {t : Fin n → Fin m // Injective t} ≃ (Fin n ↪ Fin m) :=
    ⟨fun y => ⟨y.val,y.property⟩,fun y => ⟨y,y.injective⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

theorem distinct_fraction (n : ℕ) :
    Tendsto (fun m : ℕ => (m.descFactorial n : ℝ) / (m:ℝ)^n) atTop (𝓝 1) := by
  induction n with
  | zero => simp
  | succ n h =>
    have g := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop n
    have a := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub g).mul h
    rw [sub_zero,one_mul] at a
    apply a.congr'
    filter_upwards [eventually_gt_atTop n] with m hm
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hm.le,pow_succ]
    have : 0 < (m:ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hm
    field_simp

def drawAvg {n m : ℕ} (T : (Fin n → Fin m) → ℝ) := (∑ t, T t) / (m:ℝ)^n

theorem draw_error {T : (Fin n → Fin m) → ℝ} (hm : 0 < m)
    (g : ∀ t, Injective t → T t = q) (a : ∀ t, |T t - q| ≤ L) :
    |drawAvg T - q| ≤ (1 - (m.descFactorial n:ℝ)/(m:ℝ)^n)*L := by
  have p : 0 < (m:ℝ)^n := by positivity
  have v : (∑ t : Fin n → Fin m, q) = (m:ℝ)^n*q := by
    simp
  rw [drawAvg,div_sub' p.ne',← v,← sum_sub_distrib,abs_div,abs_of_pos p]
  have b : (∑ t, |T t-q|) ≤ ∑ t : Fin n → Fin m, (L - if Injective t then L else 0) := by
    refine sum_le_sum fun t _ => ?_
    by_cases u : Injective t
    · simp [u,g _ u]
    simpa [u] using a t
  rw [sum_sub_distrib,← Finset.sum_filter,sum_const,sum_const,distinct_count,
    card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow] at b
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans b) p.le).trans_eq ?_
  field_simp

theorem draw_limit {T : (m : ℕ) → (Fin n → Fin m) → ℝ}
    (g : ∀ m t, Injective t → T m t = q) (a : ∀ m t, |T m t - q| ≤ L) :
    Tendsto (fun m => drawAvg (T m)) atTop (𝓝 q) := by
  have u := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub (distinct_fraction n)).mul_const L
  rw [sub_self,zero_mul] at u
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ u
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Real.dist_eq];exact draw_error hm (g m) (a m)

-- REPORTS
end SK
end
end
#check SK.distinct_count
#print axioms SK.distinct_count
#check SK.distinct_fraction
#print axioms SK.distinct_fraction
#check SK.draw_error
#print axioms SK.draw_error
#check SK.draw_limit
#print axioms SK.draw_limit
