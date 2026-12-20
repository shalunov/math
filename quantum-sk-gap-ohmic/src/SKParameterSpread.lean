module
public import SKScoreSpread

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {x y d : ℝ}

def normalizedSpread (n : ℕ) (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (k : ℕ) :=
  spread (combinedLaw n) (livePaths Γ β γ X a) (actualSource β k) / powerScale n k γ

theorem scale_spread {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q]
    (μ : Measure Q) (ν : Q → Measure P) (f : Q → P → ℝ) (c : ℝ) :
    spread μ ν (fun z p => c * f z p) = |c| * spread μ ν f := by
  unfold spread
  simp only [integral_const_mul,← mul_sub,abs_mul]

theorem parameter_spread (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ≤ 1/2) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) (k : ℕ)
    (p : x ∈ Set.Icc (1:ℝ) 2) (u : x+d ∈ Set.Icc (1:ℝ) 2) (v : x-d ∈ Set.Icc (1:ℝ) 2)
    (hd : 0 < d) :
    normalizedSpread n Γ β γ X (Function.update a k x) k ≤
      2 * meanBill n Γ β γ X a k d x / (d * powerScale n k γ ^ 2) := by
  let M := variedMean n Γ β γ X a k
  let b := Function.update a k x
  let c := d * powerScale n k γ
  let V := fun (z : Combined n) p => c * actualSource β k z p
  let ν := livePaths (n:=n) Γ β γ X b
  have hb' := vary_box ha k p
  have j (z : Combined n) : Tame (V z) := tame_mul (tame_const _) (source_tame β _)
  have m : Measurable (Function.uncurry V) := measurable_const.mul (actual_meas β k n)
  have w := expected_envelope hg hb hn h ha X k p u v
  have t := spread_bound (ν:=ν) (g:=V) (b:=M (x+d)-M x)
    ((live_ae hg hb hn γ hb' X).mono fun _ q => q.1) j
    (live_observable hg hb hn γ hb' X m) (fun t => live_observable hg hb hn γ hb' X
      (f:=fun z y => |V z y-t|) (m.sub measurable_const).abs) w.1 (by
        filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=disorder n)).ae (common_average hn).1]
          with z r
        exact local_power_cost hg hb hn h ha X k p u v z.1 r)
  have q := t.2.2.trans (mul_le_mul_of_nonneg_left w.2 (by norm_num : (0:ℝ) ≤ 2))
  have s : 0 < powerScale n k γ := by unfold powerScale;positivity
  unfold V at q
  rw [scale_spread,abs_of_pos (mul_pos hd s)] at q
  unfold normalizedSpread
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) q
  unfold ν b
  field_simp

-- REPORTS
end SK
end
end
#check SK.scale_spread
#print axioms SK.scale_spread
#check SK.parameter_spread
#print axioms SK.parameter_spread
