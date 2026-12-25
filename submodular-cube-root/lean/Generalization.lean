import CubeRootTargets
import Solution.Headline

/-!
Sections 9–11. Transfer the uniform generalization theorem to a learner
that emits a list of weighted atoms. The fit is used only on samples of
positive probability, so a label representation on the support suffices.
-/
noncomputable section
open scoped Classical
open Finset
namespace CubeRoot

variable {K : Type} {n : ℕ} {M : Model K} {F : Fitter K}

/-- The semantic part of the fitting contract, independent of machine costs. -/
def FitsSamples (M : Model K) (F : Fitter K) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f : X n → ℝ, Target f → ∀ S : Rows K n,
    (∀ r ∈ S, M.value r.2 = f r.1) →
      let out := F n S
      (∀ r ∈ out, 0 ≤ M.value r.2) ∧
      ∀ r ∈ S, f r.1 ≤ evalCover M out r.1 ∧
        evalCover M out r.1 ≤ 81 * (k n : ℝ) * f r.1

/-- Gather repeated masks only for the analysis. -/
def rowWeights (M : Model K) (out : Rows K n) (E : X n) : ℝ :=
  (out.map fun r => if r.1 = E then M.value r.2 else 0).sum

lemma rowWeights_nonneg {out : Rows K n} (ho : ∀ r ∈ out, 0 ≤ M.value r.2) (E : X n) :
    0 ≤ rowWeights M out E := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  split
  · exact ho r hr
  · exact le_rfl

theorem evalCover_eq (out : Rows K n) (A : X n) :
    evalCover M out A = Cube.coverage (rowWeights M out) A := by
  induction out with
  | nil => simp [evalCover, Cube.coverage, rowWeights]
  | cons r out ih =>
    have first : (if Disjoint A r.1 then 0 else M.value r.2) =
        ∑ E : X n, (if r.1 = E then M.value r.2 else 0) * Cube.hit E A := by
      rw [sum_eq_single r.1]
      · simp [Cube.hit, disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      · intro E _ h
        simp [Ne.symm h]
      · simp
    change (if Disjoint A r.1 then 0 else M.value r.2) + evalCover M out A = _
    rw [first, ih]
    simp only [Cube.coverage, rowWeights, List.map_cons, List.sum_cons, add_mul, sum_add_distrib]

private def statLaw (D : Law n) : Cube.Stat.Law (X n) := ⟨D.mass, D.nonneg, D.total⟩

private theorem complement (D : Law n) (P : X n → Prop) :
    1 - prob D P = (statLaw D).mass (Cube.Stat.event fun A => ¬ P A) := by
  unfold Cube.Stat.Law.mass Cube.Stat.Law.mean prob
  rw [← D.total, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : P A <;> simp [statLaw, Cube.Stat.event, h]

private theorem supported_fit {D : Law n} {f : X n → ℝ} {y : X n → K}
    (hF : FitsSamples M F) (hn : 1 ≤ n) (hf : Target f) (hy : Labels M D f y)
    {m : ℕ} {s : Fin m → X n} (hs : 0 < ((statLaw D).iid m).p s) :
    Cube.Stat.fits f (k n) s (rowWeights M (F n (labeled y s))) := by
  have labels : ∀ r ∈ labeled y s, M.value r.2 = f r.1 := by
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact hy (s i) (Cube.Stat.Law.factor_pos (ν := fun _ : Fin m => statLaw D) hs i)
  obtain ⟨hpos, hfit⟩ := hF n hn f hf (labeled y s) labels
  refine ⟨rowWeights_nonneg hpos, fun i => ?_⟩
  rw [← evalCover_eq]
  exact hfit (s i, y (s i)) (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- The displayed threshold, including the least odd clock count and both ceilings. -/
theorem sampleOrder : SampleOrder := by
  refine ⟨3000000000, by norm_num, ?_⟩
  intro n hn ε η he hu
  exact Cube.Stat.sample_order hn he.1 he.2 hu.1 hu.2

/-- The fitting rule does not see the distribution, target, or off-sample values.
The fresh test probability is evaluated under the same arbitrary law as the
independent training draws. -/
theorem generalization (hF : FitsSamples M F) :
    ∀ n : ℕ, 1 ≤ n → ∀ f : X n → ℝ, Target f →
    ∀ D : Law n, ∀ y : X n → K, Labels M D f y →
    ∀ ε η : ℝ, ε ∈ Set.Ioo (0 : ℝ) 1 → η ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ m : ℕ, samples n ε η ≤ m →
      1 - η ≤ iidProb D m (fun s =>
        let h := evalCover M (F n (labeled y s))
        let g := fun A => h A / (99 * (k n : ℝ))
        1 - ε ≤ prob D (fun A => g A ≤ f A ∧ f A ≤ 121 * (k n : ℝ) * g A)) := by
  intro n hn f hf D y hy ε η he hu m hm
  let μ := statLaw D
  let c : ℝ := k n
  have hf' : Cube.Target f := ⟨hf.1, fun h => hf.2.1 h, hf.2.2⟩
  have hn' : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have hc : 0 < c := by
    have h0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
    exact (Real.rpow_pos_of_pos h0 ((1 : ℝ)/3)).trans_le (Nat.le_ceil _)
  have hm' : Cube.Stat.samples (Fintype.card (Fin n)) ε η (Cube.Stat.repetitions ε) ≤ (m : ℝ) := by
    rw [Fintype.card_fin]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hb := Cube.Stat.uniform_generalization hf' hn' μ he.1 he.2 hu.1 hu.2
    (Cube.Stat.repetitions_spec ε).2.1 hm' hc
  refine (sub_le_sub_left hb 1).trans ?_
  conv_lhs => lhs; rw [← (μ.iid m).const 1]
  rw [← Cube.Stat.Law.sub]
  let g := fun (s : Fin m → X n) (A : X n) => evalCover M (F n (labeled y s)) A / (99 * c)
  let good := fun s A => g s A ≤ f A ∧ f A ≤ 121 * c * g s A
  apply (μ.iid m).mono_pos (f := fun s => Cube.Stat.bit (1 - ε ≤ prob D (good s)))
  intro s hs
  by_cases bad : ∃ w, Cube.Stat.fits f c s w ∧
      ε < μ.mass (Cube.Stat.outside f (Cube.Stat.predict w c) c)
  · rw [Cube.Stat.yes bad, sub_self]
    exact Cube.Stat.bit_nn _
  rw [Cube.Stat.no bad, sub_zero]
  apply (Cube.Stat.yes _).ge
  by_contra! err
  refine bad ⟨_, supported_fit hF hn hf hy hs, ?_⟩
  have hmiss : ε < 1 - prob D (good s) := by linarith
  rw [complement] at hmiss
  simpa only [μ, good, g, Cube.Stat.predict, Cube.Stat.outside, evalCover_eq] using hmiss

theorem learn_of_polyFit (hF : PolyFit M F 81) : Learn M := by
  refine ⟨F, hF, generalization ?_⟩
  obtain ⟨P, C, d, h⟩ := hF
  exact fun n hn f hf S hS => (h n hn f hf S hS).2

theorem theorem2_of_polyFit {F : Fitter ℝ} {G : Fitter ℚ}
    (hr : PolyFit exactReal F 81) (hq : PolyFit rationalBits G 81) : theorem2 :=
  ⟨sampleOrder, learn_of_polyFit hr, learn_of_polyFit hq⟩

end CubeRoot
