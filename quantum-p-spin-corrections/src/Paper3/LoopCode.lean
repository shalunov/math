module

public import Paper3.QuantumSector
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist

attribute [local instance] PiCountable.metricSpace

def ranked (x : Fin n → ℝ) := x ∘ Tuple.sort x

theorem ranked_meas (n : ℕ) : Measurable (ranked (n:=n)) := by
  let Y (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) := x ∘ σ
  have hm (σ) : MeasurableSet {x | Monotone (Y σ x)} := by
    rw [show {x | Monotone (Y σ x)} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x | x (σ i) ≤ x (σ j)} by
        ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact ⟨fun h _ _ hij => h hij,
          fun h _ _ hij => h _ _ hij⟩]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
      fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  intro S hS
  rw [show ranked ⁻¹' S = ⋃ σ, {x | Monotone (Y σ x)} ∩ (Y σ ⁻¹' S) by
    ext x
    constructor
    · exact fun h => Set.mem_iUnion.mpr ⟨Tuple.sort x,Tuple.monotone_sort x,h⟩
    intro h
    obtain ⟨σ,hs,hx⟩ := Set.mem_iUnion.mp h
    change ranked x ∈ S
    rw [ranked,← Tuple.comp_sort_eq_comp_iff_monotone.mpr
      (show Monotone (x ∘ σ) from hs)]
    exact hx]
  exact MeasurableSet.iUnion fun σ => (hm σ).inter
    (hS.preimage (show Measurable (Y σ) from measurable_pi_lambda _ fun _ => measurable_pi_apply _))

def clocks (k : ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  if hi : i < 2*k then ranked (fun j : Fin (2*k) => x j) ⟨i,hi⟩ else 0

def code (ω : Loop) : ℕ → ℝ
  | 0 => if ω.1 then 1 else 0
  | 1 => ω.2.1
  | i+2 => clocks ω.2.1 ω.2.2 i

theorem code_meas : Measurable code := by
  apply measurable_pi_lambda
  rintro (_|(_|i))
  · exact (measurable_of_countable (fun b : Bool => if b then (1:ℝ) else 0)).comp measurable_fst
  · exact (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp measurable_snd.fst
  have hh : Measurable (fun z : (ℕ → ℝ) × ℕ => clocks z.2 z.1 i) := by
    apply measurable_from_prod_countable_left
    intro k
    by_cases hi : i < 2*k
    · simp only [clocks,dif_pos hi]
      exact (measurable_pi_apply (⟨i,hi⟩ : Fin (2*k))).comp ((ranked_meas (2*k)).comp
        (show Measurable (fun x : ℕ → ℝ => fun j : Fin (2*k) => x j) from
          measurable_pi_lambda _ fun j => measurable_pi_apply j.val))
    simp only [clocks,dif_neg hi]
    exact measurable_const
  exact hh.comp (measurable_snd.snd.prodMk measurable_snd.fst)

theorem code_perm (k : ℕ) (b : Bool) (x : Fin (2*k) → ℝ) (σ : Equiv.Perm (Fin (2*k))) :
    code (encode k b (x ∘ σ)) = code (encode k b x) := by
  funext i
  match i with
  | 0 | 1 => rfl
  | i+2 =>
    simp only [code,encode,clocks,Fin.isLt,dif_pos,Fin.eta,ranked]
    split
    · exact congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f:=x) (σ:=σ)) _
    rfl

def reflect (w : Loop) : Loop := (!w.1,w.2)
theorem sign_distance (w z : Loop) :
    dist (code (reflect w)) (code (reflect z)) = dist (code w) (code z) := by
  rw [PiCountable.dist_eq_tsum,PiCountable.dist_eq_tsum]
  apply tsum_congr
  intro i
  match i with
  | 0 => cases hw : w.1 <;> cases hz : z.1 <;> norm_num [code,reflect,hw,hz,Real.dist_eq]
  | 1 | _+2 => rfl

theorem distance_bound (w z : Loop) : dist (code w) (code z) ≤ 2 := by
  rw [dist_edist]
  exact (ENNReal.toReal_mono (by norm_num) PiCountable.edist_le_two).trans_eq (by norm_num)

theorem quantum_loops {β Γ : ℝ} (hβ : 0 < β) (hΓ : 0 ≤ Γ) (h : rem β < free β Γ) :
    ∃ b, Shrinks b ∧ ∀ᶠ p in atTop,
      Kept β Γ p (fun n => (blBall (bare β Γ) code (b p) n)ᶜ) ∧
      Tendsto (fun n => (bareN n β Γ).real (blBall (bare β Γ) code (b p) n) /
        (Real.cosh (β*Γ))^n) atTop (𝓝 1) :=
  quantum_sector hβ hΓ h code_meas
end Paper3.Cut
