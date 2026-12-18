module

public import Paper3.Shrinking
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {β Γ s b : ℝ}
open scoped ENNReal

theorem static_mass (hn : 0 < n) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (hb : 0 < b) :
    1 ≤ (bareN n β Γ).real (mobile n b)ᶜ := by
  let S := initialSector false ∪ initialSector true
  have hs : bare β Γ S = 1 := by
    rw [show S = initialSector false ∪ initialSector true from rfl,
        measure_union _ (initialSector_meas true),initialSector_mass hβ,initialSector_mass hβ,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    · norm_num
    exact Set.disjoint_left.mpr fun _ h h' => Bool.false_ne_true (h.2.symm.trans h'.2)
  have := Thermo.bare_fin hβ hΓ
  have hm : (bareN n β Γ).real (Set.univ.pi fun _ => S) = 1 := by
    rw [Measure.real,bareN,Measure.pi_pi]
    simp [hs]
  rw [← hm]
  refine measureReal_mono ?_ (by unfold bareN; exact measure_ne_top _ _)
  intro ω hω h
  have he (i : Fin n) : (ω i).2.1 = 0 :=
    (Set.mem_univ_pi.mp hω i).elim (fun ha => ha.1) (fun ha => ha.1)
  change n*b ≤ (active ω:ℝ) at h
  simp [active,he] at h
  exact (not_le.mpr (by positivity : (0:ℝ) < n*b)) h

def Kept (β Γ : ℝ) (p : ℕ) (E : (n : ℕ) → Set (Paths n)) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {g : (n : ℕ) → Ω → Couplings n p}, (∀ n, MeasurePreserving (g n) μ (disorder n p)) →
      ∀ᵐ z ∂μ, (∀ᶠ n in atTop, mass β Γ (g n z) (E n) ≤ Real.exp (-(n*c)) ∧
        0 < piece β Γ (g n z) (E n)ᶜ) ∧
        Tendsto (fun n => Real.log (piece β Γ (g n z) (E n)ᶜ)/n - sample β Γ (g n z)) atTop (𝓝 0)

theorem classical_sector (hβ : 0 < β) (hΓ : 0 ≤ Γ) (h : free β Γ < rem β) :
    ∃ b, Shrinks b ∧ ∀ᶠ p in atTop, Kept β Γ p (fun n => mobile n (b p)) ∧
      ∀ n, 0 < n → 1 ≤ (bareN n β Γ).real (mobile n (b p))ᶜ := by
  obtain ⟨s,hs,hs'⟩ := classical_margin h
  apply diagonal (P:=fun p b => Kept β Γ p (fun n => mobile n b) ∧
    ∀ n, 0 < n → 1 ≤ (bareN n β Γ).real (mobile n b)ᶜ)
  intro b hb
  filter_upwards [classical_activity hβ hΓ hs h hs' hb] with p hp
  refine ⟨⟨s*b,mul_pos hs hb,?_⟩,fun _ hn => static_mass hn hβ.le hΓ hb⟩
  intro Ω _ μ _ g hg
  filter_upwards [hp hg] with z hz
  obtain ⟨ha,hl⟩ := preserve hβ.le hΓ (mul_pos hs hb) (g:=fun n => g n z)
    (E:=fun n => mobile n b) (fun n => mobile_meas n b) hz
  exact ⟨hz.and ha,hl⟩
end Paper3.Cut
