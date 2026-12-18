module

public import Paper3.FiniteNet
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Thermo
open Interp
variable {n p : ℕ} {L Γ : ℝ}

theorem finite_cover (hp : 2 ≤ p) (he : Even p) (hL : 0 < L) (hΓ : 0 ≤ Γ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → Loop → ℝ), Cover p L Γ ε a := by
  classical
  let C := (p:ℝ)/2*(1+(area L).real Set.univ)
  have hc : 0 < C := by
    have hp' : 0 < p := by omega
    unfold C
    positivity
  let δ := ε/C
  have hd : 0 < δ := div_pos hε hc
  have hδ : C*δ = ε := mul_div_cancel₀ _ hc.ne'
  obtain ⟨k,b,hb,hbad⟩ := exceptional p hL.le hΓ hd
  obtain ⟨ι,hi,Y,hy,hnet⟩ := net k hd
  let a : Option ι → Loop → ℝ := fun j => Option.elim j b (fun i => tangent p L (Y i))
  refine ⟨Option ι,inferInstance,inferInstance,a,?_,?_⟩
  · rintro (_|i)
    · exact hb
    · exact minor_safe hp he hL hΓ (site_B L (joint_line p (hy i))) (tangent_minor he L (hy i))
  · intro n hn w
    rcases le_total (n*δ) (total (loss L k) w) with h|h
    · exact ⟨none,(hbad n w h).trans (le_add_of_nonneg_right (by positivity))⟩
    obtain ⟨i,hj⟩ := hnet n w
    refine ⟨some i,?_⟩
    change _ ≤ total (tangent p L (Y i)) w + n*ε
    rw [add_comm,← sub_le_iff_le_add]
    apply (total_gap p L (hy i) hn w hj).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add_left h _) (by positivity : (0:ℝ) ≤ p/2)).trans_eq
    rw [← hδ]
    unfold C
    ring
end Paper3.Thermo

namespace Paper3
/-- The fixed-even volume limit of the expected log of the normalized finite Hamiltonian trace. -/
theorem volumeLimit_even {β Γ : ℝ} (hβ : 0 < β) (hΓ : 0 ≤ Γ) {p : ℕ} (hp : 2 ≤ p)
    (he : Even p) : volumeLimit β Γ p :=
  Thermo.volume_of_covers hβ.le hΓ (Thermo.finite_cover hp he hβ hΓ)
end Paper3
