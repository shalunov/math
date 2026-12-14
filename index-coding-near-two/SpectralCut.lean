module

public import Roots
public import Lovasz

/-! Spectral cuts and subspace displacement. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section

namespace Spectral
open Finset Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (S : Submodule K V)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq K]

namespace Spectrum
variable (E : Spectrum ι K V)

theorem connectivity : CutBridge.Connectivity (E.cut S) where
  empty := by rw [cut_eq,compl_empty,stay_empty,stay_total,dim_bot]; ring
  nn := fun _ => loss_nonneg _ _
  sym := by intro A; rw [cut_eq,cut_eq,compl_compl];ring
  subm := by
    intro A B
    rw [cut_eq,cut_eq,cut_eq,cut_eq,compl_union,compl_inter]
    linarith [E.stay_super S A B, E.stay_super S Aᶜ Bᶜ]

lemma lower (U : V ≃ₗ[K] V) (χ : ι → K) (hu : E.Diagonal U χ)
    (z w : K) (hne : z ≠ w) (hc : ∀ i, χ i = 1 ∨ χ i = z ∨ χ i = w) :
    loss S U.toLinearMap ≤ E.cut S (fibre χ z) + E.cut S (fibre χ w) := by
  unfold cut
  apply loss_bound
  intro x hx hy hw
  have hh : U x = x + (z-1) • E.proj (fibre χ z) x + (w-1) • E.proj (fibre χ w) x := by
    apply E.determine
    intro i
    rw [hu, map_add, map_add, map_smul, map_smul, E.test_fibre, E.test_fibre]
    rcases hc i with h|h|h
    · rw [h, one_smul]
      by_cases hz : (1:K) = z
      · rw [← hz, sub_self, zero_smul, if_neg (fun e => hne (hz.symm.trans e)), smul_zero, add_zero, add_zero]
      · rw [if_neg hz,smul_zero,add_zero]
        by_cases hw : (1:K) = w
        · rw [← hw,sub_self, zero_smul, add_zero]
        · rw [if_neg hw,smul_zero,add_zero]
    · rw [if_pos h,if_neg (fun e => hne (h.symm.trans e)),smul_zero, add_zero,h, sub_smul, one_smul,
          add_sub_cancel]
    · rw [if_neg (fun e => hne (e.symm.trans h)),if_pos h,smul_zero,add_zero,h,
          sub_smul,one_smul, add_sub_cancel]
  change U x ∈ S
  rw [hh]
  exact S.add_mem (S.add_mem hx (S.smul_mem _ hy)) (S.smul_mem _ hw)

lemma lower_all {p : ℕ} (hp : p = 2 ∨ p = 3)
    (U : V ≃ₗ[K] V) (χ : ι → K) (hu : E.Diagonal U χ)
    (z : K) (hz : z ^ p = 1) (hne : z ≠ 1) (hc : ∀ i, χ i ^ p = 1)
    {M : ℝ} (hb : ∀ w : K, w ^ p = 1 → E.cut S (fibre χ w) ≤ M) :
    loss S U.toLinearMap ≤ 2 * M := by
  rcases hp with rfl|rfl
  · have hr (i : ι) : χ i = 1 ∨ χ i = z ∨ χ i = 1 := by
      by_cases h : χ i = 1
      · exact Or.inl h
      · have e := roots_two (hc i) (by simp : (1:K)^2=1) h
        have e' := roots_two hz (by simp : (1:K)^2=1) hne
        simp only [one_mul] at e e'
        exact Or.inr (Or.inl (add_left_cancel (e.trans e'.symm)))
    simpa only [two_mul] using (E.lower S U χ hu z 1 hne hr).trans (add_le_add (hb z hz) (hb 1 (by simp)))
  · have hr := fun i => roots_three_all (hc i) hz hne
    have hs : (z^2)^3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz,one_pow]
    simpa only [two_mul] using (E.lower S U χ hu z (z^2) (roots_three_sq hz hne).symm hr).trans
      (add_le_add (hb z hz) (hb _ hs))

lemma upper_all {p : ℕ} (hp : p = 2 ∨ p = 3) (hch : (p:K) ≠ 0)
    (U : V ≃ₗ[K] V) (χ : ι → K) (hu : E.Diagonal U χ)
    (hc : ∀ i, χ i ^ p = 1) (z : K) (hz : z ^ p = 1) :
    E.cut S (fibre χ z) ≤ 2 * loss S U.toLinearMap := by
  rcases hp with rfl|rfl
  · exact E.upper_two S U χ hu hc (by simpa using hch) z hz
  · exact E.upper_three S U χ hu hc (by simpa using hch) z hz

end Spectrum
end Spectral
