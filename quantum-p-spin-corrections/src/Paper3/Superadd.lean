module

public import Paper3.PathFields
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3
namespace Interp
variable {r t p : ℕ} (ν : Measure Loop) [IsFiniteMeasure ν]

theorem block_Z (L : ℝ) (g : Word r p ⊕ Word t p → ℝ) :
    Z (law ν (r+t)) (Y (block r t p L) (fun _ => 1) g) =
    correctedZ (law ν r) L (g ∘ Sum.inl) * correctedZ (law ν t) L (g ∘ Sum.inr) := by
  rw [← field_Z,← field_Z]
  unfold Z
  rw [← factor ν (fun w => Real.exp (Y (field r p L) (fun _ => 1) (g ∘ Sum.inl) w))
    (fun w => Real.exp (Y (field t p L) (fun _ => 1) (g ∘ Sum.inr) w))]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  dsimp only
  rw [← Real.exp_add]
  congr 1
  unfold Y form block
  rw [Fintype.sum_sum_type]
  rfl

theorem law_pos (hv : 0 < ν.real Set.univ) (n : ℕ) : 0 < (law ν n).real Set.univ := by
  rw [law_mass]; exact pow_pos hv n

theorem block_free (hv : 0 < ν.real Set.univ) {L : ℝ} (hL : 0 ≤ L) (r t p : ℕ) :
    freeEnergy (law ν (r+t)) (block r t p L) (fun _ => 1) =
    correctedLog ν p L r + correctedLog ν p L t := by
  let F (n : ℕ) (g : Couplings n p) := Real.log (correctedZ (law ν n) L g)
  have hi (n : ℕ) : Integrable (F n) (disorder n p) :=
    corrected_log_int _ (law_pos ν hv n) p hL
  have he (g : Word r p ⊕ Word t p → ℝ) :
      Real.log (Z (law ν (r+t)) (Y (block r t p L) (fun _ => 1) g)) =
      F r (g ∘ Sum.inl) + F t (g ∘ Sum.inr) := by
    rw [block_Z,Real.log_mul (corrected_pos _ (law_pos ν hv r) hL _).ne'
      (corrected_pos _ (law_pos ν hv t) hL _).ne']
  unfold freeEnergy
  simp_rw [he]
  refine (integral_join Conc.normal (fun x y => F r x + F t y)).trans ?_
  change (∫ z, F r z.1 + F t z.2 ∂(disorder r p).prod (disorder t p)) =
    (∫ g, F r g ∂disorder r p) + ∫ g, F t g ∂disorder t p
  rw [integral_add ((hi r).comp_fst _) ((hi t).comp_snd _),integral_fun_fst (F r),
    integral_fun_snd (F t)]
  simp
end Interp
open Interp

theorem corrected_superadditivity : CorrectedSuperadditivity := by
  intro ν inst hv p _ hp L hL r t hr ht
  rw [← block_free ν hv hL.le r t p,← field_free]
  have hb : ∀ i, B (block r t p L i) := Sum.rec (part_B _ _ hL.le) (part_B _ _ hL.le)
  apply comparison _ (law_pos ν hv _) (field_B _ _ hL.le) hb
  intro w v
  rw [Fintype.sum_sum_type]
  exact covariance_split hr ht hp L w v
end Paper3
