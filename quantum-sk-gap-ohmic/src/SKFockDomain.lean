module

public import SKFockDiagonal
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*} [Fintype L]

/-- Maximal domain of the exact normal-ordered bath multiplication operator. -/
noncomputable def bathDomain (Ω : L → ℝ) : Submodule ℝ (Fock L) where
  carrier := {u | Memℓp (fun q => energy Ω q * u q) 2}
  zero_mem' := by
    change Memℓp (fun q => energy Ω q * ((0 : Fock L) : Index L → ℝ) q) 2
    have he : (fun q => energy Ω q * ((0 : Fock L) : Index L → ℝ) q) =
        (0 : Index L → ℝ) := by
      funext q; simp
    rw [he]
    exact zero_memℓp
  add_mem' {u v} hu hv := by
    change Memℓp (fun q => energy Ω q * (u q + v q)) 2
    have h : Memℓp ((fun q => energy Ω q * u q) + (fun q => energy Ω q * v q)) 2 :=
      Memℓp.add hu hv
    change Memℓp (fun q => energy Ω q * u q + energy Ω q * v q) 2 at h
    simpa only [mul_add] using h
  smul_mem' r u hu := by
    change Memℓp (fun q => energy Ω q * (r * u q)) 2
    have h : Memℓp (r • (fun q => energy Ω q * u q)) 2 := Memℓp.const_smul hu r
    change Memℓp (fun q => r * (energy Ω q * u q)) 2 at h
    simpa only [mul_left_comm] using h

noncomputable def bathAction (Ω : L → ℝ) : bathDomain Ω →ₗ[ℝ] Fock L where
  toFun u := ⟨fun q => energy Ω q * (u : Fock L) q, u.property⟩
  map_add' u v := lp.ext (funext fun q => by
    change energy Ω q * ((u : Fock L) q + (v : Fock L) q) =
      energy Ω q * (u : Fock L) q + energy Ω q * (v : Fock L) q
    ring)
  map_smul' r u := lp.ext (funext fun q => by
    change energy Ω q * (r * (u : Fock L) q) = r * (energy Ω q * (u : Fock L) q)
    ring)

noncomputable def bath (Ω : L → ℝ) : Fock L →ₗ.[ℝ] Fock L :=
  ⟨bathDomain Ω, bathAction Ω⟩

@[simp] theorem bath_at (Ω : L → ℝ) (u : (bath Ω).domain) (q : Index L) :
    bath Ω u q = energy Ω q * (u : Fock L) q := rfl

theorem bath_symmetric (Ω : L → ℝ) : (bath Ω).IsFormalAdjoint (bath Ω) := by
  intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro q
  rw [bath_at, bath_at, Real.inner_apply, Real.inner_apply]
  ring

theorem single_mem_bathDomain (Ω : L → ℝ) (q : Index L) (x : ℝ) :
    (by classical exact (lp.single 2 q x : Fock L)) ∈ bathDomain Ω := by
  classical
  have h : (fun p : Index L => energy Ω p * ((lp.single 2 q x : Fock L) p)) =
      (lp.single 2 q (energy Ω q * x) : Fock L).1 := by
    funext p
    by_cases hp : p = q
    · subst p
      simp
    · rw [lp.single_apply_ne _ _ _ hp, mul_zero]
      change 0 = ((lp.single 2 q (energy Ω q * x) : Fock L) p)
      rw [lp.single_apply_ne _ _ _ hp]
  change Memℓp _ 2
  rw [h]
  exact lp.memℓp (lp.single (E := fun _ : Index L => ℝ) 2 q (energy Ω q * x))

theorem bath_domain_dense (Ω : L → ℝ) : Dense (bathDomain Ω : Set (Fock L)) := by
  classical
  intro u
  have hsum := lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) u
  refine isClosed_closure.mem_of_tendsto hsum ?_
  apply Filter.Eventually.of_forall
  intro s
  apply subset_closure
  exact Submodule.sum_mem _ fun q _ => single_mem_bathDomain Ω q (u q)

noncomputable def bathPlus (Ω : L → ℝ) (R : ℝ) : bathDomain Ω →ₗ[ℝ] Fock L :=
  bathAction Ω + R • (bathDomain Ω).subtype

@[simp] theorem bathPlus_at (Ω : L → ℝ) (R : ℝ) (u : bathDomain Ω) (q : Index L) :
    bathPlus Ω R u q = (energy Ω q + R) * (u : Fock L) q := by
  change energy Ω q * (u : Fock L) q + R * (u : Fock L) q = _
  ring

theorem free_resolvent_in_bathDomain (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (R : ℝ) (hR : 0 < R)
    (u : Fock L) : freeResolvent Ω hΩ R hR u ∈ bathDomain Ω := by
  let a : Index L → ℝ := fun q => energy Ω q / (energy Ω q + R)
  have ha : ∀ q, |a q| ≤ 1 := by
    intro q
    have hE := energy_nonneg Ω (fun j => (hΩ j).le) q
    dsimp [a]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  change Memℓp (fun q => energy Ω q * freeResolvent Ω hΩ R hR u q) 2
  have hEq : (fun q => energy Ω q * freeResolvent Ω hΩ R hR u q) =
      (diagonalVector a 1 ha u).1 := by
    funext q
    change energy Ω q * freeResolvent Ω hΩ R hR u q = diagonalVector a 1 ha u q
    rw [freeResolvent_at, diagonalVector_at]
    simp only [a, freeMultiply]
    ring
  rw [hEq]
  exact lp.memℓp (diagonalVector a 1 ha u)

noncomputable def freeIntoDomain (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (R : ℝ) (hR : 0 < R) :
    Fock L →ₗ[ℝ] bathDomain Ω :=
  (freeResolvent Ω hΩ R hR).toLinearMap.codRestrict (bathDomain Ω)
    (free_resolvent_in_bathDomain Ω hΩ R hR)

@[simp] theorem freeIntoDomain_coe (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (R : ℝ) (hR : 0 < R)
    (u : Fock L) : (freeIntoDomain Ω hΩ R hR u : Fock L) = freeResolvent Ω hΩ R hR u := rfl

theorem bathPlus_free (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (R : ℝ) (hR : 0 < R)
    (u : Fock L) : bathPlus Ω R (freeIntoDomain Ω hΩ R hR u) = u := by
  apply lp.ext
  funext q
  rw [bathPlus_at, freeIntoDomain_coe, freeResolvent_at]
  have hE := energy_nonneg Ω (fun j => (hΩ j).le) q
  have h : 0 < energy Ω q + R := by positivity
  exact mul_div_cancel₀ _ h.ne'

theorem free_bathPlus (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (R : ℝ) (hR : 0 < R)
    (u : bathDomain Ω) : freeIntoDomain Ω hΩ R hR (bathPlus Ω R u) = u := by
  apply Subtype.ext
  apply lp.ext
  funext q
  rw [freeIntoDomain_coe, freeResolvent_at, freeMultiply, bathPlus_at]
  have hE := energy_nonneg Ω (fun j => (hΩ j).le) q
  have h : 0 < energy Ω q + R := by positivity
  exact mul_div_cancel_left₀ _ h.ne'

theorem bathDomain_to_modeDomain (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (j : L) (u : bathDomain Ω) : ModeDomain j (u : Fock L) := by
  have h := free_resolvent_mode_domain Ω hΩ 1 (by norm_num) j (bathPlus Ω 1 u)
  have he : freeMultiply Ω 1 (bathPlus Ω 1 u) = ((u : Fock L) : Index L → ℝ) := by
    funext q
    rw [← freeResolvent_at Ω hΩ 1 (by norm_num), ← freeIntoDomain_coe,
      free_bathPlus Ω hΩ 1 (by norm_num)]
  rwa [he] at h

end SKFock

#print axioms SKFock.bath_domain_dense
#print axioms SKFock.bath_symmetric
#print axioms SKFock.free_resolvent_in_bathDomain
#print axioms SKFock.bathPlus_free
#print axioms SKFock.free_bathPlus
#print axioms SKFock.bathDomain_to_modeDomain
