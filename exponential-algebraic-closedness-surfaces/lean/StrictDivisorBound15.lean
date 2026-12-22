module
public import StrictDivisorResidue15
public import Mathlib.Analysis.Complex.Schwarz
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
namespace EAC.ResultI.StrictCone
variable {d : ℕ}

def polyDisc (r : ℝ) : Set (Vec d) := {z | ∀ i, ‖z i‖ < r}

theorem polyDisc_eq_ball {r : ℝ} (rp : 0 < r) : (polyDisc r : Set (Vec d)) = ball 0 r := by
  ext z; simp [polyDisc,mem_ball,dist_zero_right,pi_norm_lt_iff rp]

theorem update_polyDisc {r : ℝ} {x : Vec d} (hx : x ∈ polyDisc r) (j : Fin d) {z : ℂ} (hz : ‖z‖ < r) :
    Function.update x j z ∈ polyDisc r := by
  intro i
  by_cases e : i=j
  · simpa [e] using hz
  · simpa [Function.update_of_ne e] using hx i

/-- Repeated *one-variable* Schwarz bounds. An analytic numerator
vanishing along every designated divisor is O(product of the moduli),
uniformly up to all their intersections, including singular corners of
the union. No several-variable removable-singularity assumption. -/
theorem schwarz_divisor_product {r M : ℝ} (rp : 0 < r) (f : Vec d → ℂ)
    (hd : DifferentiableOn ℂ f (polyDisc r)) (bound : ∀ z ∈ polyDisc r, ‖f z‖ ≤ M)
    (J : Finset (Fin d)) (van : ∀ j ∈ J, ∀ z ∈ polyDisc r, z j = 0 → f z = 0) :
    ∀ z ∈ polyDisc r, ‖f z‖ ≤ M * ∏ j ∈ J, (‖z j‖/r) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using bound
  | insert j S new ih =>
    intro z hz
    have hS := ih (fun k hk => van k (Finset.mem_insert_of_mem hk))
    let g (a : ℂ) := f (Function.update z j a)
    have into : MapsTo (Function.update z j) (ball (0:ℂ) r) (polyDisc r) :=
      fun a ha => update_polyDisc hz j (by simpa [mem_ball,dist_zero_right] using ha)
    have upd : Differentiable ℂ (Function.update z j) := by
      apply differentiable_pi.mpr
      intro i
      by_cases e : i=j
      · subst i; simpa using (differentiable_id : Differentiable ℂ (fun x : ℂ => x))
      · simpa [Function.update_of_ne e] using (differentiable_const (c:=z i) : Differentiable ℂ (fun _ : ℂ => z i))
    have diff : DifferentiableOn ℂ g (ball (0:ℂ) r) := hd.comp
      upd.differentiableOn into
    have vz : g 0 = 0 := van j (Finset.mem_insert_self ..) _ (into (mem_ball_self rp)) (by simp)
    have val (a : ℂ) :
        (∏ k ∈ S, (‖Function.update z j a k‖/r)) = ∏ k ∈ S, (‖z k‖/r) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [Function.update_of_ne (show k ≠ j from fun e => new (e ▸ hk))]
    have map : MapsTo g (ball 0 r) (closedBall (g 0) (M * ∏ k ∈ S, (‖z k‖/r))) := by
      intro a ha
      rw [mem_closedBall,vz,dist_zero_right]
      simpa [g,val] using hS _ (into ha)
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball diff map
      (show z j ∈ ball (0:ℂ) r from by simpa [mem_ball,dist_zero_right] using hz j)
    rw [vz,dist_zero_right,dist_zero_right] at h
    have gz : g (z j) = f z := by simp [g]
    rw [gz] at h
    exact h.trans_eq (by rw [Finset.prod_insert new]; ring)

/-- The usual unnormalized holomorphic volume is locally bounded through a
normal crossing when all its divisor residues vanish. -/
theorem bounded_after_divisors {r M : ℝ} (rp : 0 < r) (f : Vec d → ℂ)
    (hd : DifferentiableOn ℂ f (polyDisc r)) (bound : ∀ z ∈ polyDisc r, ‖f z‖ ≤ M)
    (J : Finset (Fin d)) (van : ∀ j ∈ J, ∀ z ∈ polyDisc r, z j = 0 → f z = 0) :
    ∀ z ∈ polyDisc r, (∀ j ∈ J, z j ≠ 0) → ‖f z / (∏ j ∈ J, z j)‖ ≤ M / r ^ J.card := by
  intro z hz nz
  have h := schwarz_divisor_product rp f hd bound J van z hz
  rw [Finset.prod_div_distrib,Finset.prod_const] at h
  rw [norm_div,norm_prod,div_le_iff₀ (Finset.prod_pos (fun i hi => norm_pos_iff.mpr (nz i hi)))]
  exact h.trans_eq (by ring)

end EAC.ResultI.StrictCone
end
