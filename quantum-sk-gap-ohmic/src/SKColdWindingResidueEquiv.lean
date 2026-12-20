module
public import SKColdContinuousPeriodization
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
open scoped ENNReal Classical
namespace SKCold.Winding

/-- The exact two-sided winding lattice for an arbitrary representative,
not just a chosen least residue. -/
def windingResidueEquiv (r : ℕ) (hr : 0<r) (b : ℤ) :
    ℤ ≃ {z : ℤ // (z : ZMod r)=(b : ZMod r)} :=
  { toFun := fun k => ⟨b+(r:ℤ)*k, by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ r).mpr ⟨-k,?_⟩
      ring⟩
    invFun := fun z => (z.val-b)/(r:ℤ)
    left_inv := fun k => by
      change (b+(r:ℤ)*k-b)/(r:ℤ)=k
      rw [show b+(r:ℤ)*k-b=(r:ℤ)*k by ring]
      exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hr.ne')
    right_inv := fun z => by
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub b z.val r).mp z.property.symm
      apply Subtype.ext
      change b+(r:ℤ)*((z.val-b)/(r:ℤ))=z.val
      rw [mul_comm (r:ℤ),Int.ediv_mul_cancel hd]
      ring }

theorem periodizedBath_on_actual_winding (r : ℕ) (hr : 0<r)
    {h β : ℝ} (hβ : β=h*r) (K : ℝ → ℝ) (b : ℤ) :
    periodizedBath β K (h*b) =
      ∑' z : {z : ℤ // (z : ZMod r)=(b : ZMod r)}, K (h*(z.val:ℝ)) := by
  unfold periodizedBath
  let e := windingResidueEquiv r hr b
  calc
    _ = ∑' k : ℤ, K (h*((e k).val:ℝ)) := by
      apply tsum_congr
      intro k
      change K (h*(b:ℝ)+(k:ℝ)*β)=K (h*((b+(r:ℤ)*k:ℤ):ℝ))
      rw [hβ,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      congr 1
      ring
    _ = _ := e.tsum_eq (fun z : {z : ℤ // (z : ZMod r)=(b : ZMod r)} => K (h*(z.val:ℝ)))

end SKCold.Winding
end
#print axioms SKCold.Winding.periodizedBath_on_actual_winding
