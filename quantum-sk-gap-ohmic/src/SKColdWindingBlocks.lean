module
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped ENNReal BigOperators
namespace SKCold.Winding

/-- Exact enumeration of positive-ray lattice blocks of width r. -/
def blockEquiv (r : ℕ) (h : 0<r) : (ℕ × Fin r) ≃ ℕ :=
  { toFun := fun p => (p.2:ℕ)+r*p.1
    invFun := fun n => (n/r,⟨n%r,Nat.mod_lt n h⟩)
    left_inv := fun p => Prod.ext
      (by
        change ((p.2:ℕ)+r*p.1)/r=p.1
        rw [Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt p.2.isLt,zero_add])
      (Fin.ext (by
        change ((p.2:ℕ)+r*p.1)%r=(p.2:ℕ)
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.isLt]))
    right_inv := fun n => Nat.mod_add_div n r }

theorem windBlock (r base k : ℕ) (H : ℕ → ℝ≥0∞) (hH : Antitone H) :
    (r : ℝ≥0∞)*H (base+r*k+(r-1)) ≤ ∑ j : Fin r,H (base+r*k+(j:ℕ)) := by
  calc
    _ = ∑ _j : Fin r, H (base+r*k+(r-1)) := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      hH (show base+r*k+(i:ℕ) ≤ base+r*k+(r-1) by have h := i.isLt;omega)

/-- One-sided terminal winding samples for the decreasing positive-ray
lattice majorant are bounded by a disjoint block average. The start index
is arbitrary, so the same result applies after reflection to the negative
winding tail. No continuum or summability assumption is used. -/
theorem windTail (r base : ℕ) (hr : 0<r) (H : ℕ → ℝ≥0∞) (hH : Antitone H) :
    (r : ℝ≥0∞)*(∑' k : ℕ,H (base+r*k+(r-1))) ≤ ∑' n : ℕ,H (base+n) := by
  calc
    _ = ∑' k : ℕ,(r : ℝ≥0∞)*H (base+r*k+(r-1)) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' k : ℕ,∑ j : Fin r,H (base+r*k+(j:ℕ)) :=
      ENNReal.tsum_le_tsum (fun k => windBlock r base k H hH)
    _ = ∑' p : ℕ × Fin r,H (base+blockEquiv r hr p) := by
      calc
        _ = ∑' k : ℕ, ∑' j : Fin r, H (base+((j:ℕ)+r*k)) := by
          apply tsum_congr
          intro k
          rw [tsum_fintype]
          exact Finset.sum_congr rfl (fun j _ => by congr 1; omega)
        _ = _ := (ENNReal.tsum_prod (f := fun k (j : Fin r) => H (base+((j:ℕ)+r*k)))).symm
    _ = _ := (blockEquiv r hr).tsum_eq (fun n => H (base+n))

/-- Exact ordinary-time scaling of the positive winding tail: beta equals
mesh size times r, and the right side is mesh size times total tail mass. -/
theorem windTail_meshScale (r base : ℕ) (hr : 0<r) (h : ℝ≥0∞)
    (H : ℕ → ℝ≥0∞) (hH : Antitone H) :
    ((r : ℝ≥0∞)*h)*(∑' k : ℕ,H (base+r*k+(r-1))) ≤
      h*(∑' n : ℕ,H (base+n)) := by
  rw [mul_comm (r : ℝ≥0∞) h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (windTail r base hr H hH) zero_le

end SKCold.Winding
end

#print axioms SKCold.Winding.windTail
#print axioms SKCold.Winding.windTail_meshScale
