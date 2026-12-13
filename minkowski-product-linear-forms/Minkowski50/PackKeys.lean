module

public import Minkowski50.PackDef

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

abbrev Rows (n r : ℕ) := Fin r → Fin n
abbrev Key (n : ℕ) := Σ r : ℕ, Rows n r → ℝ

def key (A : Mat n) (p : Pack n) : Key n :=
  ⟨p.k,fun h => |minor (A*p.X) h|⟩

abbrev Mark (A : Mat n) := Set.range (key A)
def mark (A : Mat n) (p : Pack n) : Mark A := ⟨key A p,p,rfl⟩
def rep {A : Mat n} (v : Mark A) : Pack n := v.2.choose

@[simp] lemma key_rep {A : Mat n} (v : Mark A) : key A (rep v) = v.val := v.2.choose_spec
@[simp] lemma mark_rep {A : Mat n} (v : Mark A) : mark A (rep v) = v := Subtype.ext (key_rep v)
@[simp] lemma key_rank (A : Mat n) (p : Pack n) : (key A p).1 = p.k := rfl

lemma small_Z (c : ℝ) : Set.Finite {x : ℝ | (∃ z : ℤ, x = z) ∧ |x| ≤ c} := by
  apply ((Set.finite_Icc (-⌈c⌉) ⌈c⌉).image (fun z : ℤ => (z : ℝ))).subset
  rintro x ⟨⟨z,rfl⟩,hz⟩
  have hh := hz.trans (Int.le_ceil _)
  exact ⟨z,abs_le.mp (by exact_mod_cast hh),rfl⟩

lemma finite_keys (A : Mat n) (ha : A.det ≠ 0) (D : ∀ r, Rows n r → ℝ) :
    Set.Finite {v : Mark A | ∀ h, |minor (A*(rep v).X) h| ≤ D (rep v).k h} := by
  let b : ∀ r, Rows n r → ℝ := fun r h =>
    ∑ g : Rows n r, |∏ j, A⁻¹ (h j) (g j)| * D r g
  let Q := fun r => {y : Rows n r → ℝ | ∀ h, (∃ z : ℤ, y h = z) ∧ |y h| ≤ b r h}
  have hQ (r : ℕ) : (Q r).Finite := Set.Finite.pi' (fun h => small_Z (b r h))
  let f : ∀ r, (Rows n r → ℝ) → Key n := fun r y =>
    ⟨r,fun h => |∑ g : Rows n r, (∏ j, A (h j) (g j)) * y g|⟩
  have hf : Set.Finite (⋃ r ∈ Set.Iic n, f r '' Q r) :=
    (Set.finite_Iic n).biUnion (fun r _ => (hQ r).image (f r))
  apply Set.Finite.of_injOn (f:=Subtype.val) _ Subtype.val_injective.injOn hf
  intro v hv
  let p := rep v
  have hq : minor p.X ∈ Q p.k := by
    intro h
    refine ⟨(p.z.cut h id).det,?_⟩
    have he : minor p.X h =
        ∑ g : Rows n p.k, (∏ j, A⁻¹ (h j) (g j)) * minor (A*p.X) g := by
      rw [← minor_mul,← Matrix.mul_assoc,Matrix.nonsing_inv_mul A (IsUnit.mk0 _ ha),Matrix.one_mul]
    rw [he]
    apply (abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro g _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv g) (abs_nonneg _)
  refine Set.mem_iUnion.mpr ⟨p.k, Set.mem_iUnion.mpr ⟨p.le, ?_⟩⟩
  refine ⟨minor p.X,hq,?_⟩
  exact (show f p.k (minor p.X) = key A p from
    congrArg (Sigma.mk p.k) (funext (fun h => congrArg abs (minor_mul A p.X h).symm))).trans (key_rep v)

end Inhomogeneous.Frame
end
