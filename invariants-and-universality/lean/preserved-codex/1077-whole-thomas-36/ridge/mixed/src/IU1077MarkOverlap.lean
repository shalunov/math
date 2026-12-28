import IU1077MarkCoding
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K M : ℕ} (P : Spin G K)
variable {f : ℤ → G} (u : P.Marked M f)
include u

variable {t : G} (co : P.Coherent) (flat : P.Flat) (rigid : P.AxisRigid)
    (code : P.Coded M f t)
include co flat rigid code

theorem few_marks {a : G} (off : a ∉ zpowers t) {i j p q : ℤ}
    (x : P.IsCut M f (a*f p) i) (y : P.IsCut M f (a*f q) j) :
    j ≤ i + 3 := by
  by_contra! far
  let k := i+1
  obtain ⟨z,e,d⟩ := P.copied u co x y (k := k) (by unfold k; omega) (by unfold k; omega)
  obtain ⟨l,b,v⟩ := P.copied u co x y (k := k+1) (by unfold k; omega) (by unfold k; omega)
  obtain ⟨⟨n,h,h'⟩,no⟩ := code _ _ d
  have fwd : l = z+1 := (P.both_steps (P.moved_marks u a) flat co u e b).resolve_right
    (fun h => no (by rw [show z-1 = l by omega]; exact v))
  rw [h,← mul_assoc] at e
  rw [fwd,h',← mul_assoc] at b
  have r := rigid (u.move k) e.symm b.symm
  apply off
  exact ⟨-n,by change t^(-n) = a; rw [zpow_neg]; exact (eq_inv_iff_mul_eq_one.mpr r).symm⟩

end
end IU1077.Spin
