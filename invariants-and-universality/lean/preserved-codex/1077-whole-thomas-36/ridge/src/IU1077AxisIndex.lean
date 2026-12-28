import IU1077AxisPacking
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)

abbrev axisGroup (g : G) := Subgroup.centralizer ({g} : Set G)
def along (g : G) : axisGroup g := ⟨g,mem_centralizer_singleton_iff.mpr rfl⟩

theorem along_infinite {g : G} (hg : ¬ IsOfFinOrder g) : Infinite (axisGroup g) :=
  Infinite.of_injective (fun n : ℕ => (along g)^n) (fun _ _ e =>
    injective_pow_iff_not_isOfFinOrder.mpr hg (congrArg Subtype.val e))

include hh

/-- Every infinite-order element, without a shortest-conjugate
assumption, has a linear lower bound on the length of its powers. -/
theorem translation {g : G} (hg : ¬ IsOfFinOrder g) (k : ℕ) :
    k ≤ 2 * W.d 1 (g^k) * W.width δ := by
  by_cases h : k = 0
  · rw [h]; omega
  apply W.parallel_rays hh (g := g^k) (fun hf => hg (hf.of_pow h))
    (fun i : Fin k => g^i.val) (fun _ => ((Commute.refl _).pow_left _).pow_right _)
  intro i j r s e
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add] at e
  have he : i.val+k*r = j.val+k*s := injective_pow_iff_not_isOfFinOrder.mpr hg e
  have t := congrArg (· % k) he
  simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,
    Fin.val_inj] using t

theorem axis_index {g : G} (hg : ¬ IsOfFinOrder g) : (zpowers (along g)).FiniteIndex := by
  by_contra h
  have : Infinite (axisGroup g ⧸ zpowers (along g)) := ⟨fun hf =>
    h (finiteIndex_iff_finite_quotient.mpr hf)⟩
  let k := 2 * W.d 1 g * W.width δ + 1
  let z := Infinite.natEmbedding (axisGroup g ⧸ zpowers (along g))
  let u (i : Fin k) := (z i.val).out
  have c (i) : Commute (u i).val g := mem_centralizer_singleton_iff.mp (u i).property
  have disj (i j) (r s : ℕ) (he : (u i).val * g^r = (u j).val * g^s) : i = j := by
    have e : u i * (along g)^r = u j * (along g)^s := Subtype.ext he
    have v : (QuotientGroup.mk (u i) : axisGroup g ⧸ zpowers (along g)) =
        QuotientGroup.mk (u j) := by
      apply QuotientGroup.eq.mpr
      have p : (u i)⁻¹ * u j = (along g)^r * ((along g)^s)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq,mul_assoc,← e,inv_mul_cancel_left]
      rw [p]
      exact mul_mem (pow_mem (mem_zpowers _) _) (inv_mem (pow_mem (mem_zpowers _) _))
    unfold u at v
    exact Fin.ext (z.injective ((Quotient.out_eq _).symm.trans (v.trans (Quotient.out_eq _))))
  exact (Nat.not_succ_le_self _) (W.parallel_rays hh hg _ c disj)

end
end IU1077.Alphabet
