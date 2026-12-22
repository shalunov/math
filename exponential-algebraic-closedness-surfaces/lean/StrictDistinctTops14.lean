module
public import StrictRationalSpan14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {r n d : ℕ}

/-- Integer linear constraints with an observed nonzero rational coordinate
have an integral witness to the same nonvanishing. A ℚ-linear retraction
of ℝ preserves all rational equations before common-denominator clearing. -/
theorem integral_separation (B : Rows r n) (a : Row n) (z : Fin n → ℝ)
    (kz : realRows B z = 0) (one : wt a z = 1) :
    ∃ u : Row n, (∀ i, ∑ j, B i j * u j = 0) ∧ (∑ j, a j * u j) ≠ 0 := by
  classical
  let f := Algebra.linearMap ℚ ℝ
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective ℚ ℝ))
  have unit : g 1 = 1 := by
    have e := LinearMap.congr_fun hg (1 : ℚ)
    simpa [f] using e
  let x (j : Fin n) := g (z j)
  have dot (b : Row n) : (∑ j, (b j:ℚ)*x j) = g (wt b z) := by
    rw [wt,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := g.map_smul (b j:ℚ) (z j)
    simpa [Rat.smul_def,x] using h.symm
  have zero (i : Fin r) : (∑ j, (B i j:ℚ)*x j) = 0 := by
    rw [dot,← realRows_coord,kz]; exact map_zero g
  have one' : (∑ j, (a j:ℚ)*x j) = 1 := by rw [dot,one,unit]
  obtain ⟨t,ht⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose u hu using ht
  have tn : (t:ℤ) ≠ 0 := nonZeroDivisors.ne_zero t.2
  have den (j : Fin n) : (u j:ℚ) = (t:ℤ) * x j := by simpa [zsmul_eq_mul] using hu j
  have scale (b : Row n) : ((∑ j, b j*u j : ℤ):ℚ) = (t:ℤ) * ∑ j, (b j:ℚ)*x j := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [den]; ring
  refine ⟨u,fun i => ?_,?_⟩
  · have eq := scale (B i)
    rw [zero,mul_zero] at eq
    exact_mod_cast eq
  · intro eq
    have he := scale a
    rw [eq,one',mul_one] at he
    exact tn (by exact_mod_cast he.symm)

/-- In ambient rank >2, the fibre rank bound forces two distinct
top-dimensional directions. More strongly, for any candidate pair A
a second regular flat admits an integral tangent vector not killed by A. -/
theorem second_regular_flat {W V : Set (Point (d+2))} {R} (h : FiberModel V R W)
    (hd : 0 < d) (A : Rows 2 (d+2)) (hi : Indep A) :
    ∃ B : Rows 2 (d+2), Indep B ∧ (RegularFlat W B).Nonempty ∧ ∃ u : Row (d+2),
      (∀ i, ∑ j, B i j*u j = 0) ∧ ∃ i, (∑ j, A i j*u j) ≠ 0 := by
  obtain ⟨s,hs⟩ := h.defect 2 (by omega) (by omega) A hi
  let C : Rows 1 (d+2) := fun j => A (s j)
  have dom : Dominant W (fun p => monMap C p.2) := hs
  obtain ⟨D,dd,inc⟩ := extend_character_basis h.closed h.irred (d := d)
    (by simpa using h.codim.1) (by simpa using h.codim.2) C dom
  obtain ⟨B,bi,reg,onto⟩ := regular_flat_character h.closed h.irred D dd (by simpa using h.codim.2)
  obtain ⟨i,he⟩ := inc 0
  obtain ⟨z,hz⟩ := onto (fun _ => 1)
  have one : wt (A (s 0)) z.val = 1 := by
    change wt (C 0) z.val = 1
    rw [← he,← realRows_coord]
    exact congrFun hz i
  obtain ⟨u,hu,sep⟩ := integral_separation B (A (s 0)) z.val z.2 one
  exact ⟨B,bi,reg,u,hu,s 0,sep⟩

end EAC.ResultI.StrictCone
end
