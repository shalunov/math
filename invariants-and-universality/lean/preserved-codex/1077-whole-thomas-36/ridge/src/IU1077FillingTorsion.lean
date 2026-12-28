import IU1077LeastLift
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {g w : L.Q} {C δ : ℕ} (hg : ¬ IsOfFinOrder g)
  (eq : zpowers w = axisGroup g) (hh : (metric L).FourPoint δ) (line : (metric L).LinearAxis w C)
  {D : Type} [Group D] (f : L.Q →* D)

def depth (W : Alphabet L.Q) (w : L.Q) (C δ : ℕ) :=
  2*(cutoff W w C δ + 100*W.span w C δ)*W.width δ

theorem in_kernel {n : ℕ} (he : f.ker = normalClosure ({w^n} : Set L.Q))
    {r a : L.Q} (hr : r ∈ wheel w n a) : r ∈ f.ker := by
  have z : w^n ∈ f.ker := by rw [he]; exact subset_normalClosure rfl
  exact (zpowers_le.mpr (show MulAut.conj a (w^n) ∈ f.ker from
    (show f.ker.Normal from inferInstance).conj_mem _ z a)) hr

include h hg eq hh line in
/-- Every torsion element is conjugate to inherited torsion or to
a power of the filled root. The normal closure is unrestricted. -/
theorem lift_torsion {n : ℕ} (hn : depth (metric L) w C δ < n)
    (hf : Surjective f) (he : f.ker = normalClosure ({w^n} : Set L.Q))
    {y : D} (hy : IsOfFinOrder y) :
    ∃ z : L.Q, IsConj (f z) y ∧ (IsOfFinOrder z ∨ z ∈ zpowers w) := by
  let W := metric L
  let K := cutoff W w C δ
  let P := spinning h hg eq hh line n K hn
  obtain ⟨x,cx,minimal⟩ := W.least_conjugate f hf y
  by_cases o : IsOfFinOrder x
  · exact ⟨x,cx,.inl o⟩
  obtain ⟨i,hi,ei⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
  have hi' : x^i ∈ normalClosure ({w^n} : Set L.Q) := by
    rw [← he,MonoidHom.mem_ker,map_pow]
    exact order_transfer cx i ei
  have ne : x^i ≠ 1 := fun e => o (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hi,e⟩)
  have sub : ({w^n} : Set L.Q) ⊆ P.R 1 := singleton_subset_iff.mpr (by
    change w^n ∈ wheel w n 1
    rw [wheel_origin]; exact mem_zpowers _)
  obtain ⟨a,r,hr,big,small⟩ := P.cut_kernel W
    (local_spinning h hg eq hh line n K hn) _ sub hi' ne
  have best (u) : W.d 1 x ≤ W.d u (x*u) := by simpa only [one_mul] using minimal u 1 (one_mem _)
  have z := fixes_track h hg eq hh line best (fun u => minimal u r (in_kernel f he hr))
    hr big small
  refine ⟨a⁻¹*x*a,IsConj.trans ?_ cx,.inr ?_⟩
  · apply isConj_iff.mpr
    refine ⟨f a,?_⟩
    rw [map_mul,map_mul,map_inv,mul_assoc _ (f x)]
    group
  change a⁻¹*(x*a) ∈ zpowers w at z
  rwa [mul_assoc]

end
end IU1077.Cap.Filling
