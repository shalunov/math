module
public import CurveZeros
@[expose] public section
noncomputable section
open Set Module Submodule MvPolynomial
namespace EAC.ResultI.Count
variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K] {V : Set (Point n)}
    {q : (Point n → ℂ) →ₐ[ℂ] K} {F : fiberRing q}

def incAff (q : (Point n → ℂ) →ₐ[ℂ] K) : Aff q →ₐ[ℂ] functionField q :=
  Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℂ (ran q Prod.fst))

theorem clear_one (b : functionField q) : ∃ d : Aff q, d ≠ 0 ∧ d.val*b.val ∈ Aff q := by
  by_cases hb : b.val = 0
  · exact ⟨1,one_ne_zero,by simp [hb]⟩
  obtain ⟨r,hr,s,hs,he⟩ := IntermediateField.mem_adjoin_iff_div.mp b.property
  have hn : s ≠ 0 := fun h => hb (by rw [he,h,div_zero])
  refine ⟨⟨s,hs⟩,fun h => hn (congrArg (fun z : Aff q => z.val) h),?_⟩
  change s*b.val ∈ Aff q
  rw [he,mul_div_cancel₀ _ hn]
  exact hr

structure Display {q : (Point n → ℂ) →ₐ[ℂ] K} (F : fiberRing q) where
  d : Aff q
  nz : d ≠ 0
  a : ExpIndex n → Aff q
  ratio : ∀ i, incAff q (a i) = incAff q d * F.coeff i

theorem display (q : (Point n → ℂ) →ₐ[ℂ] K) (F : fiberRing q) :
    Nonempty (Display (q := q) F) := by
  classical
  choose s hs he using fun i => clear_one (q := q) (F.coeff i)
  let d : Aff q := ∏ i ∈ F.support, s i
  have h (i) : d.val*(F.coeff i).val ∈ Aff q := by
    by_cases hi : i ∈ F.support
    · obtain ⟨w,hw⟩ := Finset.dvd_prod_of_mem s hi
      unfold d
      rw [hw,Subalgebra.coe_mul,mul_right_comm]
      exact Subalgebra.mul_mem _ (he i) w.property
    · rw [notMem_support_iff.mp hi]
      simp
  exact ⟨⟨d,Finset.prod_ne_zero_iff.mpr (fun i _ => hs i),
    fun i => ⟨_,h i⟩,fun i => Subtype.ext rfl⟩⟩

namespace Display
variable (D : Display (q := q) F)

theorem nonzero {i} (hi : i ∈ F.support) : D.a i ≠ 0 := by
  intro h
  have hu : incAff q D.d ≠ 0 :=
    fun e => D.nz (Subtype.ext (congrArg (fun z : functionField q => z.val) e))
  have hh := D.ratio i
  rw [h,map_zero] at hh
  exact mul_ne_zero hu (mem_support_iff.mp hi) hh.symm

def term (e : Aff q →ₐ[ℂ] ℂ) (x : Vec n) (i : ExpIndex n) :=
  e (D.a i) * Complex.exp (lin (asRow i) x)

theorem base_eq (hz : fiberEval q F = 0) :
    ∑ i ∈ F.support, (D.a i).val * ∏ j ∈ i.support, q (fun p => p.2 j) ^ i j = 0 := by
  change eval₂ (functionField q).val.toRingHom (fun j => q (fun p => p.2 j)) F = 0 at hz
  rw [eval₂_eq] at hz
  have hv := congrArg (D.d.val * ·) hz
  rw [mul_zero,Finset.mul_sum] at hv
  refine Eq.trans (Finset.sum_congr rfl ?_) hv
  intro i _
  rw [← mul_assoc]
  have he := congrArg (fun z : functionField q => z.val) (D.ratio i)
  change (D.a i).val = D.d.val * (F.coeff i).val at he
  rw [he]
  rfl

theorem push {L R : Type} [CommRing L] [CommRing R] (f : L →+* R)
    (a : ExpIndex n → L) (y : Fin n → L) (s : Finset (ExpIndex n)) :
    f (∑ i ∈ s, a i * ∏ j ∈ i.support, y j ^ i j) =
      ∑ i ∈ s, f (a i) * ∏ j ∈ i.support, (f (y j)) ^ i j := by
  simp only [map_sum,map_mul,map_prod,map_pow]

theorem vanish (hq : Generic V q) (hz : fiberEval q F = 0)
    {x : Vec n} (hx : graph x ∈ V) :
    ∃ e, At q x e ∧
    ∑ i ∈ F.support, D.term e x i = 0 := by
  let A := Algebra.adjoin ℂ (ran q coords)
  have hsub : Aff q ≤ A := Algebra.adjoin_mono (by
    rintro _ ⟨i,rfl⟩
    exact ⟨.inl i,rfl⟩)
  let f := Subalgebra.inclusion hsub
  let y : Fin n → A := fun j => ⟨q (fun p => p.2 j),Algebra.subset_adjoin ⟨.inr j,rfl⟩⟩
  obtain ⟨g,hg⟩ := evaluation q (F := coords) (t := coords (graph x))
    (fun h hh hu => hq.2 _ hh hu _ hx)
  have hy (i) : g (y i) = expo x i := hg _ (Poly.x (.inr i)) _ rfl
  refine ⟨g.comp f,fun i => hg _ (Poly.x (.inl i)) _ rfl,?_⟩
  have hzero : ∑ i ∈ F.support, f (D.a i) * ∏ j ∈ i.support, y j ^ i j = 0 := by
    apply (injective_iff_map_eq_zero A.val).mp Subtype.val_injective
    exact (push A.val.toRingHom (fun i => f (D.a i)) y F.support).trans (D.base_eq hz)
  have h := (push g.toRingHom (fun i => f (D.a i)) y F.support).symm.trans
    ((congrArg g hzero).trans (map_zero g))
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  have hchi : chi (asRow i) (expo x) = ∏ j ∈ i.support, expo x j ^ i j := by
    simpa [chi,lin] using restore_monomial i i (expo_torus x)
  rw [term,← chi_expo,hchi]
  exact congrArg (g (f (D.a i)) * ·) (Finset.prod_congr rfl fun j _ => congrArg (· ^ i j) (hy j).symm)
end Display
end EAC.ResultI.Count
end
