import IU1077Induction
import IU1077CapIndex
set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function Subgroup Induced

variable {G Q : Type} [Group G] [Group Q]

/-- The same unitary action pulled back along a quotient map. -/
theorem kazhdan_quotient (p : G →* Q) (hp : Surjective p) (h : Kazhdan G) :
    Kazhdan Q := by
  obtain ⟨S,ε,he,hk⟩ := h
  refine ⟨S.image p,ε,he,?_⟩
  intro V _ _ _ ρ v hv ha
  obtain ⟨w,hw,hi⟩ := hk V (ρ.comp p) v hv
    (fun g hg => ha _ (Finset.mem_image_of_mem _ hg))
  refine ⟨w,hw,?_⟩
  intro q
  obtain ⟨g,rfl⟩ := hp q
  exact hi g

/-- A Kazhdan pair in a normal subgroup of finite index, with no
countability hypothesis on the ambient group or on the Hilbert space. -/
theorem kazhdan_ker [Finite Q] (p : G →* Q) (hp : Surjective p) (h : Kazhdan G) :
    Kazhdan p.ker := by
  let := Fintype.ofFinite Q
  obtain ⟨S,ε,he,hk⟩ := h
  refine ⟨(S ×ˢ Finset.univ).image (fun a => k p hp a.1 a.2),ε,he,?_⟩
  intro V _ _ _ ρ v hv ha
  let a : Fiber Q V := WithLp.toLp 2 fun _ => v
  have hn : a ≠ 0 := by
    intro hzero
    exact hv (congrArg (fun b : Fiber Q V => b.ofLp 1) hzero)
  have hh (g : G) (hg : g ∈ S) : ‖induce p hp ρ g a - a‖ < ε * ‖a‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg he.le (norm_nonneg _))).mp
    rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2 _ a,Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
    intro i hi
    rw [PiLp.sub_apply,induce_apply,← mul_pow]
    exact (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg he.le (norm_nonneg v))).mpr
      (ha (k p hp g i) (Finset.mem_image.mpr ⟨(g,i),Finset.mem_product.mpr ⟨hg,hi⟩,rfl⟩))
  obtain ⟨w,hw,hi⟩ := hk _ (induce p hp ρ) a hn hh
  exact Induced.fixed p hp ρ hw hi

theorem Cap.seed_transport (he : Kazhdan Cap.E) : Kazhdan Cap.Seed := by
  have h := kazhdan_ker Cap.product.rangeRestrict Cap.product.rangeRestrict_surjective he
  rw [MonoidHom.ker_rangeRestrict] at h
  exact h

end
end IU1077
