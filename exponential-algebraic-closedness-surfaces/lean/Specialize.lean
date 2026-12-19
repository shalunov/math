module
public import Basics
@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial
namespace EAC.ResultI
variable {K : Type} [Field K] [Algebra ℂ K] {n : ℕ}

theorem complex_residue {s : Set K} (hs : s.Countable) :
    Nonempty (Algebra.adjoin ℂ s →ₐ[ℂ] ℂ) := by
  classical
  let A := Algebra.adjoin ℂ s
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  let E := A ⧸ m
  have hcard : Module.rank ℂ A ≤ ℵ₀ := by
    change Module.rank ℂ (Algebra.adjoin ℂ s).toSubmodule ≤ _
    rw [Algebra.adjoin_eq_span]
    refine (rank_span_le _).trans (mk_le_aleph0_iff.mpr ?_)
    rw [Submonoid.closure_eq_image_prod]
    have := hs.to_subtype
    apply Set.Countable.to_subtype
    apply Set.Countable.image
    apply Set.Countable.mono _ (Set.countable_range (fun l : List s => l.map Subtype.val))
    intro l hl
    exact ⟨l.attach.map (fun i => ⟨i.val,hl _ i.property⟩), by simp⟩
  have : Algebra.IsAlgebraic ℂ E := by
    refine ⟨fun x => ?_⟩
    by_contra h
    have := Complex.ofReal_injective.uncountable
    exact (aleph0_lt_mk (α := ℂ)).not_ge <|
      (Transcendental.linearIndependent_sub_inv h).cardinal_le_rank.trans <|
        (LinearMap.rank_le_of_surjective (Ideal.Quotient.mkₐ ℂ m).toLinearMap
          (Ideal.Quotient.mkₐ_surjective ℂ m)).trans hcard
  exact ⟨(IsAlgClosed.lift (R := ℂ) (S := E)).comp (Ideal.Quotient.mkₐ ℂ m)⟩

variable {ι : Type} [Countable ι]

/-- Simultaneous specialization, with an extra inverse for the one inequation. -/
theorem realize (z : ι → K) (P : MvPolynomial ι ℂ) (hP : aeval z P ≠ 0) :
    ∃ t : ι → ℂ, eval t P ≠ 0 ∧ ∀ Q : MvPolynomial ι ℂ, aeval z Q = 0 → eval t Q = 0 := by
  let s := insert ((aeval z P)⁻¹) (range z)
  let A := Algebra.adjoin ℂ s
  let u : ι → A := fun i => ⟨z i,Algebra.subset_adjoin (Or.inr (mem_range_self i))⟩
  let v : A := ⟨(aeval z P)⁻¹,Algebra.subset_adjoin (mem_insert _ _)⟩
  obtain ⟨f⟩ := complex_residue ((countable_range z).insert ((aeval z P)⁻¹))
  let t := fun i => f (u i)
  have hK : ∀ Q : MvPolynomial ι ℂ, A.val (aeval u Q) = aeval z Q :=
    fun Q => DFunLike.congr_fun (comp_aeval u A.val) Q
  have hC : ∀ Q : MvPolynomial ι ℂ, f (aeval u Q) = eval t Q := by
    intro Q
    exact (DFunLike.congr_fun (comp_aeval u f) Q).trans (congrFun (aeval_eq_eval t) Q)
  have hv : aeval u P * v = 1 := by
    apply Subtype.ext
    change A.val (aeval u P) * (aeval z P)⁻¹ = 1
    rw [hK,mul_inv_cancel₀ hP]
  refine ⟨t,?_,fun Q hQ => ?_⟩
  · have h := congrArg f hv
    rw [map_mul,hC,map_one] at h
    exact left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
  · have hh : aeval u Q = 0 := Subtype.ext ((hK Q).trans hQ)
    rw [← hC,hh,map_zero]

omit [Countable ι] in
theorem eval_cont (P : MvPolynomial ι ℂ) : Continuous (fun x => eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (continuous_apply i)

def Agree (X : Point n → ι → ℂ) (V : Set (Point n)) (z : ι → K) (e : ℂ →+* K) :=
  ∀ t : ι → ℂ, (∀ P : MvPolynomial ι ℂ, eval₂Hom e z P = 0 → eval t P = 0) →
    ∀ P : MvPolynomial ι ℂ, (∀ p ∈ V, eval (X p) P = 0) → eval t P = 0

/-- Second countability fixes all geometric equations at once. -/
theorem record_equations {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K}
    (hq : Generic V q) (X : Point n → ι → ℂ) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ e : ℂ →+* K,
      (∀ c ∈ D, e c = algebraMap ℂ K c) →
      Agree X V (fun i => q (fun p => X p i)) e := by
  classical
  let J := {P : MvPolynomial ι ℂ // ∀ p ∈ V, eval (X p) P = 0}
  let O := fun P : J => {x | eval x P.val ≠ 0}
  obtain ⟨T,hT,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable O
    (fun P => isOpen_ne_fun (eval_cont P.val) continuous_const)
  let D := ⋃ P ∈ T, P.val.coeff '' (↑P.val.support)
  refine ⟨D,hT.biUnion (fun P _ => ((Finset.finite_toSet _).image _).countable),?_⟩
  intro e he t ht P hP
  by_contra hne
  have hm : t ∈ ⋃ r, O r := mem_iUnion.mpr ⟨⟨P,hP⟩,hne⟩
  rw [← hcover] at hm
  obtain ⟨r,hr⟩ := mem_iUnion.mp hm
  obtain ⟨hr,ht'⟩ := mem_iUnion.mp hr
  apply ht'
  apply ht r.val
  have hz := hq.1 _ r.property
  rw [q_eval,aeval_eq_eval₂Hom] at hz
  refine Eq.trans ?_ hz
  change eval₂ e _ _ = eval₂ _ _ _
  rw [eval₂_eq,eval₂_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [he _ (mem_iUnion₂.mpr ⟨r,hr,mem_image_of_mem _ hj⟩)]

omit [Algebra ℂ K] in
theorem realize_e (e : ℂ →+* K) (z : ι → K) (P : MvPolynomial ι ℂ)
    (hP : eval₂Hom e z P ≠ 0) :
    ∃ t : ι → ℂ, eval t P ≠ 0 ∧ ∀ Q : MvPolynomial ι ℂ, eval₂Hom e z Q = 0 → eval t Q = 0 := by
  let : Algebra ℂ K := e.toAlgebra
  exact realize z P hP
end EAC.ResultI
end
