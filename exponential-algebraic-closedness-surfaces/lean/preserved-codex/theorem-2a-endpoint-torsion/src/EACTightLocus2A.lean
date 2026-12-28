module
public import EACTightShift2A
public import RelativeTransfer14

/-!
# Theorem 2A. Relative coordinate tests on an actual complex locus

The point locus and its simultaneous numerator/denominator witnesses are
the public EAC RelativePointLocus14 and RelativeTransfer14 constructions.
All character powers are integral and may be negative.
-/
@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial EAC.ResultI EAC.ResultI.Count.HP.Path
open EAC.ResultI.Count.HP.Path.Relative
namespace EAC.Theorem2A

variable {ι K F L : Type} [Field K] [Field F] [Field L]
variable {n k d m : ℕ}

section rank

theorem indep_change [Algebra F K] [Algebra L K] {e : F ≃+* L}
    (he : (algebraMap L K).comp e.toRingHom = algebraMap F K) (v : ι → K) :
    AlgebraicIndependent F v ↔ AlgebraicIndependent L v := by
  have eq (P : MvPolynomial ι F) :
      aeval v (MvPolynomial.map e.toRingHom P) = aeval v P := by
    rw [aeval_eq_eval₂Hom,aeval_eq_eval₂Hom,eval₂Hom_map_hom,he]
  rw [algebraicIndependent_iff_injective_aeval,algebraicIndependent_iff_injective_aeval]
  constructor
  · intro h P Q hPQ
    obtain ⟨P,rfl⟩ := MvPolynomial.map_surjective e.toRingHom e.surjective P
    obtain ⟨Q,rfl⟩ := MvPolynomial.map_surjective e.toRingHom e.surjective Q
    rw [eq,eq] at hPQ
    exact congrArg _ (h hPQ)
  intro h P Q hPQ
  apply MvPolynomial.map_injective e.toRingHom e.injective
  exact h ((eq P).trans (hPQ.trans (eq Q).symm))

theorem trank_change [Algebra F K] [Algebra L K] {e : F ≃+* L}
    (he : (algebraMap L K).comp e.toRingHom = algebraMap F K) (S : Set K) :
    trank F S = trank L S := by
  let M := AlgebraicIndependent.matroid F K
  let N := AlgebraicIndependent.matroid L K
  have eq (B : Set K) : M.Indep B ↔ N.Indep B := indep_change he ((↑) : B → K)
  obtain ⟨B,hB⟩ := M.exists_isBasis S (by simp [M])
  obtain ⟨C,hC⟩ := N.exists_isBasis S (by simp [N])
  exact le_antisymm (hB.cardinalMk_eq_cRk.ge.trans
    (((eq B).mp hB.indep).cardinalMk_le_cRk_of_subset hB.subset))
    (hC.cardinalMk_eq_cRk.ge.trans
    (((eq C).mpr hC.indep).cardinalMk_le_cRk_of_subset hC.subset))

theorem trank_selection [Algebra F K] (v : ι → K) (d : ℕ) :
    (d : Cardinal) ≤ trank F (range v) ↔
      ∃ s : Fin d ↪ ι, AlgebraicIndependent F (v ∘ s) := by
  let M := AlgebraicIndependent.matroid F K
  constructor
  · intro h
    obtain ⟨B,hB⟩ := M.exists_isBasis (range v) (by simp [M])
    change (d : Cardinal) ≤ M.cRk (range v) at h
    rw [← hB.cardinalMk_eq_cRk, ← mk_fin] at h
    obtain ⟨u⟩ := (Cardinal.le_def _ _).mp h
    have hi : AlgebraicIndependent F ((↑) : B → K) := hB.indep
    have hh : ∀ i, ∃ j, v j = (u i).val := fun i => hB.subset (u i).property
    choose s hs using hh
    have hin : Function.Injective s := by
      intro i j he
      exact u.injective (Subtype.ext ((hs i).symm.trans (by rw [he,hs])))
    refine ⟨⟨s,hin⟩,?_⟩
    change AlgebraicIndependent F (fun i => v (s i))
    simp_rw [hs]
    exact hi.comp u u.injective
  rintro ⟨s,hs⟩
  have hi : M.Indep (range (v ∘ s)) := hs.to_subtype_range
  rw [← mk_fin, ← mk_range_eq _ hs.injective]
  exact hi.cardinalMk_le_cRk_of_subset (by rintro _ ⟨i,rfl⟩; exact ⟨s i,rfl⟩)

end rank

/-- Paired integer-row substitution in any overfield. -/
def fieldPair (A : Rows k n) (z : Coord n → K) : Coord k → K :=
  Sum.elim (fun i => ∑ j, (A i j : K)*z (.inl j))
    (fun i => ∏ j, z (.inr j)^(A i j))

theorem fieldPair_map (A : Rows k n) (p : Point n) (e : ℂ →+* K) :
    fieldPair A (e ∘ coords p) = e ∘ block A p := by
  funext i
  rcases i with i|i
  · simp [fieldPair,block,coords,pairMap,addMap,lin]
  simp [fieldPair,block,coords,pairMap,monMap,chi,map_zpow₀]

variable [Algebra ℂ K] {z : Coord n → K}

theorem pair_regular (hz : ∀ i, z (.inr i) ≠ 0) (A : Rows k n) (i : Coord k) :
    PairRegular z (fun p => block A p i) (fieldPair A z i) := by
  cases i with
  | inl i =>
    refine PairRegular.fsum Finset.univ (fun j => (A i j : K)*z (.inl j))
      (fun j p => (A i j : ℂ)*p.1 j) ?_
    intro j _
    have h := (PairRegular.c z (A i j : ℂ)).mul (PairRegular.var z (.inl j))
    simpa [coords] using h
  | inr i =>
    refine PairRegular.fprod Finset.univ (fun j => z (.inr j)^(A i j))
      (fun j p => p.2 j^(A i j)) ?_
    intro j _
    exact (PairRegular.var z (.inr j)).zpow (hz j) (fun p hp => hp j) _

theorem regular_tuple_polynomial (v : ι → K) (X : Point n → ι → ℂ)
    (hr : ∀ i, PairRegular z (fun p => X p i) (v i)) (P : MvPolynomial ι ℂ) :
    PairRegular z (fun p => eval (X p) P) (aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using PairRegular.c z c
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | mul_X a i ha => simpa only [map_mul,aeval_X,eval_X] using ha.mul (hr i)

theorem point_rank_iff (hz : ∀ i, z (.inr i) ≠ 0) (v : ι → K) (X : Point n → ι → ℂ)
    (hr : ∀ i, PairRegular z (fun p => X p i) (v i)) :
    AtLeast (pointLocus z) X d ↔ (d : Cardinal) ≤ trank ℂ (range v) := by
  rw [trank_selection]
  apply exists_congr
  intro s
  let Y := fun p i => X p (s i)
  have he (P : MvPolynomial (Fin d) ℂ) : aeval (v ∘ s) P = 0 ↔
      ∀ p ∈ pointLocus z, eval (Y p) P = 0 :=
    (regular_tuple_polynomial _ Y (fun i => hr (s i)) P).zero_iff hz
  constructor
  · intro h
    rw [algebraicIndependent_iff]
    intro P hP
    apply MvPolynomial.funext
    intro u
    rw [map_zero]
    exact h _ (poly_eval P) ((he P).mp hP) u
  intro h f hf hzero u
  obtain ⟨P,hP⟩ := as_polynomial hf
  simp_rw [hP] at hzero ⊢
  rw [algebraicIndependent_iff.mp h P ((he P).mpr hzero),map_zero]

variable {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem pair_nonzero (hc : ClosedG V) (hq : Generic V q) (A : Rows k n) (i : Fin k) :
    atPair q A (.inr i) ≠ 0 := by
  let f := fun p => block A p (.inr i)
  have hh := q_zero hq (f := f * f⁻¹) (g := 1) (fun p hp =>
    mul_inv_cancel₀ (mon_torus A (hc.1 p hp) i))
  rw [map_mul,map_one] at hh
  exact left_ne_zero_of_mul (hh ▸ one_ne_zero)

theorem eval_regular (hq : Generic V q) {P : Point n → Point k}
    (hP : ∀ p ∈ V, Torus (P p).2) {f : Point k → ℂ} {v : K}
    (hr : PairRegular (fun i => q (fun p => coords (P p) i)) f v) :
    v = q (fun p => f (P p)) := by
  obtain ⟨N,D,⟨hn,he⟩,hh⟩ := hr
  apply mul_right_cancel₀ hn
  rw [he,← q_eval q (fun p => coords (P p)) D,← q_eval q (fun p => coords (P p)) N,← map_mul]
  exact q_zero hq (fun p hp => (hh (P p) (hP p hp)).2.symm)

theorem fieldPair_comp (hc : ClosedG V) (hq : Generic V q) (A : Rows k n) (D : Rows m k) :
    fieldPair D (atPair q A) = atPair q (D*A) := by
  funext i
  refine (eval_regular hq (P := pairMap A) (fun p hp => mon_torus A (hc.1 p hp))
    (pair_regular (pair_nonzero hc hq A) D i)).trans ?_
  apply q_zero hq
  intro p hp
  change coords (pairMap D (pairMap A p)) i = coords (pairMap (D*A) p) i
  rw [pair_comp D A (hc.1 p hp)]

end EAC.Theorem2A
end
