module
public import WeightedSignedInitial15
public import Mathlib.RingTheory.Ideal.Height
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Weighted15
open Count.HP.Path.Relative.Slab
variable {K R L:Type} [Field K] [CommRing R] [IsDomain R] [Field L]
    [Algebra K R] [Algebra K L] {d:ℕ}

theorem no_intermediate_prime
    (θ:R→ₐ[K]L) (r:Fin d→R) (ind:AlgebraicIndependent K (θ∘r))
    (bound:∀m (z:Fin m→R),AlgebraicIndependent K z→m≤d+1)
    (Q:Ideal R) (prime:Q.IsPrime) (lt:Q<RingHom.ker θ.toRingHom) : Q=⊥ := by
  classical
  by_contra qn
  obtain ⟨x,xQ,xn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot qn
  obtain ⟨y,yp,yq⟩ := SetLike.exists_of_lt lt
  let ε := Ideal.Quotient.mkₐ K Q
  let ψ := Ideal.Quotient.liftₐ Q θ (fun a ha=>lt.le ha)
  have hu : AlgebraicIndependent K (ψ ∘ (ε ∘ r)) := by
    change AlgebraicIndependent K (θ ∘ r)
    exact ind
  have hker : ψ (ε y)=0 := yp
  have ey : ε y≠0 := fun hy=>yq (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  have ext := (extend_at_kernel ψ (ε ∘ r) hu ey hker).comp _ (finSuccEquiv d).injective
  have imposs := cut_dimension ε Ideal.Quotient.mk_surjective xn
      (Ideal.Quotient.eq_zero_iff_mem.mpr xQ) bound _ ext
  omega

/-- Independent d-dimensional residue on a total space of transcendence
degree at most d+1 identifies the center as an actual generic component
of t=0, and identifies its prime as height one. No smoothness or
normality of the total space is required for this part. -/
theorem actual_center (θ:R→ₐ[K]L) (t:R) (ht:t≠0) (zt:θ t=0)
    (r:Fin d→R) (ind:AlgebraicIndependent K (θ∘r))
    (bound:∀m (z:Fin m→R),AlgebraicIndependent K z→m≤d+1) :
    let P:=RingHom.ker θ.toRingHom
    P∈(Ideal.span {t}).minimalPrimes ∧ P.height=1 := by
  classical
  let P := RingHom.ker θ.toRingHom
  haveI hp : P.IsPrime := RingHom.ker_isPrime _
  have tp : t∈P:=zt
  have nz : P≠⊥ := fun h=>ht (Ideal.mem_bot.mp (h ▸ tp))
  have no (Q:Ideal R) (prime:Q.IsPrime) (lt:Q<P) : Q=⊥ :=
    no_intermediate_prime θ r ind bound Q prime lt
  refine ⟨⟨⟨hp,Ideal.span_le.mpr (Set.singleton_subset_iff.mpr tp)⟩,?_⟩,?_⟩
  · intro Q hQ le
    by_contra hn
    have lt : Q<P := lt_of_le_not_ge le hn
    have tq:=hQ.2 (Ideal.mem_span_singleton_self t)
    exact ht (Ideal.mem_bot.mp ((no Q hQ.1 lt) ▸ tq))
  · apply le_antisymm
    · apply (Ideal.height_le_iff (n:=1)).mpr
      intro q prime lt
      rw [no q prime lt]
      simp [Ideal.height_eq_zero_iff_eq_bot.mpr (rfl : (⊥:Ideal R)=⊥)]
    · exact Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr nz)

end EAC.ResultI.Weighted15
end
