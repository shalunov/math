module
public import WeightedGeometricContact16
public import WeightedPhysicalWindow15
public import WeightedComplexComponent15
public import StrictPureFibreJoin15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {A:Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

/-- Isolate the selected reduced component of the actual t=0 fibre by one
nonempty principal open. This retains central membership, including for
nearby analytic places returned by an étale chart of the whole family. -/
theorem isolate_component (t:A)(Q:Ideal A)(mn:Q∈(Ideal.span {t}).minimalPrimes):
    ∃f:A,f∉Q ∧ ∀ω:A→ₐ[ℂ]ℂ,ω t=0→ω f≠0→ω∈placeVariety Q:=by
  let F:=Ideal.span ({t}:Set A)
  letI:IsNoetherianRing A:=Algebra.FiniteType.isNoetherianRing ℂ A
  letI:Q.IsPrime:=mn.1.1
  let J:Type:={p:Ideal A//p∈F.minimalPrimes ∧ p≠Q}
  have fin:(F.minimalPrimes∩{p:Ideal A|p≠Q}).Finite:=F.finite_minimalPrimes_of_isNoetherianRing.inter_of_left _
  letI:Fintype J:=fin.fintype
  have witness (j:J):∃a∈j.val,a∉Q:=by
    by_contra! no
    have le:j.val≤Q:=no
    exact j.property.2 (le_antisymm le (mn.2 j.property.1.1 le))
  choose u hu nu using witness
  let f:=∏j,u j
  have nf:f∉Q:=by
    intro bad;obtain ⟨j,_,mem⟩:=Ideal.IsPrime.prod_mem_iff.mp bad;exact nu j mem
  refine ⟨f,nf,fun ω z ok=>?_⟩
  let H:=RingHom.ker ω.toRingHom
  letI:H.IsPrime:=RingHom.ker_isPrime _
  have le:F≤H:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr z)
  obtain ⟨P,pmin,pH⟩:=Ideal.exists_minimalPrimes_le le
  have eq:P=Q:=by
    by_contra ne
    let j:J:=⟨P,pmin,ne⟩
    apply ok;rw [show f=∏j,u j from rfl,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (pH (hu j))
  intro b hb;exact pH (eq ▸ hb)
end EAC.ResultI.Weighted15
end
