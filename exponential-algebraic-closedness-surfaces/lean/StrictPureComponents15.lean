module
public import StrictRationalChowFamily14
public import Mathlib.RingTheory.IntegralClosure.GoingDown
@[expose] public section
noncomputable section
open Set Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {R B T S : Type} [CommRing R] [CommRing B] [CommRing T] [CommRing S]
/-- Base points with the same values on a finite Noether normalization cannot be properly
nested, so minimal primes of the individual fiber remain minimal in the normalized fiber. -/
theorem normalized_fibre_minimal [Algebra R B] [Algebra B S] [Algebra R S] [IsScalarTower R B S]
    [Algebra.IsIntegral R B] (m:Ideal B) [m.IsMaximal] (P:Ideal S)
    (hp:P∈(m.map (algebraMap B S)).minimalPrimes) :
    P∈((m.under R).map (algebraMap R S)).minimalPrimes := by
  letI : P.IsPrime:=hp.1.1
  have over : P.under B=m := Eq.symm <| (inferInstance : m.IsMaximal).eq_of_le (by exact Ideal.IsPrime.ne_top' (I:=P.under B)) (Ideal.map_le_iff_le_comap.mp hp.1.2)
  have inc : (m.under R).map (algebraMap R S)≤P := by
    rw [Ideal.map_le_iff_le_comap]
    change m.under R≤P.under R
    rw [←over,Ideal.under_under]
  refine ⟨⟨inferInstance,inc⟩,?_⟩
  rintro Q ⟨hQ,lo⟩ le
  letI : Q.IsPrime:=hQ
  have ub : Q.under B≤m := over ▸ Ideal.comap_mono le
  have eq : Q.under B=m := by
    by_contra ne
    have lt: (Q.under B).under R < m.under R := Ideal.IsIntegral.under_lt_under (ub.lt_of_ne ne)
    rw [Ideal.under_under] at lt
    exact (not_le_of_gt lt) (Ideal.map_le_iff_le_comap.mp lo)
  exact hp.2 ⟨hQ,Ideal.map_le_iff_le_comap.mpr eq.ge⟩ le

/-- Every component of the fiber of an integral extension over a normal relative
polynomial normalization dominates the affine d-space over the chosen base point. -/
theorem component_under [Algebra R T] [Algebra T S] [Algebra R S] [IsScalarTower R T S]
    [Algebra.HasGoingDown T S] (m:Ideal R) (p:Ideal T) [p.IsPrime]
    (ep:p=m.map (algebraMap R T)) (P:Ideal S) (hp:P∈(m.map (algebraMap R S)).minimalPrimes) :
    P.under T=p := by
  letI : P.IsPrime:=hp.1.1
  have pi:p≤P.under T := by
    rw [ep,Ideal.map_le_iff_le_comap]
    change m≤(P.under T).under R
    rw [Ideal.under_under]
    exact Ideal.map_le_iff_le_comap.mp hp.1.2
  obtain ⟨Q,le,hQ,over⟩:=Ideal.exists_ideal_le_liesOver_of_le (p:=p) (q:=P.under T) P pi
  have inc : m.map (algebraMap R S)≤Q := by
    rw [Ideal.map_le_iff_le_comap]
    change m≤Q.under R
    rw [←Ideal.under_under (B:=T) (𝔓:=Q),←Q.over_def p,ep]
    exact Ideal.le_comap_map
  have eq : P=Q := le_antisymm (hp.2 ⟨hQ,inc⟩ le) le
  exact eq ▸ (Q.over_def p).symm
end EAC.ResultI.Return14
end
