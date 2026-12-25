import IUGregoryNamedFairTapeStock
import IUGregoryConditionalAdmissibleExpansion

open Set Function Filter
open scoped Classical
universe u v w

namespace InvariantsUniversality.GregoryFragment
namespace NamedCommitment
variable {D : Type u} {P : SubformulaFragment} {red : TapeReduct.{u}} {R : RelationTape D}
variable {Legal : (n : ℕ) → Set (Formula n) → Prop}
local notation "State" => NamedCommitment P red R Legal

/-- A saturation request is completed either by a single actual named
witness for one entire indexed type, or by a single reflected
admissible cut blocking all choices in the eventual old reduct. -/
def TestServed (A : State) {B : SubformulaFragment} {n : ℕ} {J : Type v} {C : Type w}
    (Q : UniformSaturationTest B n J C) (t : Fin n→D) : Prop :=
  (∃ j a, ∀ p∈Q.types j, A.Forces p (Fin.snoc t a)) ∨
  ∃ c, ∀ I : RelationTape D, red D I=R → theoryRealizes A.theory I A.names →
    ¬∃ j a, theoryRealizes (Q.slices c j) I (Fin.snoc t a)

/-- A negative response need not hold in the changing provisional
models. It is used only after the final model is known to realize the
stage theory and to have exactly the supplied original base reduct. -/
theorem readings_saturation (H : ℕ→State) (M : ∀ i,(H i).Reading)
    (hH : ∀ ⦃i j⦄, i≤j→(H j).Refines (H i)) (B : SubformulaFragment)
    (hc : (readings H M).Coherent atTop B)
    (hLang : ∀ i, (H i).theory ⊆ B.formulas (H i).width)
    (hBase : red D ((readings H M).finalTape atTop)=R)
    {n : ℕ} {J : Type v} {C : Type w} (Q : UniformSaturationTest B n J C)
    (hTypes : ∀ j,Q.types j ⊆ B.formulas (n+1))
    (hJob : ∀ t, ∃ i,(H i).TestServed Q t) :
    Q.holds ((readings H M).finalTape atTop) := by
  intro t hLocal
  obtain ⟨i,hi|⟨c,hcBad⟩⟩ := hJob t
  · obtain ⟨j,a,h⟩ := hi
    refine ⟨j,a,fun p hp=>?_⟩
    refine ((readings H M).realize_finalTape_iff_truth atTop B hc p (hTypes j hp) _).mpr ?_
    exact readings_truth H M hH (h p hp)
  · exact (hcBad _ hBase (readings_keeps_stage H M hH B hc hLang i) (hLocal c)).elim

/-- The actual shifted relation addresses for the seed expansion;
a solved old atom includes the negative demand when its base test
is false, including on tuples with repetitions. -/
def OldAtomSolved (A : State) (k l : ℕ) (t : Fin k→D) : Prop :=
  let p : Formula k := .relation (k:=k) (l+5) id
  (R k l t → A.Forces p t) ∧ (¬R k l t → A.Forces p.neg t)

theorem readings_base_exact
    (H : ℕ→NamedCommitment P finitePairBaseReduct R Legal)
    (M : ∀ i,(H i).Reading)
    (hH : ∀ ⦃i j⦄, i≤j→(H j).Refines (H i))
    (hJobs : ∀ k l t, ∃ i,(H i).OldAtomSolved k l t) :
    finitePairBaseReduct D ((readings H M).finalTape atTop)=R := by
  funext k l t
  apply propext
  obtain ⟨i,hiPos,hiNeg⟩ := hJobs k l t
  constructor
  · intro h
    by_contra hn
    have hN := readings_truth H M hH (hiNeg hn)
    have hP : (readings H M).truth atTop (.relation (k:=k) (l+5) id) t := h
    obtain ⟨_,hP',hN'⟩ := (hP.and hN).exists
    exact hN' hP'
  · intro h
    exact readings_truth H M hH (hiPos h)

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.readings_saturation
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.readings_base_exact
