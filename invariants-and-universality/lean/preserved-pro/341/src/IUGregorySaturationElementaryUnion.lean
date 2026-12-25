import IUGregoryDirectedElementaryUnion
import IUGregoryFragmentPairTheory

open Set Function
open scoped Classical
universe u v w w'

namespace InvariantsUniversality.GregoryFragment

def Formula.cutConjunction {n : ℕ} (read : ℕ → Option (Formula n)) : Formula n :=
  .conjunction (fun j => (read j).getD .truthF)

theorem Formula.realize_cutConjunction {D : Type u} (R : RelationTape D) {n : ℕ}
    (read : ℕ → Option (Formula n)) (t : Fin n → D) :
    (Formula.cutConjunction read).realize R t ↔
      ∀ j p, read j = some p → p.realize R t := by
  change (∀ j, ((read j).getD .truthF).realize R t) ↔ _
  constructor
  · intro h j p e
    simpa only [e,Option.getD_some] using h j
  · intro h j
    cases e : read j with
    | none => simpa only [e,Option.getD_none] using (Formula.realize_truthF R t)
    | some p => simpa only [e,Option.getD_some] using h j p e

/-- One possibly indexed type demand, with arbitrary literal local subbanks.
The admissible case uses all A-finite subbanks. The accompanying existential
check must belong to the working fragment. Its syntax does not require
the underlying admissible set to contain an enumeration of the subbank. -/
structure UniformSaturationTest (P : SubformulaFragment) (n : ℕ)
    (J : Type w) (C : Type w') where
  types : J → Set (Formula (n+1))
  slices : C → J → Set (Formula (n+1))
  subbank : ∀ c j, slices c j ⊆ types j
  check : C → J → Formula n
  check_mem : ∀ c j, check c j ∈ P.formulas n

/-- The semantic interpretation of the actual chosen test formula.
For an admissible set conjunction this uses its actual set of conjuncts,
not an internal enumeration. -/
def UniformSaturationTest.ExactRead {P : SubformulaFragment} {n : ℕ}
    {J : Type w} {C : Type w'} (Q : UniformSaturationTest P n J C) : Prop :=
  ∀ (D : Type u) (R : RelationTape D) (t : Fin n → D) c j,
    (Q.check c j).realize R t ↔
      ∃ a, ∀ p ∈ Q.slices c j, p.realize R (Fin.snoc t a)

/-- Covers both Ressayre clauses with their finite parameter tuple:
use a singleton for the first, and the actual A-finite index set for
the second. It uses one common local witness within each selected slice. -/
def UniformSaturationTest.holds {D : Type u} {P : SubformulaFragment} {n : ℕ}
    {J : Type w} {C : Type w'} (Q : UniformSaturationTest P n J C) (R : RelationTape D) : Prop :=
  ∀ t : Fin n → D,
    (∀ c, ∃ j a, ∀ p ∈ Q.slices c j, p.realize R (Fin.snoc t a)) →
      ∃ j a, ∀ p ∈ Q.types j, p.realize R (Fin.snoc t a)

namespace DirectedFragmentTower

variable {I : Type v} {D : Type u} [Preorder I] {P : SubformulaFragment}

theorem tuple_into_stage (T : DirectedFragmentTower I D P) (i₀ : I)
    (hdir : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) {n : ℕ} (t : Fin n → T.carrier) :
    ∃ (i : I) (s : Fin n → T.domains i), T.into i ∘ s = t := by
  have hx (a : Fin n) : ∃ i, (t a).val ∈ T.domains i := mem_iUnion.mp (t a).property
  choose f hf using hx
  have boundedFinite (V : Finset (Fin n)) : ∃ i, ∀ a ∈ V, f a ≤ i := by
    induction V using Finset.induction_on with
    | empty => exact ⟨i₀,by simp⟩
    | @insert a V _ ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨j,haj,hij⟩ := hdir (f a) i
      refine ⟨j,fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact haj
      · exact (hi b hb).trans hij
  obtain ⟨i,hi⟩ := boundedFinite Finset.univ
  refine ⟨i,fun a => ⟨(t a).val,T.mono (hi a (Finset.mem_univ _)) (hf a)⟩,?_⟩
  funext a
  exact Subtype.ext rfl

/-- Both admissible saturation clauses pass to an elementary directed
union, using one stage for the full finite parameter tuple, not a new
stage depending on the chosen formula or index. -/
theorem union_preserves_uniformSaturation (T : DirectedFragmentTower I D P) (i₀ : I)
    (hdir : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) {n : ℕ}
    {J : Type w} {C : Type w'} (Q : UniformSaturationTest P n J C)
    (hre : Q.ExactRead.{u}) (hsat : ∀ i, Q.holds (T.tape i))
    (hsub : ∀ j, Q.types j ⊆ P.formulas (n+1)) :
    Q.holds T.unionTape := by
  intro t h
  obtain ⟨i,s,hs⟩ := T.tuple_into_stage i₀ hdir t
  have l : ∀ c, ∃ j a, ∀ p ∈ Q.slices c j, p.realize (T.tape i) (Fin.snoc s a) := by
    intro c
    obtain ⟨j,a,hj⟩ := h c
    have htest := (hre _ T.unionTape t c j).mpr ⟨a,hj⟩
    refine ⟨j,(hre _ (T.tape i) s c j).mp ?_⟩
    exact (T.realize_union hdir _ (Q.check_mem c j) i s).mpr (hs.symm ▸ htest)
  obtain ⟨j,b,hb⟩ := hsat i s l
  refine ⟨j,T.into i b,fun p hp => ?_⟩
  have eq : T.into i ∘ Fin.snoc s b = Fin.snoc t (T.into i b) := by
    funext a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · simp [Function.comp_apply]
    · simpa only [Function.comp_apply,Fin.snoc_castSucc] using congrFun hs a
  exact eq ▸ (T.realize_union hdir p (hsub j hp) i _).mp (hb p hp)

end DirectedFragmentTower
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_cutConjunction
#print axioms InvariantsUniversality.GregoryFragment.DirectedFragmentTower.union_preserves_uniformSaturation
