import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Cardinal and cofinality bounds for Boolean-valued graphs

Each entry of a graph is a Boolean value. Below *any* condition forcing
single-valuedness, the countable chain condition bounds each row's set of
possible outputs. This gives Boolean equalities for arbitrary graphs, with
no initial assumption that a graph is forced to be a function.
-/

namespace FixedCardinal

open Cardinal

universe u

variable {B I J : Type u} [CompleteBooleanAlgebra B]

/-- Boolean value of uniqueness of output. Partial functions are allowed. -/
def functionalValue (R : I → J → B) : B :=
  ⨅ i, ⨅ j, ⨅ k, ⨅ (_ : j ≠ k), (R i j ⊓ R i k)ᶜ

/-- Boolean value of every target being hit. -/
def surjectiveValue (R : I → J → B) : B :=
  ⨅ j, ⨆ i, R i j

/-- Boolean value of the range meeting every final segment. -/
def cofinalValue [Preorder J] (R : I → J → B) : B :=
  ⨅ j, ⨆ p : I × {k : J // j ≤ k}, R p.1 p.2.val

/-- Ground set of outputs a row can attain below a condition. -/
def possibleRow (b : B) (R : I → J → B) (i : I) : Set J :=
  {j | b ⊓ R i j ≠ ⊥}

private theorem positive_meet_of_le_join {b : B} (hb : b ≠ ⊥)
    {f : I → B} (hle : b ≤ ⨆ i, f i) : ∃ i, b ⊓ f i ≠ ⊥ := by
  by_contra hn
  have hd : Disjoint b (⨆ i, f i) :=
    disjoint_iSup_iff.mpr fun i => disjoint_iff.mpr <| Classical.byContradiction
      fun hi => hn ⟨i, hi⟩
  exact hb (hd.eq_bot_of_le hle)

variable (hccc : ∀ (A : Type u) (f : A → B), (∀ a, f a ≠ ⊥) →
  (∀ a c, a ≠ c → Disjoint (f a) (f c)) → Countable A)

include hccc

/-- Localize the entries of a single row by the condition forcing
functionality. Distinct possible outputs give disjoint nonzero elements. -/
theorem ccc_row_countable (R : I → J → B) {b : B} (hb : b ≤ functionalValue R)
    (i : I) : Countable (possibleRow b R i) := by
  refine hccc _ (fun j => b ⊓ R i j.val) (fun j => j.property) ?_
  intro j k hne
  have hval : j.val ≠ k.val := fun h => hne (Subtype.ext h)
  have hdis : b ≤ (R i j.val ⊓ R i k.val)ᶜ :=
    le_iInf_iff.mp (le_iInf_iff.mp (le_iInf_iff.mp (le_iInf_iff.mp hb i)
      j.val) k.val) hval
  rw [disjoint_iff, ← inf_inf_distrib_left]
  exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp hdis)

/-- Even below a condition, the possible range has cardinal at most the
size of the domain times the countable cardinal. -/
theorem ccc_range_bound (R : I → J → B) {b : B} (hb : b ≤ functionalValue R) :
    #(⋃ i, possibleRow b R i) ≤ #I * ℵ₀ := by
  refine (mk_iUnion_le _).trans (mul_le_mul_right (ciSup_le' fun i => ?_) _)
  have := ccc_row_countable hccc R hb i
  exact mk_le_aleph0

/-- No condition can make a smaller ground set map onto an uncountable
larger ground set by a single-valued graph. -/
theorem ccc_no_collapse (hIJ : #I < #J) (hJ : ℵ₀ < #J) (R : I → J → B) :
    functionalValue R ⊓ surjectiveValue R = ⊥ := by
  let b := functionalValue R ⊓ surjectiveValue R
  by_contra hb
  have hs : b ≤ surjectiveValue R := inf_le_right
  have hu : (⋃ i, possibleRow b R i) = Set.univ := by
    refine Set.eq_univ_of_forall fun j => ?_
    obtain ⟨i, hi⟩ := positive_meet_of_le_join hb (le_iInf_iff.mp hs j)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hsmall := ccc_range_bound hccc R (b := b) inf_le_left
  rw [hu, mk_univ] at hsmall
  exact (Cardinal.mul_lt_of_lt hJ.le hIJ hJ).not_ge hsmall

/-- For a preorder of uncountable cofinality, no condition can force a
cofinal map from a ground set smaller than that cofinality. -/
theorem ccc_no_cofinal [Preorder J] (hIJ : #I < Order.cof J)
    (hJ : ℵ₀ < Order.cof J) (R : I → J → B) :
    functionalValue R ⊓ cofinalValue R = ⊥ := by
  let b := functionalValue R ⊓ cofinalValue R
  by_contra hb
  have hs : b ≤ cofinalValue R := inf_le_right
  have hr : IsCofinal (⋃ i, possibleRow b R i) := by
    intro j
    obtain ⟨⟨i, k⟩, hi⟩ := positive_meet_of_le_join hb (le_iInf_iff.mp hs j)
    exact ⟨k.val, Set.mem_iUnion.mpr ⟨i, hi⟩, k.property⟩
  have hsmall := ccc_range_bound hccc R (b := b) inf_le_left
  exact (Cardinal.mul_lt_of_lt hJ.le hIJ hJ).not_ge ((Order.cof_le hr).trans hsmall)

/-- Specialization to every ordinal of uncountable cofinality. -/
theorem ccc_no_cofinal_ordinal {o : Ordinal.{u}} (hIo : #I < o.cof)
    (ho : ℵ₀ < o.cof) (R : I → o.ToType → B) :
    functionalValue R ⊓ cofinalValue R = ⊥ :=
  ccc_no_cofinal hccc (by rwa [Ordinal.cof_toType]) (by rwa [Ordinal.cof_toType]) R

end FixedCardinal
