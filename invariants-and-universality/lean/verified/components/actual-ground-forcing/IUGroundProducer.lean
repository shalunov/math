import IUValuation
import IUTable
import IUGroundRead

/-!
# Actual ground membership tables

All equations use the same carrier, order, ground and genericity predicate.
Only the tape presentation needs an enumeration. No genericity predicate
occurs in the definition of a readout.
-/

set_option autoImplicit false

namespace IUActualGroundForcing

universe u
open ZFSet

variable {M : ZFSet.{u}} (P : InternalForcing M) {G H : Set P.Conditions}

theorem ground_subset_extension (B : CheckFragment M) (hG : Generic P G) :
    M ⊆ extension P G := by
  intro x hx
  exact (mem_extension P G x).mpr ⟨_, checkName_mem P B hx, hereditary_checkName P x,
    (val_checkName P G hG.nonempty x).symm⟩

theorem filterSet_mem_extension (B : CheckFragment M) (hG : Generic P G) :
    filterSet P G ∈ extension P G :=
  (mem_extension P G _).mpr ⟨_, genericName_mem P B, hereditary_genericName P,
    (val_genericName P G hG.nonempty).symm⟩

theorem filterSet_mem_of_sameExtension (B : CheckFragment M) (hH : Generic P H)
    (e : extension P G = extension P H) : filterSet P H ∈ extension P G := by
  rw [e]
  exact filterSet_mem_extension P B hH

/-- Every checked condition can be read from the table of its target name. -/
theorem groundMembershipTable_iff (B : DecisionFragment M) (hG : Generic P G)
    {τ : ZFSet.{u}} (hτ : τ ∈ M) (p : P.Conditions) :
    p.val ∈ val P G τ ↔ ∃ q ∈ G, pair p.val q.val ∈ groundMembershipTable P τ := by
  have hp := P.down P.carrier_mem p.property
  have truth := atomic_mem_iff P B hG (checkName_mem P B.toCheckFragment hp) hτ
  rw [val_checkName P G hG.nonempty] at truth
  simp only [mem_groundMembershipTable, truth]

theorem readTable_val (B : DecisionFragment M) (hG : Generic P G)
    {τ : ZFSet.{u}} (hτ : τ ∈ M) :
    readTable P (groundMembershipTable P τ) G = {p | p.val ∈ val P G τ} :=
  Set.ext fun p => (groundMembershipTable_iff P B hG hτ p).symm

theorem sameExtension_name (B : CheckFragment M) (hH : Generic P H)
    (e : extension P G = extension P H) :
    ∃ τ ∈ M, HereditaryName P τ ∧ filterSet P H = val P G τ :=
  (mem_extension P G _).mp (filterSet_mem_of_sameExtension P B hH e)

/-- The source name and the very table constructed from it are retained. -/
theorem sameExtension_table (B : TableFragment M) (hG : Generic P G) (hH : Generic P H)
    (e : extension P G = extension P H) :
    ∃ τ ∈ M, HereditaryName P τ ∧ groundMembershipTable P τ ∈ M ∧
      ∀ p : P.Conditions, p ∈ H ↔ ∃ q ∈ G, pair p.val q.val ∈ groundMembershipTable P τ := by
  obtain ⟨τ,hτ,hn,he⟩ := sameExtension_name P B.toCheckFragment hH e
  refine ⟨τ,hτ,hn,groundMembershipTable_mem P B hτ,fun p => ?_⟩
  rw [← groundMembershipTable_iff P B.toDecisionFragment hG hτ, ← he, mem_filterSet]

theorem sameExtension_readTable (B : TableFragment M) (hG : Generic P G) (hH : Generic P H)
    (e : extension P G = extension P H) :
    ∃ T : GroundTable P, readTable P T.val G = H := by
  obtain ⟨τ,_,_,hT,h⟩ := sameExtension_table P B hG hH e
  exact ⟨⟨_,hT,groundMembershipTable_subset P τ⟩,Set.ext fun p => (h p).symm⟩

theorem sameExtension_readTape (B : TableFragment M) (hG : Generic P G) (hH : Generic P H)
    (e : extension P G = extension P H) (number : ℕ → P.Conditions)
    (onto : Function.Surjective number) :
    ∃ T : GroundTable P, readTape P number T.val (setTape P number G) = setTape P number H := by
  obtain ⟨T,hT⟩ := sameExtension_readTable P B hG hH e
  exact ⟨T, by rw [readTape_setTape P number onto, hT]⟩

end IUActualGroundForcing
