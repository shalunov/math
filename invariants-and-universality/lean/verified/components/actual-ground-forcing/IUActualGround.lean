import IUFragment
import IUGroundProducer

/-!
# Ground forcing on one fixed stage

This is the entry point for the table construction. The model hypothesis is
satisfaction of twelve fixed first-order sentences, listed in IUFragment.
Transitivity and the internal order are part of P. A filter is supplied.
Neither countability nor an enumeration is used in the atomic arguments.
-/

set_option autoImplicit false

namespace IUActualGroundForcing

universe u

variable {M : ZFSet.{u}} (P : InternalForcing M) (hM : ModelsGround M)
    {G H : Set P.Conditions}

include hM

theorem ground_atomic_eq (hG : Generic P G) {σ τ : ZFSet.{u}}
    (hσ : σ ∈ M) (hτ : τ ∈ M) :
    val P G σ = val P G τ ↔ ∃ q ∈ G, AtomicForcesEq P q σ τ :=
  atomic_eq_iff P (hM.decisionFragment P) hG hσ hτ

theorem ground_atomic_mem (hG : Generic P G) {σ τ : ZFSet.{u}}
    (hσ : σ ∈ M) (hτ : τ ∈ M) :
    val P G σ ∈ val P G τ ↔ ∃ q ∈ G, AtomicForcesMem P q σ τ :=
  atomic_mem_iff P (hM.decisionFragment P) hG hσ hτ

/-- The table is fixed in the ground before the filter is chosen. -/
theorem ground_table {τ : ZFSet.{u}} (hτ : τ ∈ M) :
    groundMembershipTable P τ ∈ M ∧
    groundMembershipTable P τ ⊆ ZFSet.prod P.carrier P.carrier ∧
    ∀ G : Set P.Conditions, Generic P G → ∀ p : P.Conditions,
      p.val ∈ val P G τ ↔ ∃ q ∈ G, ZFSet.pair p.val q.val ∈ groundMembershipTable P τ :=
  ⟨groundMembershipTable_mem P (hM.tableFragment P) hτ, groundMembershipTable_subset P τ,
    fun _ hG => groundMembershipTable_iff P (hM.decisionFragment P) hG hτ⟩

theorem same_extension_reader (hG : Generic P G) (hH : Generic P H)
    (e : extension P G = extension P H) :
    filterSet P H ∈ extension P G ∧
    ∃ τ ∈ M, HereditaryName P τ ∧ filterSet P H = val P G τ ∧
      groundMembershipTable P τ ∈ M ∧ readTable P (groundMembershipTable P τ) G = H := by
  obtain ⟨τ,ht,hn,hv⟩ := sameExtension_name P (hM.checkFragment P) hH e
  refine ⟨filterSet_mem_of_sameExtension P (hM.checkFragment P) hH e, τ,ht,hn,hv,
    (ground_table P hM ht).1, ?_⟩
  rw [readTable_val P (hM.decisionFragment P) hG ht, ← hv]
  exact Set.ext fun p => mem_filterSet P H p

/-- A single enumerated family of total Borel maps works for every pair
of generic filters on this stage. A supplied filter ensures nonemptiness.
The model countability hypothesis is local to this corollary. -/
theorem countable_ground_readers [Countable ↥M] (hG : Generic P G) :
    ∃ e : ℕ → P.Conditions, Function.Surjective e ∧
      (Set.range fun T : GroundTable P => readTape P e T.val).Countable ∧
      (∀ T : GroundTable P,
        @Measurable _ _ (borel (ℕ → Bool)) (borel (ℕ → Bool)) (readTape P e T.val)) ∧
      ∀ U V : Set P.Conditions, Generic P U → Generic P V → extension P U = extension P V →
        ∃ T : GroundTable P, readTape P e T.val (setTape P e U) = setTape P e V := by
  let := countable_conditions P
  let := countable_groundTable P
  obtain ⟨e, onto⟩ := exists_numbering P hG
  exact ⟨e, onto, countable_readTape P e, fun T => borel_readTape P e T.val,
    fun _ _ hU hV h => sameExtension_readTape P (hM.tableFragment P) hU hV h e onto⟩

end IUActualGroundForcing
