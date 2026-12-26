import IU311Omit

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryCollapse
open InvariantsUniversality.Chapter4.Interval1873Gregory
open IU311FiniteSymbols IU311MarkedBank IU311Omit
open scoped Classical IU311FiniteSymbols Topology

namespace IU311FiniteTests

def readPrefix (n : ℕ) (z : ValueList) : Fin n → Cantor := fun i => z i.val

theorem readPrefix_openQuotient (n : ℕ) : IsOpenQuotientMap (readPrefix n) := by
  change IsOpenQuotientMap (Prod.fst ∘ (actualArrayPrefixHomeo n).symm)
  exact isOpenQuotientMap_fst.comp (actualArrayPrefixHomeo n).symm.isOpenQuotientMap

theorem readPrefix_join {n : ℕ} (p : Fin n → Cantor) (z : ValueList) :
    readPrefix n (actualArrayPrefixJoin n (p,z)) = p := by
  ext i k
  change (if h : i.val < n then p ⟨i.val,h⟩ else z (i.val-n)) k = p i k
  rw [dite_eq_left i.isLt]

/-- The actual original good-section promise applies at every finite
injective list of already placed points, not just at one preselected tuple. -/
theorem genericAfterAnyBankedPrefix {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (p : Collared B) :
    ∃ x : ValueList, (∀ j, x ∈ U j) ∧ readPrefix p.val.width x = p.val.read := by
  let V (j : ℕ) : Set ValueList := {z | actualArrayPrefixJoin p.val.width (p.val.read,z) ∈ U j}
  have openDense (j : ℕ) : IsOpen (V j) ∧ Dense (V j) := B.good j p.val p.property
  have all : ∀ᶠ x : ValueList in residual ValueList, ∀ j, x ∈ V j :=
    eventually_countable_forall.mpr fun j =>
       residual_of_dense_open (openDense j).1 (openDense j).2
  obtain ⟨z,hz⟩ := (dense_of_mem_residual all).nonempty
  exact ⟨actualArrayPrefixJoin p.val.width (p.val.read,z),hz,readPrefix_join _ _⟩

/-- Put countably many ordinary finite-coordinate residual tests and an
arbitrary residual array test on a single actual supply. Every distinct
banked tuple meets its corresponding test, including tuples spanning
any of the slices. No new truth assumption on the chosen tuple is made. -/
theorem bank_with_finite_and_array_tests {J : Type} [Countable J]
    (m : J → ℕ) (G : ∀ j, Set (Fin (m j) → Cantor))
    (hG : ∀ j, G j ∈ residual (Fin (m j) → Cantor))
    {R : Set ValueList} (hR : R ∈ residual ValueList) :
    ∃ (U : ℕ → Set ValueList) (B : ActualThreeColumnBank U),
      (∀ z : ValueList, (∀ j, z ∈ U j) → z ∈ R) ∧
      ∀ (j : J) (p : Fin (m j) → Cantor), Injective p →
        (∀ i, ∃ a b, B.point a b = p i) → p ∈ G j := by
  have e : ∀ᶠ z : ValueList in residual ValueList, ∀ j, readPrefix (m j) z ∈ G j :=
    eventually_countable_forall.mpr fun j =>
      residual_preimage_of_openQuotientMap (readPrefix_openQuotient (m j)) (hG j)
  obtain ⟨U,B,pull⟩ := makeBankWith (Filter.inter_mem hR e)
  refine ⟨U,B,fun z good => (pull z good).1,?_⟩
  intro j p inj bank
  let q : Collared B := ⟨⟨m j,p,inj⟩,bank⟩
  obtain ⟨z,good,r⟩ := genericAfterAnyBankedPrefix B q
  have r' : readPrefix (m j) z = p := r
  exact r' ▸ (pull z good).2 j

end IU311FiniteTests

#print axioms IU311FiniteTests.readPrefix_openQuotient
#print axioms IU311FiniteTests.genericAfterAnyBankedPrefix
#print axioms IU311FiniteTests.bank_with_finite_and_array_tests
