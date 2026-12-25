import IUGregoryActualNamedWitnessCoordinatePull
import IUGregoryActualBankAndBooleanValue

namespace InvariantsUniversality.GregoryFragment
open Set Function
open InvariantsUniversality.GregoryCollapse.NamedClosedWitness
open InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

private theorem gregory_bankTrue_top (V : ℕ→ℕ→B) :
    enumerationBooleanValue V bankTrue=⊤ := by
  change (enumerationBooleanValue V (bankAnd (.atom 0 0 false) (.atom 0 0 true)))ᶜ=⊤
  rw [bankAnd_booleanValue_exact]
  simp [enumerationBooleanValue]

/-- The fixed total Borel selector is realized by its exact numerical
fibres. Its Bool evaluations form a genuine normalized digit partition
under the very same name V. -/
noncomputable def namedCodeSelector (V : ℕ→ℕ→B) (sel : ValueList→Baire)
    (fibre : ℕ→ℕ→EnumerationTest)
    (read : ∀ i k q,(fibre i k).eval q↔sel q i=k) : DigitPartition B where
  digit i k := enumerationBooleanValue V (fibre i k)
  total := by
    intro i
    rw [←enumerationExists_value]
    have eq : ∀ q,(enumerationExists (fibre i)).eval q↔bankTrue.eval q := by
      intro q
      exact ⟨fun _=>bankTrue_eval q,fun _=>
        (enumerationExists_read _ _).mpr ⟨sel q i,(read _ _ _).mpr rfl⟩⟩
    exact (enumerationBoolean_ext V _ _ eq).trans (gregory_bankTrue_top V)
  unique := by
    intro i k l ne
    apply disjoint_iff_inf_le.mpr
    have eq : ∀ q,(bankAnd (fibre i k) (fibre i l)).eval q↔(EnumerationTest.neg bankTrue).eval q := by
      intro z
      rw [bankAnd_eval,read,read]
      constructor
      · rintro ⟨hk,hl⟩
        exact (ne (hk.symm.trans hl)).elim
      · intro no
        exact (no (bankTrue_eval z)).elim
    have h := enumerationBoolean_ext V _ _ eq
    rw [bankAnd_booleanValue_exact] at h
    change _=(enumerationBooleanValue V bankTrue)ᶜ at h
    rw [gregory_bankTrue_top,compl_top] at h
    exact h.le

/-- A coded selector that is correct on a Borel guard yields a genuine
Boolean witness naming its literal original output on that guard. No
classifier-code substitution is assumed to preserve an analytic truth
value: both reads are checked by their actual countable Borel covers. -/
theorem joinedWitness_of_coded_selector (V : ℕ→ℕ→B) (sel : ValueList→Baire)
    (fibre : ℕ→ℕ→EnumerationTest) (read : ∀ i k q,(fibre i k).eval q↔sel q i=k)
    (guard c : EnumerationTest) (R : ValueList→Baire→Prop)
    (hC : ∀ q,c.eval q↔R (evenRead q) (decodeJoinedWitness (oddRead q)))
    (selector : ∀ q,guard.eval q→R q (sel q))
    (top : enumerationBooleanValue V guard=⊤) :
    enumerationBooleanValue (joinedWitnessName V (namedCodeSelector V sel fibre read)) c=⊤ := by
  let W := namedCodeSelector V sel fibre read
  let A := enumerationBooleanCovers V guard
  let F := ⋃ i : ℕ,⋃ k : ℕ,enumerationBooleanCovers V (fibre i k)
  let D := A∪F
  have count : D.Countable := (enumerationBooleanCovers_countable _ _).union
    (countable_iUnion fun i=>countable_iUnion fun k=>enumerationBooleanCovers_countable V (fibre i k))
  have covers : ∀ U∈D,sSup U=⊤ := by
    intro U hU
    rcases hU with hA|hF
    · exact enumerationBooleanCovers_top _ _ hA
    · obtain ⟨i,h⟩ := mem_iUnion.mp hF
      obtain ⟨k,h⟩ := mem_iUnion.mp h
      exact enumerationBooleanCovers_top V (fibre i k) h
  apply enumerationBooleanValue_top_of_reads (joinedWitnessName V W) c D count covers
  intro S meets
  let x := booleanReadEnumeration S V
  let q := booleanReadEnumeration S (joinedWitnessName V W)
  have old : guard.eval x := by
    apply (enumerationBoolean_read V guard S (fun U h=>meets U (Or.inl h))).mp
    rw [top]
    exact S.one
  have ev : evenRead q=x := joinedWitness_even_read V W S
  have decode : decodeJoinedWitness (oddRead q)=sel x := by
    funext i
    let k := sel x i
    have respects : S.respects (enumerationBooleanCovers V (fibre i k)) := by
      intro U h
      exact meets U (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨k,h⟩⟩))
    have hit : W.digit i k∈S.yes :=
      (enumerationBoolean_read V (fibre i k) S respects).mpr ((read i k x).mpr rfl)
    exact joinedWitness_odd_read_exact V W S hit
  apply (hC q).mpr
  rw [ev,decode]
  exact selector x old

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.joinedWitness_of_coded_selector
