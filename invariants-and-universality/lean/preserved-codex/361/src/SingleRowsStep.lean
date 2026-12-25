import RowModes

namespace SingleRows
open FirstOrder Filter MeasureTheory Ordinal

variable {L : Language.{0,0}} {M : Rows → L.Structure ℕ}
  {r : Sense} {s : Symmetry} {a : Set ℕ}

theorem iso_equivalence (M : Rows → L.Structure ℕ) : Equivalence (isoRows M) := by
  constructor
  · exact fun x => ⟨@Language.Equiv.refl _ ℕ (M x)⟩
  · rintro x y ⟨e⟩
    exact ⟨@Language.Equiv.symm _ ℕ ℕ (M x) (M y) e⟩
  · rintro x y z ⟨e⟩ ⟨f⟩
    exact ⟨@Language.Equiv.comp _ ℕ ℕ (M x) (M y) ℕ (M z) f e⟩

variable [∀ k, Countable (L.Functions k)] [∀ k, Countable (L.Relations k)]

/-- Fix a before choosing ξ. Only the graph of typeEq goes into §2.3.2. -/
theorem mask_test (step : BorelStep r s a) (m : Reading M) (inv : Invariant s (isoRows M))
    (one : ∀ i ∈ a, Invisible r.pairs (isoRows M) {i}) :
    ∃ ξ : Ordinal.{0}, ξ < ω₁ ∧ Invisible r.pairs (testRows M ξ) a ∧
      (Invisible r.pairs (testRows M ξ) a ↔ Invisible r.pairs (isoRows M) a) := by
  obtain ⟨ξ,hξ,_,_,_,sub,descend,hp,hc⟩ := masked_comparison m a pairLaw
  have count : (Set.Iic ξ).Countable :=
    (Cardinal.countable_Iio_of_lt_omega_one ((Cardinal.isSuccLimit_omega 1).succ_lt hξ)).mono
      fun β (h : β ≤ ξ) => show β < Order.succ ξ from Order.lt_succ_iff.mpr h
  obtain ⟨graph,F,mF,cF⟩ := fixed_depth (L := L) ξ count
  obtain ⟨g,mg,cg⟩ := tree_tape mF
  let := table_standard L
  refine ⟨ξ,hξ,?_,?_⟩
  · exact step (Table L) (tables L ∘ M) (typeEq L ξ) m (typeEq_equivalence ξ count) graph
      ⟨g,mg,fun u v => (cF u v).trans (cg u v)⟩ (inv.mono sub)
      (fun i hi => descend _ i (one i hi))
  · cases r with
    | category => exact hc
    | probability => exact hp

theorem single_rows (step : BorelStep r s a) (m : Reading M) (inv : Invariant s (isoRows M)) :
    Invisible r.pairs (isoRows M) a ↔ ∀ i ∈ a, Invisible r.pairs (isoRows M) {i} := by
  constructor
  · exact fun h _ hi => r.down (iso_equivalence M) (Set.singleton_subset_iff.mpr hi) h
  · intro one
    obtain ⟨_,_,agree,reflect⟩ := mask_test step m inv one
    exact reflect.mp agree

theorem resampling_ideal (step : ∀ a, BorelStep r s a) (m : Reading M)
    (inv : Invariant s (isoRows M)) :
    {a | Invisible r.pairs (isoRows M) a} =
      𝒫 {i | Invisible r.pairs (isoRows M) {i}} :=
  Set.ext fun a => (single_rows (step a) m inv).trans
    ⟨fun h _ hi => h _ hi, fun h _ hi => h hi⟩

/-- A Borel subset of actual successes, typical whenever the mask is invisible.
No assertion is made about the measurability of the full isomorphism graph. -/
theorem mask_core (m : Reading M) (h : Invisible r.pairs (isoRows M) a) :
    ∃ S : Set (Rows × Rows), MeasurableSet S ∧ S ∈ r.pairs ∧
      ∀ p ∈ S, isoRows M p.1 (splice a p) := by
  let : PolishSpace (ℕ → Bool) := PolishSpace.mk
  let : PolishSpace Rows := PolishSpace.mk
  let : PolishSpace (Rows × Rows) := PolishSpace.mk
  obtain ⟨ξ,_,mb,S,ms,hp,hc,cmp,_⟩ := typical_comparison
    (m.comp measurable_fst) (m.comp (splice_measurable a)) pairLaw
  have hs : S ∈ r.pairs := by
    cases r with
    | category => exact hc
    | probability => exact hp
  exact ⟨_,ms.inter mb,(eventually_mem_set.mpr hs).and
    (h.mono fun _ hi => iso_agree hi ξ), fun p hp => (cmp p hp.1).mp hp.2⟩

theorem constant_class (step : BorelStep r s Set.univ) (m : Reading M)
    (inv : Invariant s (isoRows M)) (one : ∀ i, Invisible r.pairs (isoRows M) {i}) :
    ∃ x₀ : Rows, ∀ᶠ x in r.single, isoRows M x x₀ := by
  obtain ⟨S,_,hs,cert⟩ := mask_core m ((single_rows step m inv).mpr (fun i _ => one i))
  obtain ⟨x₀,hx₀⟩ := r.witness (r.section_of_pair (P := (· ∈ S)) hs)
  refine ⟨x₀,hx₀.mono fun x hx => (iso_equivalence M).symm ?_⟩
  simpa only [show splice Set.univ (x₀,x) = x by funext i; simp [splice] ]
    using cert (x₀,x) hx

end SingleRows
