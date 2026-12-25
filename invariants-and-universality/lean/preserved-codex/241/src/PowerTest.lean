import PowerDefs
import IUBorelCategoryStock

namespace InvariantsUniversality.ThirdPower
open Set Filter Topology BorelCategory
universe u v w

/-- With the closed sets fixed, the displayed test is Borel. Apply the category
quantifier to the complement of the relation on parameters and tails. -/
theorem measurable_test {X : Type u} {Y : Type v} {B : Type w}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]
    {H : Y → Y → Prop} (mH : MeasurableSet {p : Y × Y | H p.1 p.2})
    {f : (ℕ → X) → Y} (mf : Measurable f) {t : B → ℕ → X} (mt : Measurable t)
    {C : ℕ → Set X} (cl : ∀ i, IsClosed (C i)) (k : ℕ) :
    MeasurableSet {x : B | ∀ᶠ v : Tail C k in residual _, H (f (paste (t x) v)) (f (t x))} := by
  let _ (i : {n : ℕ // k ≤ n}) : PolishSpace ↥(C i) := (cl _).polishSpace
  let A : Set (B × Tail C k) := {p | H (f (paste (t p.1) p.2)) (f (t p.1))}
  have mp : Measurable (fun p : B × Tail C k => paste (t p.1) p.2) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : k ≤ i
    · simp only [paste_tail _ _ hi]
      exact measurable_subtype_coe.comp ((measurable_pi_apply (⟨i, hi⟩ : {n : ℕ // k ≤ n})).comp measurable_snd)
    · simp only [paste_initial _ _ (lt_of_not_ge hi)]
      exact (measurable_pi_apply i).comp (mt.comp measurable_fst)
  have mA : MeasurableSet A :=
    mH.preimage ((mf.comp mp).prodMk (mf.comp (mt.comp measurable_fst)))
  apply (measurableSet_largeParameters mA.compl isOpen_univ).compl.congr
  ext x
  change ¬¬IsMeagre (Section Aᶜ x ∩ univ) ↔ _
  rw [not_not, inter_univ, Section, preimage_compl, IsMeagre, compl_compl]
  rfl

/-- Two successful tests with the same prefix admit a common tail witness. -/
theorem test_intersection {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X]
    {H : Y → Y → Prop} (e : Equivalence H)
    {f : (ℕ → X) → Y} {a b : ℕ → X} {k : ℕ} {C : ℕ → Set X}
    (cl : ∀ i, IsClosed (C i)) (ne : ∀ i, (C i).Nonempty)
    (pref : ∀ i, i < k → a i = b i)
    (ha : ∀ᶠ v : Tail C k in residual _, H (f (paste a v)) (f a))
    (hb : ∀ᶠ v : Tail C k in residual _, H (f (paste b v)) (f b)) :
    H (f a) (f b) := by
  let _ (i : {n : ℕ // k ≤ n}) : PolishSpace ↥(C i) := (cl _).polishSpace
  let _ (i : {n : ℕ // k ≤ n}) : Nonempty ↥(C i) := (ne _).to_subtype
  obtain ⟨v, hva, hvb⟩ := (dense_of_mem_residual (eventually_iff.mp (ha.and hb))).nonempty
  have hp : paste a v = paste b v := by
    funext i
    by_cases hi : k ≤ i
    · simp only [paste_tail _ _ hi]
    · simp only [paste_initial _ _ (lt_of_not_ge hi), pref i (lt_of_not_ge hi)]
  rw [hp] at hva
  exact e.trans (e.symm hva) hvb

end InvariantsUniversality.ThirdPower

#print axioms InvariantsUniversality.ThirdPower.measurable_test
#print axioms InvariantsUniversality.ThirdPower.test_intersection
