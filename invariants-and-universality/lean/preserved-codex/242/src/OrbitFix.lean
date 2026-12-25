import PowerDefs

/-! §2.4.2, L1004–1008. A single full copy with an invariant cover index and
a literal common prefix. No topological assumptions enter this step. -/

namespace InvariantsUniversality.ThirdOrbit
open Set InvariantsUniversality.ThirdPower
open scoped Classical
universe u
variable {X : ℕ → Type u} {E : ∀ i, X i → X i → Prop}

def prodRel (E : ∀ i, X i → X i → Prop) (x y : ∀ i, X i) : Prop :=
  ∀ i, E i (x i) (y i)

theorem prod_equiv (e : ∀ i, Equivalence (E i)) : Equivalence (prodRel E) :=
  ⟨fun _ i => (e i).refl _, fun h i => (e i).symm (h i),
    fun h g i => (e i).trans (h i) (g i)⟩

variable [∀ i, MeasurableSpace (X i)]

theorem prod_borel (m : ∀ i, MeasurableSet {p : X i × X i | E i p.1 p.2}) :
    MeasurableSet {p : (∀ i, X i) × (∀ i, X i) | prodRel E p.1 p.2} := by
  simp only [prodRel, ofPred_forall]
  exact MeasurableSet.iInter fun i => (m i).preimage
    (f := fun p : (∀ i, X i) × (∀ i, X i) => (p.1 i, p.2 i))
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

variable [∀ i, Nonempty (X i)]

/-- Encode all cover memberships as a real. On the copy fixing that real, the
least index witnessing membership is fixed. Successive copies then fix the first `k`
classes, allowing replacement by representatives from a single point. -/
theorem fix_factors (e : ∀ i, Equivalence (E i)) (d : Perp (prodRel E) (@Eq (ℕ → Bool)))
    (p : ∀ i, Perp (prodRel E) (E i)) (B : ℕ → Set (∀ i, X i))
    (m : ∀ k, MeasurableSet (B k))
    (inv : ∀ k x y, prodRel E x y → x ∈ B k → y ∈ B k)
    (cov : ∀ x, ∃ k, x ∈ B k) :
    ∃ (k : ℕ) (r : (∀ i, X i) → (∀ i, X i)), Measurable r ∧ Red (prodRel E) (prodRel E) r ∧
      (∀ x, r x ∈ B k) ∧ ∀ x y i, i < k → r x i = r y i := by
  have ep := prod_equiv e
  let code (x : ∀ i, X i) (i : ℕ) : Bool := if x ∈ B i then true else false
  have mc : Measurable code := Measurable.of_eval fun i =>
    Measurable.ite (p := fun x => x ∈ B i) (m i) measurable_const measurable_const
  have hc : Hom (prodRel E) Eq code := by
    intro x y h
    funext i
    have iffMem : x ∈ B i ↔ y ∈ B i := ⟨inv i x y h, inv i y x (ep.symm h)⟩
    simp only [code, iffMem]
  obtain ⟨r, mr, rr, same⟩ := d code mc hc
  let z : ∀ i, X i := fun i => Classical.choice (inferInstance : Nonempty (X i))
  let k := Nat.find (cov (r z))
  have hit : r z ∈ B k := Nat.find_spec (cov (r z))
  have fixed : ∀ x, r x ∈ B k := by
    intro x
    have he := congrFun (same x z) k
    simpa [code, hit] using he
  -- Precompose with one further self-reduction at each step.
  have steps (n : ℕ) : ∃ t : (∀ i, X i) → (∀ i, X i), Measurable t ∧
      Red (prodRel E) (prodRel E) t ∧ (∀ x, t x ∈ B k) ∧
      ∀ x y i, i < n → E i (t x i) (t y i) := by
    induction n with
    | zero => exact ⟨r, mr, rr, fixed, fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | succ n ih =>
      obtain ⟨t, mt, rt, ht, ft⟩ := ih
      obtain ⟨s, ms, rs, fs⟩ := p n (fun x => t x n)
        (measurable_pi_iff.mp mt n) (fun x y h => (rt x y).mp h n)
      refine ⟨t ∘ s, mt.comp ms, fun x y => (rs x y).trans (rt (s x) (s y)), fun x => ht (s x), ?_⟩
      intro x y i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact ft (s x) (s y) i h
      · exact fs x y
  obtain ⟨t, mt, rt, ht, ft⟩ := steps k
  let a (x : ∀ i, X i) (i : ℕ) := if i < k then t z i else t x i
  have ma : Measurable a := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < k
    · simp only [a, ite_eq_left hi]
      exact measurable_const
    · simp only [a, ite_eq_right hi]
      exact measurable_pi_iff.mp mt i
  have rel (x) : prodRel E (t x) (a x) := by
    intro i
    by_cases hi : i < k
    · simpa only [a, ite_eq_left hi] using ft x z i hi
    · simpa only [a, ite_eq_right hi] using (e i).refl (t x i)
  refine ⟨k, a, ma, ?_, fun x => inv k _ _ (rel x) (ht x), ?_⟩
  · intro x y
    exact (rt x y).trans ⟨fun h => ep.trans (ep.symm (rel x)) (ep.trans h (rel y)),
      fun h => ep.trans (rel x) (ep.trans h (ep.symm (rel y)))⟩
  · intro x y i hi
    simp only [a, ite_eq_left hi]

end InvariantsUniversality.ThirdOrbit
