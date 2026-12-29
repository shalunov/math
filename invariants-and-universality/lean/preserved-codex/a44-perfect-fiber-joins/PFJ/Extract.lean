import PFJ.Pattern
import PFJ.MeasurePerfect
import Martin.Measure.Interleave

/-!
# Extraction of a single family from finite joint laws

Each test concerns one finite configuration. We use Fubini and measure
Mycielski on the addresses, with the joint law of the label field and all
the sampled addresses. The hypotheses do not prescribe conditional slice
laws given the addresses. A single field works for all positive arities.
-/

noncomputable section
open MeasureTheory Set Function
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41

namespace PFJ

/-- The five tests on a set of points. Applied below only to finite ranges. -/
structure Tests (a b : Degree) (k : ℕ) (A B : Set Degree) (P : Set Cantor) : Prop where
  lower : ∀ S : Finset Cantor, Inside S P → S.Nonempty → S.card < k → face a S ∈ A
  upper : ∀ S : Finset Cantor, Inside S P → S.Nonempty → face b S ∈ B
  carries : Carries a b k P
  meets : ∀ (S T : Finset Cantor) (e f : Bool), Inside S P → Inside T P →
    Admissible k S e → Admissible k T f →
    Meet (D a b S e) (D a b T f) (D a b (S ∩ T) (e && f))
  separates : ∀ (T : Finset Cantor), Inside T P → ∀ x ∈ P, x ∉ T → ¬ actualDegree x ≼ face b T

/-- Equivalent tests on selections of *indices* of an ordered tuple.
An admissibility check uses the number of indices. The prescribed meet
uses the intersection of the index sets. -/
structure IndexedTests (a b : Degree) (k : ℕ) (A B : Set Degree)
    {m : ℕ} (z : Fin m → Cantor) : Prop where
  lower : ∀ S : Finset (Fin m), S.Nonempty → S.card < k → face a (S.image z) ∈ A
  upper : ∀ S : Finset (Fin m), S.Nonempty → face b (S.image z) ∈ B
  carries : ∀ S : Finset (Fin m), k ≤ S.card → b ≼ face a (S.image z)
  meets : ∀ (S T : Finset (Fin m)) (e f : Bool), (e = true ∨ S.card < k) →
    (f = true ∨ T.card < k) →
    Meet (D a b (S.image z) e) (D a b (T.image z) f) (D a b ((S ∩ T).image z) (e && f))
  separates : ∀ T : Finset (Fin m), ∀ i, i ∉ T → ¬ actualDegree (z i) ≼ face b (T.image z)

variable {a b : Degree} {k m : ℕ} {A B : Set Degree} {P : Set Cantor} {z : Fin m → Cantor}

theorem IndexedTests.injective (h : IndexedTests a b k A B z) : Injective z := by
  intro i j he
  by_contra hne
  apply h.separates {j} i (by simpa using hne)
  exact point_le_face _ (by rw [he]; exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))

private theorem selected {S : Finset Cantor} (hS : Inside S (range z)) :
    ∃ I : Finset (Fin m), I.image z = S := by
  refine ⟨Finset.univ.filter (fun i => z i ∈ S), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hi).2
  · intro hx
    obtain ⟨i, rfl⟩ := hS hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

theorem IndexedTests.toTests (h : IndexedTests a b k A B z) :
    Tests a b k A B (range z) := by
  have hz := h.injective
  constructor
  · intro S hS hn hk
    obtain ⟨I, rfl⟩ := selected hS
    rw [Finset.card_image_of_injective I hz] at hk
    exact h.lower I hn.of_image hk
  · intro S hS hn
    obtain ⟨I, rfl⟩ := selected hS
    exact h.upper I hn.of_image
  · intro S hS hk
    obtain ⟨I, rfl⟩ := selected hS
    rw [Finset.card_image_of_injective I hz] at hk
    exact h.carries I hk
  · intro S T e f hS hT he hf
    obtain ⟨I, rfl⟩ := selected hS
    obtain ⟨J, rfl⟩ := selected hT
    simp only [Admissible, Finset.card_image_of_injective _ hz] at he hf
    rw [← Finset.image_inter I J hz]
    exact h.meets I J e f he hf
  · rintro T hT _ ⟨i, rfl⟩ hx
    obtain ⟨J, rfl⟩ := selected hT
    exact h.separates J i (fun hi => hx (Finset.mem_image_of_mem _ hi))

theorem Tests.toIndexed (h : Tests a b k A B (range z)) (hz : Injective z) :
    IndexedTests a b k A B z := by
  have hin (I : Finset (Fin m)) : Inside (I.image z) (range z) := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact mem_range_self _
  constructor
  · intro I hn hk
    exact h.lower _ (hin I) (hn.image _) (by rwa [Finset.card_image_of_injective _ hz])
  · exact fun I hn => h.upper _ (hin I) (hn.image _)
  · intro I hk
    exact h.carries _ (hin I) (by rwa [Finset.card_image_of_injective _ hz])
  · intro I J e f he hf
    rw [Finset.image_inter I J hz]
    exact h.meets _ _ e f (hin I) (hin J)
      (by rwa [Admissible, Finset.card_image_of_injective _ hz])
      (by rwa [Admissible, Finset.card_image_of_injective _ hz])
  · intro J i hi
    apply h.separates _ (hin J) _ (mem_range_self i)
    intro hx
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx
    exact hi (hz he ▸ hj)

theorem indexedTests_iff :
    IndexedTests a b k A B z ↔ Injective z ∧ Tests a b k A B (range z) :=
  ⟨fun h => ⟨h.injective, h.toTests⟩, fun h => h.2.toIndexed h.1⟩

/-- A nonempty tuple suffices even when testing two empty faces.
Adjoin one point of P and enumerate the resulting finite set. -/
private theorem coverByTuple (hn : P.Nonempty)
    (h : ∀ m : ℕ, 0 < m → ∀ z : Fin m → Cantor, Injective z → range z ⊆ P →
      Tests a b k A B (range z)) (U : Finset Cantor) (hu : Inside U P) :
    ∃ Q : Set Cantor, Inside U Q ∧ Tests a b k A B Q := by
  obtain ⟨x, hx⟩ := hn
  let V := insert x U
  have hv : Inside V P := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    exact hu hy
  let e : Fin V.card ≃ V := V.equivFin.symm
  let g : Fin V.card → Cantor := fun i => (e i).val
  have he : Injective g := Subtype.val_injective.comp e.injective
  have hg : range g ⊆ P := by
    rintro _ ⟨i, rfl⟩
    exact hv (e i).property
  have hp : 0 < V.card := Finset.card_pos.mpr ⟨x, Finset.mem_insert_self _ _⟩
  refine ⟨range g, ?_, h V.card hp g he hg⟩
  intro y hy
  let v : V := ⟨y, Finset.mem_insert_of_mem hy⟩
  exact ⟨e.symm v, congrArg Subtype.val (e.apply_symm_apply v)⟩

/-- Assemble the finite ranges. In particular the meet test is applied to
one common range covering both supports, without a bound on their union. -/
theorem pattern_of_tuples (hn : P.Nonempty) (hp : Perfect P)
    (h : ∀ m : ℕ, 0 < m → ∀ z : Fin m → Cantor, Injective z → range z ⊆ P →
      Tests a b k A B (range z)) : Pattern a b k A B P := by
  have cover := coverByTuple hn h
  refine ⟨hn, hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS hs hk
    obtain ⟨Q, hQ, htests⟩ := cover S hS
    exact htests.lower S hQ hs hk
  · intro S hS hs
    obtain ⟨Q, hQ, htests⟩ := cover S hS
    exact htests.upper S hQ hs
  · intro S hS hk
    obtain ⟨Q, hQ, htests⟩ := cover S hS
    exact htests.carries S hQ hk
  · intro S T e f hs ht he hf
    have hu : Inside (S ∪ T) P := by
      rw [Inside, Finset.coe_union]
      exact union_subset hs ht
    obtain ⟨Q, hQ, htests⟩ := cover (S ∪ T) hu
    exact htests.meets S T e f (hQ.sub Finset.subset_union_left)
      (hQ.sub Finset.subset_union_right) he hf
  · intro T ht x hx hxt
    have hu : Inside (insert x T) P := by
      intro y hy
      exact (Finset.mem_insert.mp hy).elim (fun he => he.symm ▸ hx) (fun h' => ht h')
    obtain ⟨Q, hQ, htests⟩ := cover (insert x T) hu
    exact htests.separates T (hQ.sub (Finset.subset_insert x T)) x
      (hQ (Finset.mem_insert_self _ _)) hxt

section RandomField

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
  (X : Ω → Cantor → Cantor) (hX : ∀ w, Continuous (X w)) (hi : ∀ w, Injective (X w))

/-- Fair addresses are independent of one another and of the field. -/
abbrev joint (m : ℕ) :=
  ν.prod (Measure.pi (fun _ : Fin m => Martin.fairCoin))

include hX hi in
theorem ae_pattern_of_tests
    (ht : ∀ m : ℕ, 0 < m → ∀ᵐ t ∂joint ν m, Tests a b k A B (range (X t.1 ∘ t.2))) :
    ∀ᵐ w ∂ν, ∃ P ⊆ range (X w), Pattern a b k A B P := by
  let R : ∀ m : ℕ, Set (Fin m → Cantor) := fun _ => {z | Tests a b k A B (range z)}
  filter_upwards [measurePerfectFamily ν Martin.fairCoin X hX hi R ht] with w hw
  obtain ⟨P, hP, hn, hp, h⟩ := hw
  exact ⟨P, hP, pattern_of_tuples hn hp h⟩

include hX hi in
theorem extractPattern [IsProbabilityMeasure ν]
    (ht : ∀ m : ℕ, 0 < m → ∀ᵐ t ∂joint ν m, Tests a b k A B (range (X t.1 ∘ t.2))) :
    ∃ P, Pattern a b k A B P := by
  obtain ⟨_, P, -, hp⟩ := (ae_pattern_of_tests ν X hX hi ht).exists
  exact ⟨P, hp⟩

include hX hi in
theorem extractIndexed [IsProbabilityMeasure ν]
    (ht : ∀ m : ℕ, 0 < m → ∀ᵐ t ∂joint ν m, IndexedTests a b k A B (X t.1 ∘ t.2)) :
    ∃ P, Pattern a b k A B P := by
  exact extractPattern ν X hX hi fun m hm => (ht m hm).mono fun _ h => h.toTests

include hX hi in
/-- It is enough to prove each required assertion almost surely for each
fixed choice of a finite support, flag, or pair of supports and flags.
The exceptional joint sample may depend on all these parameters. -/
theorem extractFaces [IsProbabilityMeasure ν]
    (hl : ∀ m, 0 < m → ∀ S : Finset (Fin m), S.Nonempty → S.card < k →
      ∀ᵐ t ∂joint ν m, face a (S.image (X t.1 ∘ t.2)) ∈ A)
    (hu : ∀ m, 0 < m → ∀ S : Finset (Fin m), S.Nonempty →
      ∀ᵐ t ∂joint ν m, face b (S.image (X t.1 ∘ t.2)) ∈ B)
    (hc : ∀ m, 0 < m → ∀ S : Finset (Fin m), k ≤ S.card →
      ∀ᵐ t ∂joint ν m, b ≼ face a (S.image (X t.1 ∘ t.2)))
    (hm : ∀ m, 0 < m → ∀ (S T : Finset (Fin m)) (e f : Bool),
      (e = true ∨ S.card < k) → (f = true ∨ T.card < k) →
      ∀ᵐ t ∂joint ν m, Meet (D a b (S.image (X t.1 ∘ t.2)) e)
        (D a b (T.image (X t.1 ∘ t.2)) f) (D a b ((S ∩ T).image (X t.1 ∘ t.2)) (e && f)))
    (hs : ∀ m, 0 < m → ∀ (T : Finset (Fin m)) (i : Fin m), i ∉ T →
      ∀ᵐ t ∂joint ν m, ¬ actualDegree (X t.1 (t.2 i)) ≼ face b (T.image (X t.1 ∘ t.2))) :
    ∃ P, Pattern a b k A B P := by
  apply extractIndexed ν X hX hi
  intro m hpos
  have hl' : ∀ᵐ t ∂joint ν m, ∀ S : Finset (Fin m), S.Nonempty → S.card < k →
      face a (S.image (X t.1 ∘ t.2)) ∈ A :=
    ae_all_iff.mpr fun S => ae_all_iff.mpr fun hn => ae_all_iff.mpr (hl m hpos S hn)
  have hu' : ∀ᵐ t ∂joint ν m, ∀ S : Finset (Fin m), S.Nonempty →
      face b (S.image (X t.1 ∘ t.2)) ∈ B :=
    ae_all_iff.mpr fun S => ae_all_iff.mpr (hu m hpos S)
  have hc' : ∀ᵐ t ∂joint ν m, ∀ S : Finset (Fin m), k ≤ S.card →
      b ≼ face a (S.image (X t.1 ∘ t.2)) :=
    ae_all_iff.mpr fun S => ae_all_iff.mpr (hc m hpos S)
  have hm' : ∀ᵐ t ∂joint ν m, ∀ (S T : Finset (Fin m)) (e f : Bool),
      (e = true ∨ S.card < k) → (f = true ∨ T.card < k) →
      Meet (D a b (S.image (X t.1 ∘ t.2)) e)
        (D a b (T.image (X t.1 ∘ t.2)) f) (D a b ((S ∩ T).image (X t.1 ∘ t.2)) (e && f)) :=
    ae_all_iff.mpr fun S => ae_all_iff.mpr fun T => ae_all_iff.mpr fun e =>
      ae_all_iff.mpr fun f => ae_all_iff.mpr fun he => ae_all_iff.mpr (hm m hpos S T e f he)
  have hs' : ∀ᵐ t ∂joint ν m, ∀ (T : Finset (Fin m)) (i : Fin m), i ∉ T →
      ¬ actualDegree (X t.1 (t.2 i)) ≼ face b (T.image (X t.1 ∘ t.2)) :=
    ae_all_iff.mpr fun T => ae_all_iff.mpr fun i => ae_all_iff.mpr (hs m hpos T i)
  filter_upwards [hl', hu', hc', hm', hs'] with t l u c g s
  exact ⟨l, u, c, g, s⟩

end RandomField

section Separation

/-- A finite face of a measurable tuple has a measurably varying real
representative. No measurable section of the degree quotient is used. -/
theorem measurable_face_rep {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Fin m → Cantor}
    (hY : Measurable Y) (b : Degree) (T : Finset (Fin m)) :
    ∃ g : Ω → Cantor, Measurable g ∧ ∀ w, actualDegree (g w) = face b (T.image (Y w)) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => rep b, measurable_const, by simp⟩
  | @insert i T _ ih =>
    obtain ⟨g, hg, he⟩ := ih
    have hp : Measurable (fun p : Cantor × Cantor => pair p.1 p.2) :=
      (cont_pair continuous_fst continuous_snd).measurable
    refine ⟨fun w => pair (Y w i) (g w),
      hp.comp (((measurable_pi_apply i).comp hY).prodMk hg), ?_⟩
    intro w
    rw [← dj_real, he, Finset.image_insert]
    apply below_ext
    intro c
    simp only [dj_below, face_below, Finset.forall_mem_insert]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

theorem measurable_separation {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Fin m → Cantor}
    (hY : Measurable Y) (b : Degree) (T : Finset (Fin m)) (i : Fin m) :
    MeasurableSet {w | ¬ actualDegree (Y w i) ≼ face b (T.image (Y w))} := by
  obtain ⟨g, hg, he⟩ := measurable_face_rep hY b T
  simp only [← he, below_real]
  have hm : MeasurableSet {p : Cantor × Cantor | ActualTuringLe p.1 p.2} :=
    reduce_borel measurable_fst measurable_snd
  exact (hm.preimage (((measurable_pi_apply i).comp hY).prodMk hg)).compl

/-- For a fixed label field, the address outside T contributes a fresh
independent coordinate. Its injective image avoids the countable lower
cone of the face carried by all coordinates in T. -/
theorem ae_separation_fixed (b : Degree) (X : Cantor → Cantor) (hX : Continuous X)
    (hi : Injective X) (T : Finset (Fin m)) (i : Fin m) (hit : i ∉ T) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin m => Martin.fairCoin),
      ¬ actualDegree (X (z i)) ≼ face b (T.image (X ∘ z)) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Cantor) i
    let μ := Martin.fairCoin
    let ν := Measure.pi (fun _ : Fin n => μ)
    let G := {z : Fin (n+1) → Cantor | ¬ actualDegree (X (z i)) ≼ face b (T.image (X ∘ z))}
    have hG : MeasurableSet G :=
      measurable_separation (Y := fun z => X ∘ z)
        (Measurable.of_eval fun j => hX.measurable.comp (measurable_pi_apply j)) b T i
    have ha : ∀ᵐ p ∂μ.prod ν, E.symm p ∈ G := by
      rw [Measure.ae_prod_iff_ae_ae (E.symm.measurable hG)]
      apply (Measure.ae_ae_comm (p := fun x z => E.symm (x,z) ∈ G) (E.symm.measurable hG)).mpr
      apply Filter.Eventually.of_forall
      intro z
      let U := T.image (X ∘ E.symm (default,z))
      have hconst (x : Cantor) : T.image (X ∘ E.symm (x,z)) = U := by
        apply Finset.image_congr
        intro j hj
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun he => hit (he ▸ hj))
        simp [E]
      have hc := ((lowerTapes_countable (rep (face b U))).preimage hi).ae_notMem μ
      filter_upwards [hc] with x hx
      change ¬ actualDegree (X (E.symm (x,z) i)) ≼ face b (T.image (X ∘ E.symm (x,z)))
      rw [hconst, show E.symm (x,z) i = x by simp [E]]
      intro h
      apply hx
      exact (below_real _ _).mp (by rwa [deg_rep])
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
    filter_upwards [hp.quasiMeasurePreserving.ae ha] with z hz
    change E.symm (E z) ∈ G at hz
    rwa [E.symm_apply_apply] at hz

/-- Separation is automatic for jointly Borel continuous injections, under
the same field-address joint law used in `extractFaces`. -/
theorem ae_separation {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (b : Degree) (X : Ω → Cantor → Cantor) (hm : Measurable (uncurry X))
    (hX : ∀ w, Continuous (X w)) (hi : ∀ w, Injective (X w))
    (T : Finset (Fin m)) (i : Fin m) (hit : i ∉ T) :
    ∀ᵐ t ∂joint ν m, ¬ actualDegree (X t.1 (t.2 i)) ≼ face b (T.image (X t.1 ∘ t.2)) := by
  have hY : Measurable (fun t : Ω × (Fin m → Cantor) => X t.1 ∘ t.2) :=
    Measurable.of_eval fun j => hm.comp (measurable_fst.prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  apply (Measure.ae_prod_iff_ae_ae (measurable_separation hY b T i)).mpr
  exact Filter.Eventually.of_forall fun w => ae_separation_fixed b (X w) (hX w) (hi w) T i hit

end Separation

/-- For a jointly Borel family, use the automatic separation lemma.
Only the marginal, coding, and meet claims remain as finite joint tests. -/
theorem extractFour {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → Cantor → Cantor) (hX : ∀ w, Continuous (X w)) (hi : ∀ w, Injective (X w))
    (hjoint : Measurable (uncurry X))
    (hl : ∀ m, 0 < m → ∀ S : Finset (Fin m), S.Nonempty → S.card < k →
      ∀ᵐ t ∂joint ν m, face a (S.image (X t.1 ∘ t.2)) ∈ A)
    (hu : ∀ m, 0 < m → ∀ S : Finset (Fin m), S.Nonempty →
      ∀ᵐ t ∂joint ν m, face b (S.image (X t.1 ∘ t.2)) ∈ B)
    (hc : ∀ m, 0 < m → ∀ S : Finset (Fin m), k ≤ S.card →
      ∀ᵐ t ∂joint ν m, b ≼ face a (S.image (X t.1 ∘ t.2)))
    (hm : ∀ m, 0 < m → ∀ (S T : Finset (Fin m)) (e f : Bool),
      (e = true ∨ S.card < k) → (f = true ∨ T.card < k) →
      ∀ᵐ t ∂joint ν m, Meet (D a b (S.image (X t.1 ∘ t.2)) e)
        (D a b (T.image (X t.1 ∘ t.2)) f) (D a b ((S ∩ T).image (X t.1 ∘ t.2)) (e && f))) :
    ∃ P, Pattern a b k A B P :=
  extractFaces ν X hX hi hl hu hc hm
    (fun _ _ T i hit => ae_separation ν b X hjoint hX hi T i hit)

end PFJ
