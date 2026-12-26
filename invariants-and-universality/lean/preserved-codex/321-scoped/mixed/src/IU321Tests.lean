import IU321Padded
import IU321Shape

/-! Each ordinal test reuses exactly two coordinate maps into a tuple
of distinct inputs. Its Borel proof pulls back the original equality
test on the paired padded arrays, with no regularity hypothesis on Y. -/

open Set Function InvariantsUniversality.RowPermutation

namespace IU321

universe u v w

/-- Every countable input, including the empty set, is represented. -/
theorem denote_surjective : Surjective denote := by
  intro x
  rcases x.1.eq_empty_or_nonempty with h | h
  · refine ⟨fun _ => none, Subtype.ext ?_⟩
    simp [denote, h]
  · obtain ⟨a, ha⟩ := x.2.exists_eq_range h
    refine ⟨fun i => some (a i), Subtype.ext ?_⟩
    ext r
    simp [denote, ha, Set.mem_range]

theorem presents_exists {m : ℕ} (s : Fin m ↪ X) : ∃ a, Presents a s := by
  choose a ha using fun i => denote_surjective (forgetX (s i))
  exact ⟨a, fun i => congrArg Subtype.val (ha i)⟩

theorem Presents.unique {m : ℕ} {a : Fin m → ENum} {s t : Fin m ↪ X}
    (hs : Presents a s) (ht : Presents a t) : s = t :=
  Embedding.ext fun i => Subtype.ext ((hs i).symm.trans (ht i))

theorem Presents.reindex {m d : ℕ} {a : Fin d → ENum} {x : Fin d ↪ X}
    (h : Presents a x) (σ : Fin m ↪ Fin d) : Presents (a ∘ σ) (σ.trans x) :=
  fun i => h (σ i)

variable {I : Type u} {Y : Type v} (n : I → ℕ) (f : ∀ i, (Fin (n i) ↪ X) → Y)

/-- The ambient truth set is equivalent to a relative Borel test on valid
joint inputs. Invalid presentations impose no additional hypothesis. -/
theorem mixedBorel_iff_relative :
    MixedBorel n f ↔ ∀ i j, MeasurableSet
      {z : ↥(Valid (n i) ×ˢ Valid (n j)) | z.1 ∈ equalArrays n f i j} := by
  constructor
  · exact fun h i j => (h i j).preimage measurable_subtype_coe
  intro h i j
  have hm := ((measurableSet_valid (n i)).prod
    (measurableSet_valid (n j))).subtype_image (h i j)
  have he : Subtype.val '' {z : ↥(Valid (n i) ×ˢ Valid (n j)) |
      z.1 ∈ equalArrays n f i j} = equalArrays n f i j := by
    refine Set.image_preimage_eq_of_subset ?_
    rintro z ⟨s, t, hs, ht, _⟩
    exact ⟨⟨z, ⟨s, hs⟩, ⟨t, ht⟩⟩, rfl⟩
  rwa [he] at hm

theorem original_test_iff {i j : I} {a : Fin (n i) → ENum} {b : Fin (n j) → ENum}
    {s : Fin (n i) ↪ X} {t : Fin (n j) ↪ X} (hs : Presents a s) (ht : Presents b t) :
    (a, b) ∈ equalArrays n f i j ↔ f i s = f j t := by
  constructor
  · rintro ⟨s', t', hs', ht', he⟩
    rwa [hs.unique hs', ht.unique ht']
  · exact fun he => ⟨s, t, hs, ht, he⟩

abbrev Roster := Σ i : I, Σ j : I, Pattern (n i) (n j)

theorem roster_countable [Countable I] : Countable (Roster n) := by infer_instance

def leftMap {m l : ℕ} (p : Pattern m l) : Fin m ↪ Fin p.k :=
  ⟨p.π ∘ Sum.inl, p.left⟩

def rightMap {m l : ℕ} (p : Pattern m l) : Fin l ↪ Fin p.k :=
  ⟨p.π ∘ Sum.inr, p.right⟩

def slots {m l : ℕ} (p : Pattern m l) (a : Fin p.k → ENum) :
    (Fin m → ENum) × (Fin l → ENum) := (a ∘ leftMap p, a ∘ rightMap p)

theorem measurable_slots {m l : ℕ} (p : Pattern m l) : Measurable (slots p) := by
  exact Measurable.prodMk (.of_eval fun i => measurable_pi_apply (leftMap p i))
    (.of_eval fun j => measurable_pi_apply (rightMap p j))

open Classical in
noncomputable def bit (P : Prop) : Ordinal.{w} := if P then 1 else 0

theorem bit_one (P : Prop) : bit.{w} P = 1 ↔ P := by
  classical
  simp [bit, zero_ne_one]

theorem bit_eq (P Q : Prop) : bit.{w} P = bit.{w} Q ↔ (P ↔ Q) := by
  constructor
  · intro h
    rw [← bit_one.{w} P, ← bit_one.{w} Q, h]
  · exact fun h => congrArg bit (propext h)

noncomputable def probe (r : Roster n) (x : Fin r.2.2.k ↪ X) : Ordinal.{w} :=
  bit (f r.1 ((leftMap r.2.2).trans x) = f r.2.1 ((rightMap r.2.2).trans x))

theorem probe_range (r : Roster n) : (range (probe.{u,v,w} n f r)).Countable := by
  apply (show ({0, 1} : Set Ordinal.{w}).Countable from
    countable_insert.mpr (countable_singleton _)).mono
  rintro _ ⟨x, rfl⟩
  unfold probe bit
  split <;> simp

theorem probe_original {r : Roster n} {a : Fin r.2.2.k → ENum}
    {x : Fin r.2.2.k ↪ X} (hx : Presents a x) :
    probe.{u,v,w} n f r x = bit (slots r.2.2 a ∈ equalArrays n f r.1 r.2.1) :=
  (bit_eq _ _).mpr (original_test_iff n f
    (hx.reindex (leftMap r.2.2)) (hx.reindex (rightMap r.2.2))).symm

/-- This formula fixes the fibers on the whole padded space. The valid
domain restriction is necessary also for the zero fiber. -/
theorem probe_fiber (r : Roster n) (o : Ordinal.{w}) :
    {a : Fin r.2.2.k → ENum | ∃ x, Presents a x ∧ probe n f r x = o} =
    Valid r.2.2.k ∩ {a | bit (slots r.2.2 a ∈ equalArrays n f r.1 r.2.1) = o} := by
  ext a
  constructor
  · rintro ⟨x, hx, ho⟩
    exact ⟨⟨x, hx⟩, (probe_original n f (r := r) hx).symm.trans ho⟩
  · rintro ⟨⟨x, hx⟩, ho⟩
    exact ⟨x, hx, (probe_original n f (r := r) hx).trans ho⟩

theorem bit_fiber {A : Type*} [MeasurableSpace A] {S : Set A} (hS : MeasurableSet S)
    (o : Ordinal.{w}) : MeasurableSet {a | bit (a ∈ S) = o} := by
  classical
  have h : {a | bit (a ∈ S) = o} =
      (S ∩ { _a : A | (1 : Ordinal.{w}) = o}) ∪ (Sᶜ ∩ { _a : A | (0 : Ordinal.{w}) = o}) := by
    ext a
    by_cases ha : a ∈ S <;> simp [bit, ha]
  rw [h]
  exact (hS.inter (Measurable.setOf measurable_const)).union
    (hS.compl.inter (Measurable.setOf measurable_const))

theorem probe_borel (h : MixedBorel n f) (r : Roster n) :
    OrdinalBorel (probe.{u,v,w} n f r) := by
  refine ⟨probe_range n f r, fun o => ?_⟩
  rw [probe_fiber]
  exact (measurableSet_valid _).inter
    (bit_fiber ((h r.1 r.2.1).preimage (measurable_slots r.2.2)) o)

end IU321
