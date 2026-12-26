import IU11121Fresh
import IU11121Stabilize

/-! The stabilization implication from countable common patterns, Carlson
§4. All coordinate changes below are on the actual fair product. -/
open Set MeasureTheory Filter Function
open InvariantsUniversality.Transport.Transfer
namespace IU11121.Carlson
variable {J H A X I : Type}

def symbols : Code A → Set A
  | .zero => ∅
  | .atom a => {a}
  | .neg c => symbols c
  | .join c => ⋃ n, symbols (c n)

theorem symbols_small (c : Code A) : (symbols c).Countable := by
  induction c with
  | zero => exact countable_empty
  | atom => exact countable_singleton _
  | neg _ ih => exact ih
  | join _ ih => exact countable_iUnion ih

theorem local_congr [MeasurableSpace X] (μ : Measure X) (g h : A → Set X) (c : Code A)
    (eq : ∀ a ∈ symbols c, g a =ᵐ[μ] h a) : value g c =ᵐ[μ] value h c := by
  induction c with
  | zero => exact EventuallyEq.rfl
  | atom a => exact eq a rfl
  | neg c ih =>
    filter_upwards [ih eq] with x hx
    exact propext (not_congr (iff_of_eq hx))
  | join f ih =>
    have u : ∀ᵐ x ∂μ, ∀ n, value g (f n) x = value h (f n) x :=
      eventually_countable_forall.mpr (fun n => ih n
        (fun a ha => eq a (mem_iUnion.mpr ⟨n,ha⟩)))
    filter_upwards [u] with x hx
    exact propext (mem_iUnion.trans ((exists_congr fun n => iff_of_eq (hx n)).trans mem_iUnion.symm))

def reindex (e : H ↪ J) (x : J → Bool) := x ∘ e

theorem reindex_m (e : H ↪ J) : Measurable (reindex e) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem fair_reindex (e : H ↪ J) : (fair J).map (reindex e) = fair H :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => fairBit) e.injective

theorem reindex_measure (e : H ↪ J) {D : Set (H → Bool)} (mD : MeasurableSet D) :
    fair J (reindex e ⁻¹' D) = fair H D :=
  (Measure.map_apply (reindex_m e) mD).symm.trans
    (congrArg (fun ν : Measure (H → Bool) => ν D) (fair_reindex e))

/-- The same code pattern on a countable collection of generators.
The embeddings may vary with the column and the support. -/
def Pattern (L : Filter I) (R : I → A → Set (J → Bool)) : Prop :=
  ∀ u : Set A, u.Countable →
    ∃ b : A → Set (ℕ → Bool), (∀ a, MeasurableSet (b a)) ∧
      ∀ᶠ i in L, ∃ e : ℕ ↪ J, ∀ a ∈ u, R i a =ᵐ[fair J] reindex e ⁻¹' b a

theorem stable {L : Filter I} {R : I → A → Set (J → Bool)} (h : Pattern L R)
    (c : Code A) : ∃ r, ∀ᶠ i in L, fair J (value (R i) c) = r := by
  obtain ⟨b,mb,o⟩ := h _ (symbols_small c)
  refine ⟨fair ℕ (value b c),?_⟩
  filter_upwards [o] with i hi
  obtain ⟨e,he⟩ := hi
  rw [← reindex_measure e (measurable_value b mb c),value_preimage]
  exact measure_congr (local_congr _ _ _ _ he)

abbrev Baire (J : Type) := {s : Set (J → Bool) // MeasurableSet s}
abbrev Alphabet (J : Type) := Baire J ⊕ ℕ

def add (extra : ℕ → Set (J → Bool)) : Alphabet J → Set (J → Bool)
  | .inl s => s.val
  | .inr n => extra n

theorem contains (extra : ℕ → Set (J → Bool)) :
    (MeasurableSpace.pi : MeasurableSpace (J → Bool)) ≤ Readings.events (add extra) :=
  fun s h => MeasurableSpace.measurableSet_generateFrom
    (show s ∈ range (add extra) from ⟨.inl ⟨s,h⟩,rfl⟩)

structure ColumnData (L : Filter I) (H : Type) (extra : ℕ → Set (J → Bool)) where
  read : I → Alphabet J → Set (H → Bool)
  measurable : ∀ i a, MeasurableSet (read i a)
  sound : ∀ c d, value (add extra) c = value (add extra) d →
    ∀ᶠ i in L, value (read i) c =ᵐ[fair H] value (read i) d
  pattern : Pattern L read
  base : ∀ s : Finset J, ∀ᶠ i in L, ∃ e : J ↪ H, ∀ t : J → Set Bool,
    ∀ h : MeasurableSet ((↑s : Set J).pi t),
      read i (.inl ⟨_,h⟩) =ᵐ[fair H] reindex e ⁻¹' ((↑s : Set J).pi t)

theorem extend_bits {L : Filter I} [L.NeBot] [CountableInterFilter L]
    {extra : ℕ → Set (J → Bool)} (T : ColumnData L H extra) :
    ∃ ν : @Measure _ (Readings.events (add extra)),
      @Measure.map _ _ (Readings.events (add extra)) MeasurableSpace.pi id ν = fair J := by
  let R : Readings (add extra) L (fair H) :=
    ⟨T.read,T.measurable,T.sound,stable T.pattern⟩
  refine ⟨R.extension,R.extends_product fairBit (contains extra) ?_⟩
  intro s t mt
  have ms := MeasurableSet.pi (s := (↑s : Set J)) s.countable_toSet (fun j _ => mt j)
  refine ⟨.inl ⟨_,ms⟩,rfl,?_⟩
  filter_upwards [T.base s] with i hi
  obtain ⟨e,he⟩ := hi
  exact (measure_congr (he t ms)).trans ((reindex_measure e ms).trans
    (Measure.infinitePi_pi (fun _ : J => fairBit) (fun j _ => mt j)))

#print axioms extend_bits
end IU11121.Carlson
