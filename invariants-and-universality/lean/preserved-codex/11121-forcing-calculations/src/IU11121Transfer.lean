import IU11121Patterns

/-! The projection from the fair cube to the literal open interval, and
the ordinary third-row assembly. All inputs about columns and fresh
coordinates remain visible. None is a model-existence or extension axiom. -/
open Set MeasureTheory MeasurableSpace Function Filter Cardinal
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureExtensions
open IU11121.Colored
open scoped unitInterval
namespace IU11121.Carlson

variable {J H B X : Type}

theorem uniform_coordinate (e : ℕ ↪ J) :
    ∃ f : (J → Bool) → U, Measurable f ∧ (fair J).map f = leb := by
  have : StandardBorelSpace U :=
    (show MeasurableSet openUniformUnit from measurableSet_Ioo).standardBorel
  have : IsProbabilityMeasure leb := leb_prob
  have : Nonempty U := ⟨⟨1/2,by constructor <;> norm_num⟩⟩
  obtain ⟨g,mg,eg⟩ := exists_uniform_read (fair ℕ)
  obtain ⟨f,mf,ef⟩ := exists_uniform_sample leb
  refine ⟨f ∘ g ∘ reindex e,mf.comp (mg.comp (reindex_m e)),?_⟩
  rw [← Measure.map_map mf (mg.comp (reindex_m e)),← Measure.map_map mg (reindex_m e),
    fair_reindex,eg,ef]

def Enlargements {X : Type} [m : MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ v : MeasurableSpace X, m ≤ v → @CountablyGenerated X v →
    ∃ τ : @Measure X v, @Measure.map X X v m id τ = μ

/-- An index filter and residual-bit readings may depend on the extra
sets. No measure on the enlargement is supplied. -/
def Columns (J H B : Type) : Prop :=
  ∀ extra : ℕ → Set (J → Bool), ∃ L : Filter B, L.NeBot ∧ CountableInterFilter L ∧
    Nonempty (ColumnData L H extra)

theorem project [m : MeasurableSpace X] (f : (J → Bool) → X)
    (mf : Measurable f) (data : Columns J H B) : Enlargements ((fair J).map f) := by
  intro v inc cv
  let gen := @natGeneratingSequence X v cv
  let extra (n : ℕ) := f ⁻¹' gen n
  let w := Readings.events (add extra)
  obtain ⟨L,hl,cl,⟨d⟩⟩ := data extra
  obtain ⟨ν,hν⟩ := extend_bits d
  have fine : @Measurable _ _ w v f := by
    rw [← @generateFrom_natGeneratingSequence X v cv]
    apply measurable_generateFrom
    rintro _ ⟨n,rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      (show extra n ∈ range (add extra) from ⟨.inr n,rfl⟩)
  have toBase : @Measurable X X v m id := fun _ h => inc _ h
  have toCube : @Measurable _ _ w MeasurableSpace.pi id := fun _ h => contains extra _ h
  refine ⟨@Measure.map _ _ w v f ν,?_⟩
  rw [← hν,Measure.map_map toBase fine,Measure.map_map mf toCube]
  rfl

theorem extensions (e : ℕ ↪ J) (data : Columns J H B) : Enlargements leb := by
  obtain ⟨f,mf,hf⟩ := uniform_coordinate e
  exact hf ▸ project f mf data

theorem third_ordinary [Nonempty J]
    (size : #J = ℵ_ 2) (ch : (𝔠 : Cardinal.{0}) = ℵ_ 2) (data : Columns J H B)
    (r : J → U) (block : J × ℕ → J) (support : U → Set J)
    (small : ∀ x, (support x).Countable) (hb : BlockHits leb r block)
    (avoid : ∀ D : Set (U × U), MeasurableSet D →
      ∃ C : Set J, C.Countable ∧ ∀ x j, j ∉ support x → j ∉ C →
        leb (Prod.mk x ⁻¹' D) = 0 → (x,r j) ∉ D) :
    Enlargements leb ∧
    (∃ idx : U → J, Injective idx ∧ (∀ x, idx x ∉ support x) ∧ OpenSimultaneous (r ∘ idx)) ∧
    (∃ f : U → unitInterval, (rawGraphFamily leb f).Nonempty ∧
      ∀ θ ∈ rawGraphFamily leb f, ¬ AffineExtremeLift (rawGraphFamily leb f) θ) := by
  let e : ℕ ↪ J := ⟨fun n => block (Classical.arbitrary J,n),
    fun _ _ h => congrArg Prod.snd (hb.1 h)⟩
  exact ⟨extensions e data,open_synthesis size ch r block support small hb avoid⟩

#print axioms third_ordinary
end IU11121.Carlson
