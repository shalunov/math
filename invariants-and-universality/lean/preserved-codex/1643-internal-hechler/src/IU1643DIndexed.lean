import IU1643DUnit

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

open InvariantsUniversality.UnequalAxes

def atSide (s : Axes) : Side.{0} → V
  | ⟨false⟩ => s.R
  | ⟨true⟩ => s.C

/-- A pair of maps each in W, evaluated at the two projections of
one guest tuple. The tuple of outputs is passed to the decoder. -/
def IndexedReads (W : V) (s : Axes) (d T : V) :=
  ∃ l : Side.{0} → V, (∀ i, l i ∈ W ∧ BMap (atSide s i) s.B (l i)) ∧
    ∀ x u : Side.{0} → V, (∀ i, x i ∈ atSide s i ∧ u i ∈ s.B ∧ ZFSet.pair (x i) (u i) ∈ l i) →
      ∀ z ∈ s.B, cell T (x leftSide) (x rightSide) z → cell d (u leftSide) (u rightSide) z

def two (a b : V) : Side.{0} → V
  | ⟨false⟩ => a
  | ⟨true⟩ => b

theorem reads_iff (W : V) (s : Axes) (d T : V) :
    IndexedReads W s d T ↔ ReadsAt (some W) s d T := by
  constructor
  · rintro ⟨l,h,w⟩
    refine ⟨_,(h leftSide).1,_,(h rightSide).1,(h leftSide).2,(h rightSide).2,?_⟩
    intro x hx y hy u hu v hv z hz a b
    apply w (two x y) (two u v) _ z hz
    rintro ⟨_|_⟩
    · exact ⟨hx,hu,a⟩
    · exact ⟨hy,hv,b⟩
  · rintro ⟨a,ha,b,hb,p,q,e⟩
    refine ⟨two a b,?_,?_⟩
    · rintro ⟨_|_⟩
      · exact ⟨ha,p⟩
      · exact ⟨hb,q⟩
    · intro x u h z hz
      exact e _ (h leftSide).1 _ (h rightSide).1 _ (h leftSide).2.1 _ (h rightSide).2.1 z hz
        (h leftSide).2.2 (h rightSide).2.2

def IndexedCovers (W : V) (s : Axes) (J F : V) :=
  Listing (some W) s J F ∧ ∀ T ∈ W, BMap s.input s.B T →
    ∃ j ∈ J, ∃ d ∈ W, ZFSet.pair j d ∈ F ∧ IndexedReads W s d T

def IndexedMinimum (W : V) (s : Axes) (Q : V) :=
  (∃ F ∈ W, IndexedCovers W s Q F) ∧
  ∀ J ∈ W, ∀ F ∈ W, IndexedCovers W s J F → ∃ i ∈ W, Injection Q J i

theorem covers_iff (W : V) (s : Axes) (J F : V) :
    IndexedCovers W s J F ↔ CoversAt (some W) s J F := by
  simp only [IndexedCovers,reads_iff]
  rfl

theorem indexed_minimum (W : V) (s : Axes) (Q : V) :
    IndexedMinimum W s Q ↔ Minimum (some W) s Q := by
  simp only [IndexedMinimum,covers_iff]
  rfl

abbrev X := axes ℕ A
def decoderOf (d : K × K → K) (p : Side.{0} → K) := d (p leftSide,p rightSide)
def tableOf (f : ℕ → A → K) (p : Tuple X) := f (p leftSide) (p rightSide)

/-- Exact bridge to the public predicate at each named pair of tables. -/
theorem indexed_readback (d : K × K → K) (f : ℕ → A → K) :
    ReadsAt none baseAxes (writeHost d) (writeGuest f) ↔
      MissingColors.Reads (projections X) (decoderOf d) (tableOf f) := by
  rw [raw_equation]
  constructor
  · rintro ⟨a,b,e⟩
    let l : (i : Side.{0}) → X i → K
      | ⟨false⟩ => a
      | ⟨true⟩ => b
    exact ⟨l,fun p => e (p leftSide) (p rightSide)⟩
  · rintro ⟨l,h⟩
    refine ⟨l leftSide,l rightSide,fun x y => ?_⟩
    let p : Tuple X
      | ⟨false⟩ => x
      | ⟨true⟩ => y
    exact h p

/-- The public predicate uses the very same list and the very same index type. -/
theorem indexed_list {J : Type} (i : J ↪ V) (f : J → K × K → K) :
    CoversAt none baseAxes (ZFSet.range i) (writeList i f) ↔
      MissingColors.Covers (projections X) (decoderOf ∘ f) := by
  constructor
  · intro h
    apply to_indexed f
    intro a
    obtain ⟨x,hx,v,e,w⟩ := h.2 _ (guest_map a)
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hx
    rw [← (list_at ..).mp e] at w
    exact ⟨j,(raw_equation _ _).mp w⟩
  · intro h
    apply from_list i
    intro a
    obtain ⟨j,r⟩ := h (tableOf a)
    exact ⟨j,(raw_equation ..).mp ((indexed_readback ..).mpr r)⟩

end
end InvariantsUniversality.FixedMoving.Decoder
