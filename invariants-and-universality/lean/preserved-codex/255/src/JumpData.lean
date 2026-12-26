import IU254IdealField

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

/-- The target can vary at every index. The invariance in this structure
belongs to the ideal assignment. No invariance of R is required. -/
structure Field (L : Type) [Countable L] where
  Y : Type
  [top : TopologicalSpace Y]
  [pol : PolishSpace Y]
  [meas : MeasurableSpace Y]
  [borelY : BorelSpace Y]
  I : CellBase L → Set (Set Y)
  ideal : SigmaIdealField I
  inv : ∀ x y, sameP x y → I x = I y
  ccc : ∀ x, BorelCCC I x
  test : BorelPositivity.{0} I
  R : Set (CellBase L × Y)
  analytic : AnalyticSet R
  positive : ∀ x, {y | (x,y) ∈ R} ∉ I x

attribute [instance] Field.top Field.pol Field.meas Field.borelY

variable {L : Type}

def Copy (r : CellBase L → CellBase L) : Prop :=
  Continuous r ∧ Injective r ∧ ∀ x y i, r x i = r y i ↔ x i = y i

theorem Copy.same {r : CellBase L → CellBase L} (hr : Copy r) (x y : CellBase L) :
    sameP (r x) (r y) ↔ sameP x y := by
  simp only [sameP,ne_eq,hr.2.2]

variable [Countable L]

def Hits (m : ℕ → ℕ) (F : ℕ → Field L) (r : CellBase L → CellBase L)
    (D : ∀ n, Finset (F n).Y) : Prop :=
  ∀ n, (D n).card ≤ m n ∧ ∀ x, ∃ y ∈ D n, (r x,y) ∈ (F n).R

def Occurs (F : ℕ → Field L) (r : CellBase L → CellBase L)
    (D : ∀ n, Finset (F n).Y) : Prop :=
  ∀ n, ∀ y ∈ D n, ∀ x, ∃ x', sameP x' x ∧ (r x',y) ∈ (F n).R

def BoundedChoice (L : Type) [Countable L] (m : ℕ → ℕ) : Prop :=
  ∀ F : ℕ → Field L, ∃ r, Copy r ∧ ∃ D, Hits m F r D

def RecurrentChoice (L : Type) [Countable L] (m : ℕ → ℕ) : Prop :=
  ∀ F : ℕ → Field L, ∃ r, Copy r ∧ ∃ D, Hits m F r D ∧ Occurs F r D

/-- Detect positivity by any one countably indexed ideal, possibly
on a different target, using a pullback to that target. -/
theorem countable_ccc {X Z : Type} [MeasurableSpace Z] (J : X → Set (Set Z))
    (x : X) (A : ℕ → Type) [∀ n, MeasurableSpace (A n)]
    (I : ∀ n, Set (Set (A n))) (f : ∀ n, A n → Z)
    (hm : ∀ n, Measurable (f n)) (he : ∀ U, U ∈ J x ↔ ∀ n, f n ⁻¹' U ∈ I n)
    (hz : ∀ n, ∅ ∈ I n)
    (hc : ∀ n, BorelCCC (fun _ : Unit => I n) ()) : BorelCCC J x := by
  classical
  intro B hB hd
  let C (n : ℕ) := {U ∈ B | f n ⁻¹' U ∉ I n}
  have count (n : ℕ) : (C n).Countable := by
    let g (U : Set Z) := f n ⁻¹' U
    have dis {U V} (hu : U ∈ C n) (hv : V ∈ C n) (hne : U ≠ V) :
        Disjoint (g U) (g V) :=
      Set.disjoint_left.2 fun _ h₁ h₂ => Set.disjoint_left.1 (hd hu.1 hv.1 hne) h₁ h₂
    have him : (g '' C n).Countable := by
      apply hc n
      · rintro _ ⟨U,hU,rfl⟩
        exact ⟨(hB _ hU.1).1.preimage (hm n),hU.2⟩
      · rintro _ ⟨U,hU,rfl⟩ _ ⟨V,hV,rfl⟩ hn
        exact dis hU hV (fun e => hn (congrArg g e))
    refine Set.MapsTo.countable_of_injOn (f := g) (fun _ h => mem_image_of_mem g h) ?_ him
    intro U hu V hv h
    change g U = g V at h
    by_contra hn
    have hd' := dis hu hv hn
    rw [← h] at hd'
    apply hu.2
    change g U ∈ I n
    rw [show g U = ∅ from disjoint_self.1 hd']
    exact hz n
  apply (Set.countable_iUnion count).mono
  intro U hU
  have h := (hB U hU).2
  rw [he] at h
  obtain ⟨n,hn⟩ := not_forall.mp h
  exact mem_iUnion.2 ⟨n,hU,hn⟩

end InvariantsUniversality.LeastSupports.IdealJumpPortable
