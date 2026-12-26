import GuestCompletion
import PrimeCompletion

/-! The completed prime-field guest has exponent exactly q, even if the
host list is empty. For q=2 this is a complete metrizable Boolean group. -/
noncomputable section
namespace IU179
universe u
open Cardinal UniformSpace UniformSpace.Completion TopologicalSpace

variable {θ : Cardinal.{u}} {I : Type u} (H : I → Type u)
  [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]

def PrimeGuest (θ : Cardinal.{u}) (q : ℕ) : Prop :=
  ∃ (E : Type u) (_g : NormedAddCommGroup E),
    CompleteSpace E ∧ MetrizableSpace E ∧ IsTopologicalAddGroup E ∧
    AddMonoid.exponent E = q ∧ (∀ x : E, q • x = 0) ∧
    WeightAtMost E θ ∧ ∀ i, Omits (H i) E

theorem primeGuestOfTables (hθ : ℵ₀ ≤ θ) (T : Tables.{u}) (hT : #T.Coord ≤ θ)
    (hne : Nonempty T.Coord) (q : ℕ) (hq : Nat.Prime q)
    (h : ∀ {E : Type u} [NormedAddCommGroup E], ∀ v : T.Coord → E,
      Records T 4 v → ∀ i, Omits (H i) E) : PrimeGuest H θ q := by
  let _ := primeNorm T.allowed T.single T.scale T.scale_pos q
  let A := T.Coord →₀ ZMod q
  let E := Completion A
  have hc : #A ≤ θ := zmodSupports hθ hT q hq
  have hw : WeightAtMost E θ :=
    weightFromDense hθ (s := Set.range (coe' : A → E)) denseRange_coe
      (mk_range_le.trans hc)
  obtain ⟨hexp,hzero⟩ := exponentFromDense hq (toCompl (α := A))
    denseRange_coe (coe_injective A) hne
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,hexp,hzero,hw,
    h _ (T.primeRecords q hq).completion⟩

end IU179

#print axioms IU179.primeGuestOfTables
