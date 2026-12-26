import FieldTransport251

/-! Least-Supports 1053–1057 and 1207–1210. Only the two specializations
of the same external §2.5.4 statement remain as inputs. -/
namespace LS.IdealPrime.Transport251

theorem oneField {L : Type} [Nonempty L] [Subsingleton L] (one : CellTheorem L) :
    IdealField.{0,0} OneColumn :=
  transport (singletonColumns L) one

theorem omegaField (omega : CellTheorem ℕ) : IdealField.{0,0} ℕ :=
  transport (Equiv.refl ℕ) omega

/-- Both continuous injective copy statements and both directed primeness statements. -/
def EventualEquality {Y : Type} [MeasurableSpace Y] (F : Setoid Y) : Prop :=
  (∀ f : X OneColumn → Y, Measurable f → Hom F f → SingleClass F f) ∧
  (∀ f : X ℕ → Y, Measurable f → Hom F f → SingleClass F f) ∧
  DirectedPrime OneColumn F ∧ DirectedPrime ℕ F

theorem eventual_equality_of_254 {L : Type} [Nonempty L] [Subsingleton L]
    (one : CellTheorem L) (omega : CellTheorem ℕ)
    {Y : Type} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Setoid Y} (I : Idealistic F) : EventualEquality F :=
  ⟨idealprime_one (oneField one) I, idealprime_omega (omegaField omega) I,
    directed_one (oneField one) I, directed_omega (omegaField omega) I⟩

end LS.IdealPrime.Transport251
