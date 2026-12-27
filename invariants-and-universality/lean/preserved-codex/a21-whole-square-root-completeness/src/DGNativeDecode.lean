import DGNativeCentered
import DDClosed
namespace ToralAbC.Nested.DualGauge
open Descent.Shift
open Symbolic Decoration
open MeasureTheory Set Filter
noncomputable section
abbrev CenterAddress (T : Trees) (n : Nat) := ℤ × Variable.Row T (n+2)

def centerAt (T : Trees) (e : Tolerances) (n : Nat)
    (x : Tape Letter) (p : CenterAddress T n) : Prop :=
  p.1 ≤ 0 ∧ 0 < p.1+(angleAt T e (n+2)).q ∧
    Paired.triple x p.1 (twisted T e (n+2) p.2) (angleAt T e (n+2)).q

theorem centerAt_closed (T : Trees) (e : Tolerances) (n : Nat) (p : CenterAddress T n) :
    IsClosed {x | centerAt T e n x p} := by
  unfold centerAt Paired.triple
  exact (Paired.fixed_closed _).inter <| (Paired.fixed_closed _).inter <|
    (Paired.occurs_closed _ _).inter <| (Paired.occurs_closed _ _).inter (Paired.occurs_closed _ _)

def decodeCenter (T : Trees) (e : Tolerances) (n : Nat) (x : Tape Letter) :
    Option (CenterAddress T n) := by
  classical
  exact if h : ∃ p, centerAt T e n x p then some (Classical.choose h) else none

theorem decodeCenter_some (T : Trees) (e : Tolerances) (n : Nat) (x : Tape Letter)
    (p : CenterAddress T n) : decodeCenter T e n x = some p ↔ centerAt T e n x p := by
  classical
  unfold decodeCenter
  split
  · rename_i h
    have hch := Classical.choose_spec h
    constructor
    · intro hp
      exact (Option.some.inj hp) ▸ hch
    · intro hp
      rw [centered_position_and_row_unique T e n x _ p hch hp]
  · rename_i h
    constructor
    · intro he
      cases he
    · intro hp
      exact False.elim (h ⟨p,hp⟩)

theorem decodeCenter_measurable [MeasurableSpace Letter] [BorelSpace Letter]
    (T : Trees) (e : Tolerances) (n : Nat) :
    letI : MeasurableSpace (Option (CenterAddress T n)) := ⊤
    Measurable (decodeCenter T e n) := by
  classical
  let F := decodeCenter T e n
  have hS (p : CenterAddress T n) : MeasurableSet {x | F x = some p} := by
    convert (centerAt_closed T e n p).measurableSet using 1
    ext x
    exact decodeCenter_some T e n x p
  have hN : MeasurableSet {x | F x = none} := by
    have he : {x | F x = none} = (⋃ p : CenterAddress T n, {x | F x = some p})ᶜ := by
      ext x
      simp only [mem_ofPred_eq,mem_compl_iff,mem_iUnion]
      cases hp : F x <;> simp
    rw [he]
    exact (MeasurableSet.iUnion hS).compl
  intro u _
  have hpre : F ⁻¹' u = ⋃ s : u, {x | F x = s.val} := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨⟨F x,hx⟩,rfl⟩
    · rintro ⟨⟨z,hz⟩,hx⟩
      rwa [hx]
  change MeasurableSet (F ⁻¹' u)
  rw [hpre]
  apply MeasurableSet.iUnion
  intro s
  cases s.val with
  | none => exact hN
  | some p => exact hS p
theorem ae_eventual_decode [MeasurableSpace Letter] (T : Trees) (e : Tolerances)
    (μ : Measure (Tape Letter)) (hμ : ∀ᵐ x ∂μ, Paired.paths T e x) :
    ∀ᵐ x ∂μ, ∃ j : ∀ k, Variable.Row T k, ∀ᶠ n in atTop,
      ∃ z : ℤ, decodeCenter T e n x = some (z,j (n+2)) := by
  filter_upwards [hμ] with x hx
  obtain ⟨j,hj⟩ := hx
  refine ⟨j,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hj
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨z,h₁,h₂,h₃,h₄,h₅⟩ := (hN (n+1) (by omega)).1
  exact ⟨z,(decodeCenter_some T e n x _).mpr ⟨h₁,h₂,h₃,h₄,h₅⟩⟩
end
end ToralAbC.Nested.DualGauge
