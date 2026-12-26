import IU632J
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {V : Type u} (e : V → V → Prop)

def readBit (w p a i : V) := ∃ y n, e y a ∧ e n w ∧
  ∀ j, e j w → ¬ e j n → app e p j i → e j y

theorem columns {w p a x r : V}
    (cof : ∀ i m n, e i w → e m w → e n w →
      ∃ j, e j w ∧ ¬ e j m ∧ ¬ e j n ∧ app e p j i)
    (code : ∀ i j, e i w → e j w → app e p j i → (e j x ↔ e i r))
    (hx : e x a)
    (agree : ∀ y, e y a → ∃ m, e m w ∧ ∀ j, e j w → ¬ e j m → (e j x ↔ e j y))
    (i : V) (hi : e i w) : readBit e w p a i ↔ e i r := by
  constructor
  · intro h
    obtain ⟨y, n, hy, hn, ht⟩ := h
    obtain ⟨m, hm, he⟩ := agree y hy
    obtain ⟨j, hj, h₁, h₂, hp⟩ := cof i m n hi hm hn
    exact (code i j hi hj hp).mp ((he j hj h₁).mpr (ht j hj h₂ hp))
  · exact fun h => ⟨x, i, hx, hi, fun j hj _ hp => (code i j hi hj hp).mpr h⟩

end InvariantsUniversality.Chapter6.InternalJ
