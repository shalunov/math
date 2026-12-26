import IUGHCode
import IUGHDimension

/-! Adjacency codes on the fixed standard Borel carrier in Appendix A.1.1. -/

open Set MeasureTheory
namespace IUA11

variable (X : Type) [MeasurableSpace X] [StandardBorelSpace X]

def graph (c : Code) : SimpleGraph X where
  Adj x y := x ≠ y ∧ (x,y) ∈ read (X × X) c ∧ (y,x) ∈ read (X × X) c
  symm := by constructor; rintro x y ⟨hn,ha,hb⟩; exact ⟨hn.symm,hb,ha⟩
  loopless := ⟨fun x h => h.1 rfl⟩

def Good (c : Code) : Prop := Valid c ∧
  ∀ x y : X, (x,y) ∈ read (X × X) c ↔ (graph X c).Adj x y

def Target : Set Code :=
  {c | Good X c ∧ Nonempty ((graph X c).LocallyFinite) ∧
    (∃ d : ℕ, ∀ v, ((graph X c).neighborSet v).ncard ≤ d) ∧
    ∃ d, Dim (graph X c) d}

end IUA11
