module
public import Ties

@[expose] public section
namespace EAC.ResultI

/-- Theorem result (i), TeX lines 76–80. The ambient dimension n is arbitrary.
    The projection bound excludes a dominant triple of additive coordinates. -/
def Target : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ V : Set (Point n),
    ClosedG V → Irred V → Free V → Rotund V →
    ¬ AtLeast V Prod.fst 3 → ∃ x : Vec n, (x, fun j => Complex.exp (x j)) ∈ V

theorem target_exact : Target ↔ EAC.ExistenceTarget := by
  constructor
  · intro h n hn V hv hs
    exact h n hn V hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hs
  · intro h n hn V hc hi hf hr hs
    exact h n hn V ⟨hc,hi,hf,hr⟩ hs

end EAC.ResultI
