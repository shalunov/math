module
public import StrictFibreImmersion14
public import StrictGenericPrincipal15
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial Cardinal
namespace EAC.ResultI.StrictCone
open Normal14
variable {d : ℕ} {V W : Set (Point (d+2))} {R : Point (d+2) → Prop}

/-- One actual complex point at which the given request holds, the fibre
has an honest d-dimensional holomorphic immersion, and every postselected
integer matrix and germ on its fixed level obey the sliced Ax upper bound. -/
theorem simultaneous_immersed_slice {ι : Type} [Countable ι]
    (fib : FiberModel V R W) (H : Submodule ℂ (Vec (d+2)))
    (plane : finrank ℂ H=2) (ft : FiberTest W (H : Set (Vec (d+2))))
    (Q : ι → MvPolynomial (Signals (d+2)) ℂ) (nz : ∀ i,∃ p∈W,eval (signals p) (Q i)≠0) :
    ∃ w∈W,(∀ i,eval (signals w) (Q i)≠0) ∧ R w ∧ ImmersionAt d W w ∧ SliceUpperAt W H w := by
  have immer : ∃ f, Principal W (ImmersionAt d W) f := by simpa using fibre_immersion_principal fib
  apply generic_inside_principal _ fib.good Q nz
  intro j inst U hU
  apply generic_inside_principal _ immer U hU
  exact fun B hn => simultaneous_slice_upper fib H plane ft B hn

end EAC.ResultI.StrictCone
end
