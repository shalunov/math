module
public import StrictTraceDirection16
public import StrictActualOneFace16
public import StrictFromFour14
@[expose] public section
open Set
namespace EAC.ResultI.Toric16.General16
/-- Actual nonzero one-divisor trace, for every irreducible fixed-additive
torus variety in its intrinsic algebraic dimension. -/
theorem actual_trace_face (n:ℕ):TraceFace n:=fun _ _ _ M L=>StrictCone.Trace16.actual_one_face M _ L

/-- Unconditional GoodDirection for every actual EAC strict specialized
surface fibre with the stated test, in arbitrary ambient dimension. -/
theorem actual_goodDirection {d:ℕ} {W V:Set (Point (d+2))} {R} {X}
    (fib:FiberModel V R W) (hx:InitialComponent V X) (ft:FiberTest W X):GoodDirection W X:=
  goodDirection_of_trace (actual_trace_face _) fib hx ft

/-- The original all-rank EAC GoodCone obligation, with no residue,
tropical fan, or resolution axiom. -/
theorem actual_goodCone : GoodCone:=by
  apply StrictCone.goodCone_iff_from_four.mpr
  intro n hn V W R X surf st req fib hx ft
  obtain ⟨d,rfl⟩:∃d,n=d+2:=⟨n-2,by omega⟩
  exact actual_goodDirection fib hx ft
end EAC.ResultI.Toric16.General16
end
