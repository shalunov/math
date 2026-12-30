import FirstJump.Internal.Shifted

open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal FirstJump.Internal.Shifted
open FirstJump.Minima.Internal (At CommonTest)
noncomputable section
namespace FirstJump.Internal.ShiftedClient
universe u
variable {M : Model.{u}} {H : M.obj}

/-- A receiver can use the selected coding threshold directly for all R.
This uses the reduction from the input to the coded vertex at each R. -/
example (ad : AD M) (dc : DC M) (f : MapsDegrees M H)
    (u : OnCone (At (pull M H) TLe))
    (c : Minima.Internal.Cofinal (At (pull M H) CommonTest)) :
    ∃ E d v β C τ μ, Selection (pull M H) E d v β C τ μ ∧
      ∃ b : Real M, ∀ x, TLe b x → ∀ R,
        let z := Coding.Internal.v
          (Coding.Internal.plan (Majorants.Internal.L2.grid (tables C) (chartRow d))) x R
        Minimum (K (β z) (Names (C z))) (μ z) ∧ MartinLof (join x R) (μ z) := by
  obtain ⟨E,d,v,β,C,τ,μ,h⟩ := iv_graph ad dc f u c
  obtain ⟨b,p⟩ := h.degree
  refine ⟨E,d,v,β,C,τ,μ,h,b,fun x g R => ?_⟩
  exact ⟨(h.params.decode _).2.2,random_down ((degree_eq _ _).mp (p x g R)).2
    (h.params.random _)⟩

#check @iv
#check @iv_graph
#check @Selection.matches
#check @Selection.fair
#check @Selection.clock
#check @Selection.degree
#check @Parameters.closed
#check @Parameters.rows
#print axioms FirstJump.Internal.Shifted.iv_graph
end FirstJump.Internal.ShiftedClient
