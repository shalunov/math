import NativeSignedAdd1634

/-! Exact cardinal constants in both quotients of the named M₂/M₃ construction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj} {o : V.obj}

theorem preserve_from_one (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (cc : Chain P V.omegaOne) (j : (carrier c g o).Card (inc g o V.omegaOne)) :
    Preserves c g o := by
  rintro x ⟨m,rfl|l⟩
  · exact (world c g h).natural
  rcases V.laws.omegaOne_spec.2.2 x m l with rfl|t
  · exact j
  exact chain_preserves c g h cc ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩ m t

theorem first_scales {v : Scale V} {D : Orders v} (a : D.Choices) :
    CorrectScale D.ground_codes.m₂ a.stage.left V.empty v ∧
    CorrectScale D.ground_codes.m₃ a.stage.full (V.ordered V.empty V.empty) v := by
  have h := ((a.stage.factor _ _).mp a.top₃).1
  have m := first_one a
  have k := first_chain D
  exact ⟨scale_correct _ _ h (preserve_from_one _ _ h k.1 m.1) v,
    scale_correct _ _ a.top₃ (preserve_from_one _ _ a.top₃ k.2 m.2) v⟩

theorem prep_maps {v : Scale V} {D : Orders v} (a : D.Choices)
    {A B : V.obj} (u : V.AtMost A V.omega) {f : a.stage.left.Domain}
    (m : (carrier D.ground_codes.m₂ a.stage.left V.empty).Map f
      (inc a.stage.left V.empty A) (inc a.stage.left V.empty B)) :
    ∃ F, V.Map F A B ∧ inc a.stage.left V.empty F = f :=
  closed_map D.ground_codes.m₂ (add_closed _ _) _ ((a.stage.factor _ _).mp a.top₃).1 u m

end IU1634.Native
