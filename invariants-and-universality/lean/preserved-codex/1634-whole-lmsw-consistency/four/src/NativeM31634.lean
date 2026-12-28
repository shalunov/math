import NativeFaceRead1634

/-! Part (a) on the named ordinary membership quotients, including
the four individual omitted-coordinate maps for every internal guest.
The proof uses the countable-power construction separately on each side
of the final Cohen step. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

open IU1634.Syntax.LMSW
variable {V : ZFCModel.{0}} {v : Scale V} {D : Orders v}

def NamedM3 (a : D.Choices) : Prop :=
  let E := carrier D.ground_codes.m₂ a.stage.left V.empty
  let p := V.ordered V.empty V.empty
  let W := carrier D.ground_codes.m₃ a.stage.full p
  let k := inc a.stage.left V.empty v.c
  let K := inc a.stage.full p v.c
  World D.ground_codes.m₂ a.stage.left V.empty ∧
  World D.ground_codes.m₃ a.stage.full p ∧
  CorrectScale D.ground_codes.m₂ a.stage.left V.empty v ∧
  CorrectScale D.ground_codes.m₃ a.stage.full p v ∧
  E.Equinum (E.power E.omega) E.omegaOne ∧ E.CountablePower k ∧ Four E k ∧
  W.Equinum (W.power W.omega) K ∧ W.CountablePower K ∧ Four W K

theorem named_m3 (a : D.Choices) : NamedM3 a := by
  obtain ⟨i,j⟩ := first_scales a
  obtain ⟨b,k,c,u⟩ := first_powers a
  exact ⟨world _ _ ((a.stage.factor _ _).mp a.top₃).1,world _ _ a.top₃,i,j,b,k,
    Face.four_universal (V:=model _ _ _ i.1) i.2.2.1 k,c,u,
    Face.four_universal (V:=model _ _ _ j.1) j.2.2.1 u⟩

theorem ordinary_m3 (h : Syntax.Con Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ M.GCH ∧
      ∃ v : Scale M, ∃ D : Orders v, ∃ a : D.Choices, NamedM3 a := by
  obtain ⟨M,n,g,v,D,a,_⟩ := ordinary_products h
  exact ⟨M,n,g,v,D,a,named_m3 a⟩

theorem con_four (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence Syntax.fourCode.test) := by
  obtain ⟨M,_,_,v,D,a,_,_,_,j,_,_,_,b,_,f⟩ := ordinary_m3 h
  exact Syntax.four_iff.mpr ⟨model _ _ _ j.1,_,j.2.2.1,b,f⟩

end IU1634.Native
