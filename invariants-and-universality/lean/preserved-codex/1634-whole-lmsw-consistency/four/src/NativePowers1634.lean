import NativeCohenLower1634
import OldOrdinals16410

/-! Ground and M₂ countable powers, CH in M₂, and the exact continuum
in M₃. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj} {o k : V.obj}

theorem count_power (v : Scale V) : V.CountablePower v.c := by
  obtain ⟨F,f⟩ := V.map_space V.omega v.c
  refine ⟨F,f,antisymm ?_ (V.constants f)⟩
  obtain ⟨T,d⟩ := V.cartesian V.omega v.c
  have ik := higher (inf_two V) v.third.1
  have l := product_low d ik (sub_bound (inf_sub ik)) (V.refl_bound _)
  apply small_sets (inf_two V) (IU16410.ZFCModel.trans l (sym_bound v.third.2)) _ ik
    (IU16410.small_of_equinum v.third.2)
  intro t ht
  have m := (f _).mp ht
  refine ⟨?_,IU16410.ZFCModel.trans (graph_size m) (sub_bound (inf_sub (inf_two V)))⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := m.1 _ hz
  exact (d _).mpr ⟨_,_,hi,(m.2 _ hi).1,rfl⟩

theorem count_power_lift (e : Coded V P) (cl : Closed P) (g : Generic P G) (h : o ∈ G)
    (t : V.CountablePower k) : (carrier e g o).CountablePower (inc g o k) := by
  obtain ⟨F,f,j⟩ := t
  refine ⟨inc g o F,?_,inc_equi e g h j⟩
  intro a
  constructor
  · intro m
    obtain ⟨t,ht,rfl⟩ := (inc_members g h _ _).mp m
    exact (inc_map e g h ((f _).mp ht)).1
  · intro m
    obtain ⟨t,u,rfl⟩ := closed_map e cl g h (V.refl_bound V.omega) (B:=k) m
    exact (inc_mem e g h _ _).mpr ((f _).mpr u)

theorem cantor_lower (V : ZFCModel.{0}) : V.AtMost V.omegaOne (V.power V.omega) := by
  obtain ⟨a,o,e⟩ := V.laws.choice (V.power V.omega)
  rcases ord_compare o V.laws.omegaOne_spec.1.1 with u|l
  · exact IU16410.ZFCModel.trans (sub_bound u) (sym_bound e)
  exact (V.cantor _ (IU16410.ZFCModel.trans (IU16410.small_of_equinum e) (below_one l))).elim

theorem first_powers {v : Scale V} {D : Orders v} (a : D.Choices) :
    let E := carrier D.ground_codes.m₂ a.stage.left V.empty
    let W := carrier D.ground_codes.m₃ a.stage.full (V.ordered V.empty V.empty)
    let K := inc a.stage.full (V.ordered V.empty V.empty) v.c
    E.Equinum (E.power E.omega) E.omegaOne ∧ E.CountablePower (inc a.stage.left V.empty v.c) ∧
    W.Equinum (W.power W.omega) K ∧ W.CountablePower K := by
  let E := model _ _ _ (first_scales a).1.1
  let W := model _ _ _ (first_scales a).2.1
  have b := first_upper a
  have r : W.Equinum (W.power W.omega) (inc a.stage.full (V.ordered V.empty V.empty) v.c) :=
    antisymm (M:=W) b.2 (right_lower D.large a.stage _ a.top₃ (first_scales a).2.1)
  exact ⟨antisymm (M:=E) b.1 (cantor_lower E),
    count_power_lift _ (add_closed _ _) _ ((a.stage.factor _ _).mp a.top₃).1 (count_power v),
    r,IU16410.continuum_power W r⟩
end
end IU1634.Native
