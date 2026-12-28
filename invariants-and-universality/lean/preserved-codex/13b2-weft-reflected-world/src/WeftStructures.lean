import WeftCofinal
import IU13BLWoodin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open IU13B1.Large
variable {δ α κ η ρ : V.obj}

theorem iso_inaccessible (e : Inclusion V E) (t : Function.Surjective e.j)
    (v : Inaccessible V δ) : Inaccessible E (e.j δ) := by
  refine ⟨iso_card e t v.1,?_,iso_cofinal e t v.2.2.1,?_⟩
  · rw [←e.natural,e.mem]
    exact v.2.1
  intro y h
  obtain ⟨a,a₀,rfl⟩ := (e.members _ _).mp h
  obtain ⟨b,b₀,f⟩ := v.2.2.2 _ a₀
  rw [←iso_power e t]
  exact ⟨_,(e.mem _ _).mpr b₀,lift_bound e f⟩

theorem iso_codes (e : Inclusion V E) (t : Function.Surjective e.j) (n X U : V.obj) :
    codes E (e.j n) (e.j X) (e.j U) ↔ codes V n X U := by
  refine iso_forall t fun x => ?_
  rw [e.mem,iso_map e t]

theorem iso_column (e : Inclusion V E) (t : Function.Surjective e.j) (n X s u i : V.obj) :
    column E (e.j n) (e.j X) (e.j s) (e.j u) (e.j i) ↔ column V n X s u i := by
  unfold column
  rw [iso_map e t,iso_map e t]
  refine and_congr_right fun h => and_congr_right fun k => iso_forall t fun x => ?_
  rw [e.mem]
  refine imp_congr_right fun a => ?_
  rw [lift_app e h a,lift_app e k a]
  exact imp_congr (not_congr ⟨e.inj _ _,congrArg e.j⟩) ⟨e.inj _ _,congrArg e.j⟩

theorem iso_atom (e : Inclusion V E) (t : Function.Surjective e.j) (c : codes V n X U)
    (D i j : V.obj) (a : V.mem i n) (b : V.mem j n) (r : Prop) :
    atom E (e.j U) (e.j D) (e.j i) (e.j j) r ↔ atom V U D i j r := by
  refine iso_forall t fun s => ?_
  rw [e.mem,e.mem]
  refine iff_congr Iff.rfl (and_congr_right fun h => ?_)
  have m := (c s).mp h
  rw [lift_app e m a,lift_app e m b,e.mem]
  exact or_congr (and_congr Iff.rfl ⟨e.inj _ _,congrArg e.j⟩) Iff.rfl

end IU13B2.Dyadic.InternalTree.Loom
