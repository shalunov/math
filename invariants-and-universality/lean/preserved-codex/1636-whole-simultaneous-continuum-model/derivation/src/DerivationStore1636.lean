import DerivationDisplay1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

def Record (V : ZFCModel.{0}) (H : V.obj) :=
  H = datum V (hard V H) (soft V H) (arg V H) (res V H) ∧
  ∃ I, Display V (hard V H) (soft V H) (arg V H) I (res V H)

set_option maxHeartbeats 12000000 in
theorem recordDP (V : ZFCModel.{0}) : DP (singleC V) (Record V) := by
  unfold Record Display Conjugation.Record Semi Assoc Bracket op mul obj datum hard soft arg res
  apply DP.both
  · cells1634
  apply DP.some
  apply DP.both
  · apply DP.both
    · apply DP.both
      · cells1634
      apply DP.both
      · apply DP.graph
        · cells1634
        · apply sqDF
          cells1634
        cells1634
      cells1634
    cells1634
  apply DP.both
  · cells1634
  apply DP.both
  · cells1634
  apply DP.both
  · cells1634
  apply DP.both
  · cells1634
  apply DP.both
  · apply DP.graph
    · cells1634
    · apply sqDF
      cells1634
    cells1634
  cells1634

theorem record {P : V.obj} (t : Lie V.toSets X P o I M) : Record V (datum V X P o M) := by
  simp only [Record,datum,hard,soft,arg,res,π₀_pair,π₁_pair]
  exact ⟨True.intro,I,displayed.mpr t⟩

abbrev room (V : ZFCModel.{0}) :=
  cross V (shelf V) (cross V V.omegaTwo (V.power (TestsAt.cube V)))

theorem room_bound (u : ScaleAt V T) : V.AtMost (room V) T := by
  have h := IU16410.small_of_equinum u.2.2.2.2
  have f := higher (inf_two V) u.1
  exact product_low (cross_spec V _ _) f (shelf_bound u)
    (product_low (cross_spec V _ _) f (sub_bound (u.1.1.1.1 _ u.1.2.1))
      (IU16410.ZFCModel.trans (power_mono (cross_low
        (cross_low (V.refl_bound _) (V.refl_bound _)) (V.refl_bound _))) h))

theorem store {P : V.obj} (a : Lie V.toSets X P o I M) (b : V.sub X V.omegaTwo) :
    V.mem (datum V X P o M) (room V) := by
  let G := Conjugation.group a.1
  have t : V.sub M (TestsAt.cube V) := by
    have h := table_map.mp a.2.2.1
    intro z hz
    obtain ⟨u,hx,rfl⟩ := h.1 _ hz
    exact pair_mem (by
      obtain ⟨x,y,p,q,rfl⟩ := (cross_spec V _ _ _).mp hx
      exact pair_mem (b _ p) (b _ q)) (b _ (h.2 _ hx).1)
  have s := Conjugation.semi G
  exact pair_mem (stored s (by rw [obj,π₀_pair]; exact b)
    (Conjugation.record G).2.1) (pair_mem (b _ a.1.2.2.1) ((V.laws.power_spec _ _).mpr t))

end Derivation
end Interval
end IU1636.Relative
