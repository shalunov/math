import DiscreteTransition1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Discrete
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
open BorelHosts (Family Event)
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {D' : Tree V} {T' : Circle V}
variable {g h v R' S' : V.obj}
variable {P' : Words V A}
variable {μ : V.obj → V.obj → V.obj}
variable {s N : V.obj}

def Linear (V : ZFCModel.{0}) (S X M F h : V.obj) :=
  ∀ i, V.mem i S → ∀ x y, V.mem x (V.ev X i) → V.mem y (V.ev X i) →
    V.ev h (V.ordered i (V.ev (V.ev M i) (V.ordered x y))) =
      V.ev F (V.ordered (V.ev h (V.ordered i x)) (V.ev h (V.ordered i y)))

theorem linearDP (S X M F : V.obj) : DP (singleC V) (Linear V S X M F) := by
  unfold Linear
  cells1634

namespace Diagram
variable (u : Diagram V.toSets A S X M s d p) (l : Bundle V.toSets S X L)
include u in
theorem linear_iff :
    Linear V S X M F h ↔ ∀ i, V.mem i S → ∀ x y,
      V.mem x (V.app X i) → V.mem y (V.app X i) →
        V.ev h (V.ordered i (V.productAt (V.app M i) x y)) =
          V.ev F (V.ordered (V.ev h (V.ordered i x)) (V.ev h (V.ordered i y))) := by
  unfold Linear
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [u.1.eq hi,u.2.1.eq hi]
  apply forall_congr';intro x
  apply forall_congr';intro y
  apply forall_congr';intro b
  apply forall_congr';intro c
  rw [ev_map (table_map.mp (u.table hi)) (pair_mem b c)]
  rfl

include u l in
theorem linear_first (t : Table V.toSets Y F) (h' : Placed V.toSets S X M L Y F h) :
    Linear V S X M F h := by
  apply u.linear_iff.mpr
  intro i hi x y b c
  have j := cell l hi b
  have k := cell l hi c
  rw [ev_map h'.1 (cell l hi (u.pair hi b c)),ev_map h'.1 j,ev_map h'.1 k,
    ev_map (table_map.mp t) (pair_mem (h'.1.2 _ j).1 (h'.1.2 _ k).1)]
  exact (h'.2 _ hi _ _ b c).2

include u l in
theorem linear_next (G : GroupCode V) (e : V.mem a A) (m : V.Map h L G.carrier)
    (w : Linear V S X M G.mul h) : Linear V S X M G.mul (next V s d p G.id L a h) := by
  apply u.linear_iff.mpr
  intro i hi x y b c
  rw [u.next_at l e m G.unit_mem hi (u.pair hi b c),u.next_at l e m G.unit_mem hi b,
      u.next_at l e m G.unit_mem hi c]
  by_cases eq : i = V.app s a
  · subst i
    simp only [ite_true]
    have f := u.act e
    rw [ev_map f.1 (u.pair hi b c),f.2 _ _ b c,ev_map f.1 b,ev_map f.1 c]
    exact u.linear_iff.mp w _ (u.dst.2 _ e).1 _ _ (f.1.2 _ b).1 (f.1.2 _ c).1
  simp only [ite_eq_right eq]
  rw [ev_map (table_map.mp (Conjugation.native G).1) (pair_mem G.unit_mem G.unit_mem)]
  exact (G.unit_law _ G.unit_mem).1.symm
end Diagram

end Discrete
end Interval
end IU1636.Relative
