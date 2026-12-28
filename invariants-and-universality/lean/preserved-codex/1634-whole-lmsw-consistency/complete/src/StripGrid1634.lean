import GlassPositive1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Strip
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w i' j' : V.obj}
open Glass.System (assemble)


structure Grid (V : ZFCModel.{0}) where
  X : V.obj
  B : V.obj
  J : V.obj
  C : V.obj
  Y : V.obj
  coords : V.Product V.omegaTwo V.omega X
  pair : V.Product V.omegaTwo V.omegaOne B
  table : V.Map J B V.omegaTwo
  inj : V.InjOn J B
  cond : ∀ q, V.mem q C ↔ (add V X V.omega).valid q
  small : V.AtMost C V.omegaTwo
  forms : V.Product V.omegaOne C Y

theorem exists_grid (V : ZFCModel.{0}) : Nonempty (Grid V) := by
  obtain ⟨X,x⟩ := V.cartesian V.omegaTwo V.omega
  obtain ⟨B,b⟩ := V.cartesian V.omegaTwo V.omegaOne
  have i := inf_two V
  obtain ⟨J,m,j⟩ := product_low b i (V.refl_bound _)
    (sub_bound (i.1.1.1 _ V.laws.omegaTwo_spec.2.1))
  obtain ⟨C,c,n⟩ := grid_size i (product_low x i (V.refl_bound _) (sub_bound (inf_sub i)))
  obtain ⟨Y,y⟩ := V.cartesian V.omegaOne C
  exact ⟨⟨X,B,J,C,Y,x,b,m,j,c,n,y⟩⟩

namespace Grid
variable {s : Grid V}

abbrev order (s : Grid V) := add V s.X V.omega
abbrev code (s : Grid V) := add_coded V s.X V.omega
abbrev addr (s : Grid V) (i j : V.obj) := V.ordered (val2 V s.J i j) V.empty

theorem chain (s : Grid V) : Chain s.order V.omega :=
  grid_ccc s.coords (V.laws.K_spec.1.1.1.1 _ (IU16410.two_lt_K V))

theorem axioms (g : Generic s.order G) (h : o ∈ G) : (carrier s.code g o).ZFC :=
  zfc_of_preservation _ _ h (ccc_preserves _ _ h s.chain)

abbrev space (g : Generic s.order G) (h : o ∈ G) := model _ _ _ (axioms g h)

theorem point (s : Grid V) (hi : V.mem i V.omegaTwo) (hj : V.mem j V.omegaOne) :
    V.mem (s.addr i j) s.X := pair_of s.coords (ev_mem s.table (pair_of s.pair hi hj))
      V.laws.infinity.1.1

theorem distinct (hi : V.mem i V.omegaTwo) (hj : V.mem j V.omegaOne)
    (hu : V.mem u V.omegaTwo) (hv : V.mem w V.omegaOne)
    (e : s.addr i j = s.addr u w) : i = u ∧ j = w :=
  ordered_inj (M:=V) (ev_inj s.table s.inj (pair_of s.pair hi hj) (pair_of s.pair hu hv)
    (ordered_inj (M:=V) e).1)

theorem inject (g : Generic s.order G) (h : o ∈ G) :
    (space g h).AtMost (space g h).omegaTwo ((space g h).power (space g h).omega) := by
  obtain ⟨F,b,_,_⟩ := (world s.code g h).interpretation
  exact grid_lower s.code g h (axioms g h) s.coords g (g.name F) (b g)

end Grid
end Strip
end
end IU1634.Native
