import IntervalPresentation1636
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

namespace Multiplication
variable {μ ν : V.obj → V.obj → V.obj}

abbrev shelf (V : ZFCModel.{0}) :=
  cross V (V.power V.omegaTwo) (V.power (TestsAt.cube V))

theorem shelf_bound (u : ScaleAt V T) : V.AtMost (shelf V) T :=
  have h := IU16410.small_of_equinum u.2.2.2.2
  product_low (cross_spec V _ _) (higher (inf_two V) u.1) h
    (IU16410.ZFCModel.trans (power_mono (cross_low
      (cross_low (V.refl_bound _) (V.refl_bound _)) (V.refl_bound _))) h)

theorem stored (h : Semi V H) (y : V.sub (obj V H) V.omegaTwo)
    (e : H = V.ordered (obj V H) (π₁ V H)) : V.mem H (shelf V) := by
  have c : V.sub (π₁ V H) (TestsAt.cube V) := by
    intro t ht
    obtain ⟨u,hx,rfl⟩ := h.2.1.1 _ ht
    exact pair_mem (by
      obtain ⟨x,z,p,q,rfl⟩ := (cross_spec V _ _ _).mp hx
      exact pair_mem (y _ p) (y _ q)) (y _ (h.2.1.2 _ hx).1)
  exact (cross_spec V _ _ _).mpr
    ⟨_,_,(V.laws.power_spec _ _).mpr y,(V.laws.power_spec _ _).mpr c,e⟩

theorem semiDP (V : ZFCModel.{0}) : DP (singleC V) (Semi V) := by
  unfold Semi
  apply DP.both
  · unfold obj
    cells1634
  apply DP.both
  · have a := fieldDF V false (DF.input V)
    exact DP.graph (fieldDF V true (DF.input V)) (crossBin V a a) a
  unfold Assoc mul obj
  cells1634

theorem count_all (u : ScaleAt V T) :
    ∃ U, Ambient V U ∧ V.AtMost U T ∧
      ∀ (X : V.obj) (μ : V.obj → V.obj → V.obj), Binary V μ → OnSet V X μ → Assoc V X μ →
        V.AtMost X V.omegaTwo → (∃ o, V.mem o X) → ∃ H, V.mem H U ∧ ∃ f, Embeds V X μ H f := by
  obtain ⟨U,h⟩ := V.defineSet (shelf V) (Semi V) (semiDP V)
  refine ⟨U,?_,IU16410.ZFCModel.trans (sub_bound (fun z t => ((h z).mp t).1)) (shelf_bound u),?_⟩
  · intro H t
    obtain ⟨a,b⟩ := (h H).mp t
    exact ⟨b,sub_bound ((V.laws.power_spec _ _).mp (first a))⟩
  rintro X μ d c a b ⟨o,x⟩
  obtain ⟨H,m,y,e,r⟩ := presentation d c a b x
  exact ⟨H,(h H).mpr ⟨stored m y e,m⟩,r⟩

end Multiplication
end Interval
end IU1636.Relative
