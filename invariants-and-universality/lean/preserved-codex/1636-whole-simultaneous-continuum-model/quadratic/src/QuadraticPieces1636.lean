import InterpolationFrame1636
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
namespace Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}

def Piece (P : Space s) (I B x U y : V.obj) :=
  V.mem y P.X ∧ ∀ i, V.mem i I →
    (V.mem (V.ev B i) U → V.ev y i = V.ev x i) ∧ (¬ V.mem (V.ev B i) U → V.ev y i = s.z)

def Supported (s : Scalars V) (I B x U : V.obj) :=
  ∀ i, V.mem i I → ¬ V.mem (V.ev B i) U → V.ev x i = s.z

theorem read_zero (a : Axes P I f) (h : V.mem i I) : V.ev P.O i = s.z := (a.coord h).zero
theorem read_add (a : Axes P I f) (h : V.mem i I) (u : V.mem x P.X) (v : V.mem y P.X) :
    V.ev (P.plus x y) i = (line s).plus (V.ev x i) (V.ev y i) := (a.coord h).add u v
theorem read_scale (a : Axes P I f) (h : V.mem i I) (u : V.mem k s.base) (v : V.mem y P.X) :
    V.ev (P.scale k y) i = (line s).scale k (V.ev y i) := (a.coord h).smul u v
theorem typed (a : Axes P I f) (h : V.mem i I) (u : V.mem x P.X) :
    V.mem (V.ev x i) (line s).X := (a.coord h).into u

theorem piece (a : Axes P I f) (B U : V.obj) :
    ∀ ⦃x⦄, V.mem x P.X → ∃ y, Piece P I B x U y := by
  refine a.spans.ind (r:=fun x => ∃ y, Piece P I B x U y) (by unfold Piece;cells1634)
    ⟨P.O,P.zero,fun _ m => ⟨fun _ => rfl,fun _ => read_zero a m⟩⟩ ?_ ?_ ?_
  · rintro x y u v ⟨p,h,l⟩ ⟨q,k,t⟩
    refine ⟨_,P.add h k,fun i m => ?_⟩
    rw [read_add a m h k,read_add a m u v]
    constructor
    · intro z
      rw [(l _ m).1 z,(t _ m).1 z]
    intro z
    rw [(l _ m).2 z,(t _ m).2 z]
    exact (line s).right (line s).zero
  · rintro k y u v ⟨q,h,t⟩
    refine ⟨_,P.smul u h,fun i m => ?_⟩
    rw [read_scale a m u h,read_scale a m u v]
    constructor
    · intro z
      rw [(t _ m).1 z]
    intro z
    rw [(t _ m).2 z]
    exact (line s).sz u
  intro j m
  refine ⟨a.mem m,?_⟩
  by_cases h : V.mem (V.ev B j) U
  · refine ⟨_,a.mem m,fun i k => ⟨fun _ => rfl,fun u => ?_⟩⟩
    rw [a.entry m k,dot,ite_eq_right (show i ≠ j by rintro rfl;exact u h)]
  refine ⟨P.O,P.zero,fun i k => ⟨fun u => ?_,fun _ => read_zero a k⟩⟩
  rw [read_zero a k,a.entry m k,dot,ite_eq_right (show i ≠ j by rintro rfl;exact h u)]

theorem Piece.empty (a : Axes P I f) (d : Piece P I B x U y)
    (u : ∀ i, V.mem i I → ¬V.mem (V.ev B i) U) : y = P.O :=
  ev_ext (a.maps d.1) (a.maps P.zero) (fun _ k => ((d.2 _ k).2 (u _ k)).trans (read_zero a k).symm)

end Quadratic
end Interval
end IU1636.Relative
