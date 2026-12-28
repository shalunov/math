import PaletteSpace1636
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
namespace Palette
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier} {P₃ : Presentation V D'.carrier}
variable {φ : V.obj → Point G} {ψ' : V.obj → Point H}
variable {b₁ : V.AtMost G.carrier V.omega} {b₂ : V.AtMost H.carrier V.omega}
variable {space : ∀ f, V.mem f X ↔ V.Map f (Inputs G H) D'.carrier}
variable {m' : Matrix I J G H D'} {M' : Matrix (Tag V) (Tag V) G H D'}

def cellRow (m : Matrix I J G H D') (i j p : V.obj) :=
  (m.val i j (Point.read G (π₀ V p)) (Point.read H (π₁ V p))).v

def row (m : Matrix I J G H D') (i j : V.obj) :=
  vec V (Inputs G H) (cellRow m i j)

theorem cellRowD (m : Matrix I J G H D') (i j : V.obj) : InternalFn V (cellRow m i j) :=
  fun p => (m.df (DF.const _ _) (DF.const _ _) (DG.read (fieldDF _ false p))
    (DG.read (fieldDF _ true p))).val

theorem rowD (m : Matrix I J G H D') : Binary V (row m) := by
  intro _ _ i j a b
  exact vectorsDF (φ:=fun z => cellRow m (i z) (j z)) (fun _ => cellRowD _ _ _)
    (m.df a.up.up b.up.up (DG.read (fieldDF _ false (DF.here _)))
      (DG.read (fieldDF _ true (DF.here _)))).val

theorem rowMap (m : Matrix I J G H D') (i j : V.obj) :
    V.Map (row m i j) (Inputs G H) D'.carrier :=
  vector (cellRowD _ _ _) (fun _ _ => Point.mem _)

theorem rowAt (m : Matrix I J G H D') (i j : V.obj) (x : Point G) (y : Point H) :
    atCell D' (row m i j) x y = m.val i j x y := by
  have h := pair_mem x.mem y.mem
  rw [atCell,ev_map (rowMap m i j) h]
  unfold row
  rw [Interval.value (cellRowD _ _ _) h]
  simp only [cellRow,π₀_pair,π₁_pair,Point.read_v]

theorem rowMem (s : ∀ f, V.mem f X ↔ V.Map f (Inputs G H) D'.carrier)
    (a : V.mem i I) (b : V.mem j J) :
    V.mem (row m' i j) (PaletteSpace G H D' X) := by
  refine (member s).mpr ⟨rowMap _ _ _,?_,?_⟩
  · intro x y z
    rw [rowAt,rowAt,rowAt,m'.left i a j b]
  intro x y z
  rw [rowAt,rowAt,rowAt,m'.right i a j b]

def Universal (M : Matrix (Tag V) (Tag V) G H D') :=
  ∀ I, V.AtMost I (V.power V.omega) → ∀ m : Matrix I I G H D',
    ∃ f, V.Map f I (Tag V) ∧ V.InjOn f I ∧ ∀ i, V.mem i I → ∀ j, V.mem j I →
      ∀ x y, M.val (V.ev f i) (V.ev f j) x y = m.val i j x y
end Palette
end Interval
end IU1636.Relative
