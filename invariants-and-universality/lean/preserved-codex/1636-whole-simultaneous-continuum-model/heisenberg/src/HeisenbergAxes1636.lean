import HeisenbergBorel1636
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
namespace Heisenberg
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {A' : Twist b'} {K' : Point G → Prop} {c' : Character K' D}

variable (A : Twist (null G H))

def row : Arrow A.H G where
  val x := left G x.v
  df d := leftD d.val
  times _ _ := by rw [A.times,mul,wrap_left]

def col : Arrow A.H H where
  val x := right H x.v
  df d := rightD d.val
  times _ _ := by rw [A.times,mul,wrap_right];exact mul_one _

theorem row_eq (x : Point G) (y : Point H) : (row A).val (A.pair x y) = x := wrap_left x y
theorem col_eq (x : Point G) (y : Point H) : (col A).val (A.pair x y) = y := wrap_right x y
theorem projections {x y : Point A.H}
    (a : (row A).val x = (row A).val y) (b : (col A).val x = (col A).val y) : x=y := by
  obtain ⟨x,u,rfl⟩ := A.decompose x
  obtain ⟨y,v,rfl⟩ := A.decompose y
  rw [row_eq,row_eq] at a
  rw [col_eq,col_eq] at b
  exact A.same.mpr ⟨a,b⟩

def both (q : Arrow T' G) (r : Arrow T' H) : Arrow T' A.H where
  val x := A.pair (q.val x) (r.val x)
  df h := A.pairD (q.df h) (r.df h)
  times x y := by
    rw [q.times,r.times,A.product]
    exact congrArg (A.pair _) (mul_one _).symm

theorem both_inj (q : Arrow T' G) (r : Arrow T' H) (i : Function.Injective q.val) :
    Function.Injective (both A q r).val := fun _ _ e => i (A.same.mp e).1

def entry (w : Bilinear G H D) : Bilinear A.H A.H D where
  val x y := w.val ((row A).val x) ((col A).val y)
  df d e := w.df ((row A).df d) ((col A).df e)
  left x y z := by rw [Arrow.times,w.left]
  right x y z := by rw [Arrow.times,w.right]

theorem entry_eq (w : Bilinear G H D) (x x' : Point G) (y y' : Point H) :
    (entry A w).val (A.pair x y) (A.pair x' y') = w.val x y' := by
  change w.val ((row A).val _) ((col A).val _) = _
  rw [row_eq,col_eq]

theorem presentation {R : Presentation V D.carrier}
    (l : Law P₁) (m : Law P₂) (d : Law R)
    {w : Bilinear G H D} (b : w.Borel P₁ P₂ R) (B : Twist (entry A w)) :
    ∃ Q : Presentation V B.H.carrier, Law Q := by
  obtain ⟨P,g,e⟩ := chart A l m (null_borel _ _)
  have t : (entry A w).Borel P P R := by
    intro Z S x y k h i
    exact b k (Law.read (Charts.fst _ _ k (e.mp h))) (Law.read (Charts.snd _ _ k (e.mp i)))
  obtain ⟨Q,q,_⟩ := chart B g d t
  exact ⟨Q,q⟩

end Heisenberg
end Interval
end IU1636.Relative
