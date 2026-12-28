import RationalDual1636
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
namespace Rational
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
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}

theorem collect_rows (L : Dual H D) (w : Bilinear G H D) :
    ∃ p : Arrow G L.H, ∀ x y, L.eval.val (p.val x) y = w.val x y := by
  obtain ⟨_,t⟩ := V.defineRel G.carrier L.H.carrier
    (fun x f => ∀ y, L.eval.val (Point.read L.H f) y = w.val (Point.read G x) y)
    (IU16410.DP.allG (IU16410.DP.eqG
      (L.eval.df (DG.read DF.here1) (DG.read (DF.here _)))
      (w.df (DG.read DF.here2) (DG.read (DF.here _)))))
  obtain ⟨f,m,k⟩ := select t (fun x _ => by
    obtain ⟨z,h⟩ := L.chars (Residue.right w (Point.read G x))
    exact ⟨_,z.mem,by rw [Point.read_v];exact h⟩)
  have e (x : Point G) (y) : L.eval.val (Residue.read L.H f x) y = w.val x y := by
    have r := k _ x.mem y
    rw [Point.read_v] at r
    rw [Residue.read,ev_map m x.mem]
    exact r
  refine ⟨⟨Residue.read L.H f,fun x => Residue.readD (DF.const _ _) x,?_⟩,e⟩
  intro x y
  apply L.ext
  intro z
  rw [L.eval.left,e,e,e,w.left]

theorem extend_first (h : Abelian H) (c : Clear H) (a : Abelian T')
    (d : Abelian D) (v : Divisible D) (p : Arrow G T') (w : Bilinear G H D)
    (z : ∀ x, p.val x=1 → ∀ y, w.val x y = 1) :
    ∃ b : Bilinear T' H D, ∀ x y, b.val (p.val x) y = w.val x y := by
  obtain ⟨L⟩ := dual H d
  obtain ⟨q,u⟩ := collect_rows L w
  obtain ⟨r,e⟩ := through a L.swap (L.divisible h c d v) p q (fun x b =>
    L.ext (fun y => (u x y).trans ((z x b y).trans (Residue.left L.eval y).one.symm)))
  exact ⟨⟨fun x y => L.eval.val (r.val x) y,fun x y => L.eval.df (r.df x) y,
    fun _ _ _ => by rw [r.times,L.eval.left],fun x => L.eval.right (r.val x)⟩,
    fun x y => by change L.eval.val _ y = _;rw [e,u]⟩

def flip (w : Bilinear G H D) : Bilinear H G D where
  val x y := w.val y x
  df x y := w.df y x
  left x y z := w.right z x y
  right x y z := w.left y z x

theorem extend_clear (h : Abelian H) (c : Clear H) (a : Abelian T') (b : Clear T')
    (g : Abelian W') (d : Abelian D) (v : Divisible D)
    (p : Arrow G T') (q : Arrow H W') (i : Function.Injective p.val)
    (j : Function.Injective q.val) (w : Bilinear G H D) :
    ∃ u : Bilinear T' W' D, ∀ x y, u.val (p.val x) (q.val y) = w.val x y := by
  obtain ⟨r,s⟩ := extend_first h c a d v p w (fun x f y => by
    rw [i (f.trans p.one.symm)];exact (Residue.left w y).one)
  obtain ⟨t,e⟩ := extend_first a b g d v q (flip r) (fun x f y => by
    rw [j (f.trans q.one.symm)];exact (Residue.left (flip r) y).one)
  exact ⟨flip t,fun x y => (e y (p.val x)).trans (s x y)⟩
end Rational
end Interval
end IU1636.Relative
