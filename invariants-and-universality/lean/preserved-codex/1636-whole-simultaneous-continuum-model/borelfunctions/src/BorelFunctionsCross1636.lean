import BorelFunctionsRoots1636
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
namespace BorelFunctions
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
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}
variable {C₂ : Cube D X} {t' : Point C₂.H}

def idArrow (G : GroupCode V) : Arrow G G := ⟨id,fun x => x,fun _ _ => rfl⟩

def plus (d : Abelian D) (w z : Bilinear G H D) : Bilinear G H D where
  val x y := w.val x y * z.val x y
  df x y := (w.df x y).mul (z.df x y)
  left := by
    let _ : CommGroup (Point D) := { (inferInstance : _root_.Group (Point D)) with mul_comm := d }
    intro x y t
    rw [w.left,z.left]
    ac_rfl
  right := by
    let _ : CommGroup (Point D) := { (inferInstance : _root_.Group (Point D)) with mul_comm := d }
    intro x y t
    rw [w.right,z.right]
    ac_rfl

theorem cross_extend (g : Abelian G) (c : Clear G) (a : Abelian T') (e : Clear T')
    (q : Cosets.Quot K' T') (r : Restriction K' H)
    (d : Abelian D) (v : Divisible D) (w : Bilinear H G D) (z : Bilinear G H D)
    (agree : ∀ x y, w.val x (r.val y) = z.val (r.val x) y) :
    ∃ u : Bilinear G G D, (∀ x y, u.val (r.val x) y = w.val x y) ∧
      ∀ x y, u.val x (r.val y) = z.val x y := by
  obtain ⟨t,l⟩ := Rational.extend_first g c g d v r.toArrow w
    (fun x h y => by rw [r.inj (h.trans r.toArrow.one.symm)];exact (Residue.left w y).one)
  let b := OneCircle.diff d z (Truncation.pull t (idArrow G) r.toArrow)
  obtain ⟨f,h⟩ := Rational.descend q b (by
    intro x y p
    have u := (l (Point.read H x.v) (r.val y)).trans (agree _ _)
    rw [r.back p] at u
    exact mul_inv_eq_one.mpr u.symm)
  obtain ⟨k,i⟩ := Rational.extend_first a e g d v r.toArrow (Rational.flip f)
    (fun x u y => by rw [r.inj (u.trans r.toArrow.one.symm)];exact (Residue.left (Rational.flip f) y).one)
  let s := Truncation.pull (Rational.flip k) q.toArrow (idArrow G)
  refine ⟨plus d s t,?_,?_⟩
  · intro x y
    change k.val y (q.val (r.val x)) * t.val (r.val x) y = _
    rw [(q.kernel _).mpr (r.mem x),show k.val y 1 = 1 from (Residue.right k y).one,one_mul,l]
  intro x y
  change k.val (r.val y) (q.val x) * t.val x (r.val y) = _
  have j := (i y (q.val x)).trans (h _ y)
  change k.val (r.val y) (q.val x) = z.val x y * (t.val x (r.val y))⁻¹ at j
  rw [j,inv_mul_cancel_right]
end BorelFunctions
end Interval
end IU1636.Relative
