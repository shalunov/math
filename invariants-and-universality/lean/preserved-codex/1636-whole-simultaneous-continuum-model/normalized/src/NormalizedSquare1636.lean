import NormalizedProduct1636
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
namespace Normalized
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
open Rational (Dual)
open BorelFunctions (idArrow)
variable {R₁ : Rational.Line V}
open Resolution (Choice)
variable {R : Resolution.Cover V} {x₁ y₁ z₁ : Point R.F} {x₂ y₂ z₂ : Point R.K}
variable {Y' : Dual R.K G} {w : Bilinear G G D}
variable {c : Choice R G} {P₄ : Presentation V Y'.H.carrier}
  {P₅ : Presentation V R.F.carrier} {P₆ : Presentation V R.K.carrier}
variable {q' : Cosets.Quot K' H} {f' : Arrow G H}
variable {N' : Sparse.Sum H I} {QI : Presentation V I}
  {PB : Presentation V B'.H.carrier} {PN : Presentation V N'.H.carrier}
variable {f : Point G → Point H}
variable {B : Sparse.Sum R.F I} {N : Sparse.Sum R.K I}
  {PB' : Presentation V B.H.carrier} {PN' : Presentation V N.H.carrier}
variable {B₂' : Sparse.Sum R.F Y'.H.carrier} {N₂' : Sparse.Sum R.K Y'.H.carrier}
  {PB₂ : Presentation V B₂'.H.carrier} {PN₂ : Presentation V N₂'.H.carrier}
variable {A' : Twist (null G H)} {PA : Presentation V A'.H.carrier}
variable {T : Twist (null G B₂'.H)} {PT : Presentation V T.H.carrier}
variable {t : Bilinear B₂'.H B₂'.H D} {u : Bilinear G B₂'.H D} {e : Arrow N₂'.H G}
variable {z : Bilinear G B₂'.H D}

variable (T : Twist (null G H))
    (w : Bilinear G G D) (u z : Bilinear G H D) (t : Bilinear H H D)

def square (d : Abelian D) : Bilinear T.H T.H D :=
  let r := row T
  let s := col T
  let f := Truncation.pull w r r
  let i := Truncation.pull u r s
  let j := Truncation.pull (Rational.flip z) s r
  let k := Truncation.pull t s s
  { val x y := f.val x y * i.val x y * (j.val x y * k.val x y)
    df a b := ((f.df a b).mul (i.df a b)).mul ((j.df a b).mul (k.df a b))
    left := by
      let _ : CommGroup (Point D) := { (inferInstance : _root_.Group (Point D)) with mul_comm := d }
      intro x y l
      rw [f.left,i.left,j.left,k.left]
      ac_rfl
    right := by
      let _ : CommGroup (Point D) := { (inferInstance : _root_.Group (Point D)) with mul_comm := d }
      intro x y l
      rw [f.right,i.right,j.right,k.right]
      ac_rfl }

theorem square_eq (d : Abelian D) (x y : Point G) (a b : Point H) :
    (square T w u z t d).val (T.pair x a) (T.pair y b) =
      w.val x y * u.val x b * (z.val y a * t.val a b) := by
  simp only [square,Truncation.pull,Rational.flip,Heisenberg.row_eq,Heisenberg.col_eq]

theorem original (d : Abelian D) (x y : Point G) :
    (square T w u z t d).val ((first T).val x) ((first T).val y) = w.val x y := by
  have b (s : Bilinear G H D) (r) : s.val r 1 = 1 := (Residue.right s r).one
  change (square T w u z t d).val (T.pair x 1) (T.pair y 1) = _
  rw [square_eq,b,b,Heisenberg.unit,mul_one,mul_one,mul_one]

theorem measurable {P : Presentation V T.H.carrier}
    (d : Abelian D) (l : Law p') (a : Product V G H P₁ P₂ T P)
    (b : w.Borel P₁ P₁ p') (c : u.Borel P₁ P₂ p') (e : z.Borel P₁ P₂ p') (h : t.Borel P₂ P₂ p') :
    (square T w u z t d).Borel P P p' := by
  intro Z A x y r m n
  exact l.mul r (l.mul r (b r (a.fst r m) (a.fst r n)) (c r (a.fst r m) (a.snd r n)))
    (l.mul r (e r (a.fst r n) (a.snd r m)) (h r (a.snd r m) (a.snd r n)))
end Normalized
end Interval
end IU1636.Relative
