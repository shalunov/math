import WordFormsMatrix1636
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
namespace WordForms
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
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
open Resolution (Integers)
open Heisenberg (powers_measurable Twist null col both)
open Rational (span span_group)
open Summands (compose)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {P : Presentation V I} {Q : Presentation V Z'.G.carrier}
  {N : Presentation V W.H.carrier}
open AdicWord (Graph CompatibleWords Lattice Assignment Section projection)
variable {s : Assignment P P₁} {t : Assignment Q' P₂}
variable {L : Rational.Line V} {A₁ : Presentation V L.H.carrier} {φ : Bilinear G L.H G}

variable (U : CompatibleWords L s) (M : CompatibleWords L t)

abbrev letter (i : V.obj) := U.D.U.pair (U.D.T.rat.atom i L.mark) (s.val i)

theorem integer_span (Z : Integers V) (B : Sparse.Sum Z.G I) {K : Point B.H → Prop}
    (k : Cyclic.Group K) (a : ∀ i, V.mem i I → K (B.atom i Z.gen)) (x : Point B.H) : K x := by
  refine Fold.generate B k.1 k.one ?_ (B.bound x) x (fun _ h => h)
  intro i h y l z
  apply k.times l
  have t := a i ((Fold.bound_sub B x) i h)
  obtain ⟨m,n,b⟩ := Z.spans z
  have w := congrArg (B.axis i).val b
  simp only [delta,Arrow.times,Arrow.pow,Arrow.inverse,Arrow.one] at w
  change K ((B.axis i).val z)
  rw [eq_inv_of_mul_eq_one_left w]
  exact k.inv (k.times (k.pow t _) (k.inv (k.pow t _)))

theorem valid_of_letters (p : Arrow U.D.U.H M.D.U.H)
    (a : ∀ i, V.mem i I → M.D.valid (p.val (letter U i)))
    (x : Point U.D.U.H) (h : U.D.valid x) : M.D.valid (p.val x) := by
  obtain ⟨n,v,y,_,e⟩ := h
  apply M.D.root _ v
  rw [←p.pow,←e]
  apply integer_span U.D.T.Z U.D.T.int
    (Cosets.Arrow.pull (compose U.D.joint p) M.D.subgroup) _ y
  intro i l
  change M.D.valid (p.val (U.D.U.pair (U.D.T.inc.val _) (U.D.eval.val _)))
  rw [U.D.T.axis,U.D.mark i l]
  exact a _ l

def combine (w : Bilinear G G H)
    (b : Bilinear U.D.T.rat.H U.D.T.rat.H M.D.T.rat.H) :
    Bilinear U.D.U.H U.D.U.H M.D.U.H where
  val x y := M.D.U.pair (b.val ((Heisenberg.row U.D.U).val x) ((Heisenberg.row U.D.U).val y))
    (w.val ((col U.D.U).val x) ((col U.D.U).val y))
  df a c := M.D.U.pairD (b.df ((Heisenberg.row U.D.U).df a) ((Heisenberg.row U.D.U).df c))
    (w.df ((col U.D.U).df a) ((col U.D.U).df c))
  left x y z := by
    rw [Arrow.times,Arrow.times,b.left,w.left,M.D.U.product]
    exact congrArg (M.D.U.pair _) (mul_one _).symm
  right x y z := by
    rw [Arrow.times,Arrow.times,b.right,w.right,M.D.U.product]
    exact congrArg (M.D.U.pair _) (mul_one _).symm

theorem compatible {w : Bilinear G G H}
    {b : Bilinear U.D.T.rat.H U.D.T.rat.H M.D.T.rat.H} (f : Fits U M w b)
    (x y : Point U.H) :
    M.D.valid ((combine U M w b).val (U.r.val x) (U.r.val y)) := by
  apply valid_of_letters U M (Residue.left (combine U M w b) (U.r.val y)) _ _ (U.r.mem x)
  intro i h
  apply valid_of_letters U M (Residue.right (combine U M w b) (letter U i)) _ _ (U.r.mem y)
  intro j k
  simp only [Residue.right,combine,letter,Heisenberg.row_eq,Heisenberg.col_eq]
  exact f _ h _ k

end WordForms
end Interval
end IU1636.Relative
