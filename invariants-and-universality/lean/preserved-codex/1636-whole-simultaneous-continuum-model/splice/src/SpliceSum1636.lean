import SpliceLetter1636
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
namespace Splice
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
open Resolution (Cover)
open AdicTor (Base)
open Rational (Dual)
open Normalized (along along_at inc cut)
variable {E : Cover V} {S : Base F} {Y : Dual E.K S.H} {v : Spread.Reading S E Y}
variable {M : CompatibleWords E.L (AdicWord.evaluation v)}
  {B : Sparse.Sum E.F Y.H.carrier} {N : Sparse.Sum E.K Y.H.carrier}
  {PB : Presentation V B.H.carrier} {PN : Presentation V N.H.carrier}
  {T : Twist (null S.H B.H)} {PT : Presentation V T.H.carrier}

structure Reading (v : Spread.Reading S E Y) (B : Sparse.Sum E.F Y.H.carrier)
    (PB : Presentation V B.H.carrier) where
  val : Arrow B.H S.L.H
  regular : Regular PB S.L.Q val.val
  at_letter : ∀ y : Point Y.H, ∀ f, val.val (B.atom y.v f) = v.value.val y f

theorem reading (v : Spread.Reading S E Y) (a : Layout v.R v.Q E.F.id PB) :
    Nonempty (Reading v B PB) := by
  obtain ⟨p,r,e⟩ := AdicWord.aggregate B a S.L.swap S.L.law
    (φ:=fun y f => v.value.val (Point.read Y.H y) f)
    (fun i f => v.value.df (DG.read i) f) (fun _ _ _ _ => v.value.right _ _ _)
    (fun b x y => v.borel b (Law.read x) y)
  exact ⟨⟨p,r,fun y f => by simpa only [Point.read_v] using e _ y.mem f⟩⟩

def project (M : CompatibleWords E.L (AdicWord.evaluation v))
    (B : Sparse.Sum E.F Y.H.carrier) :=
  along B M.D.T.rat E.q.toArrow

theorem compatible (M : CompatibleWords E.L (AdicWord.evaluation v)) (r : Reading v B PB)
    (x : Point B.H) : M.D.valid (M.D.U.pair ((project M B).val x) (r.val.val x)) := by
  let p := both M.D.U (project M B) r.val
  have g := Cosets.Arrow.pull p M.D.subgroup
  refine Fold.generate B (R:=fun x => M.D.valid (p.val x)) g.1 g.one ?_ (B.bound x) x (fun _ h => h)
  intro i h y l z
  apply g.times l
  let j : Point Y.H := ⟨i,Fold.bound_sub B x i h⟩
  change M.D.valid (M.D.U.pair ((along B M.D.T.rat E.q.toArrow).val (B.atom j.v z))
    (r.val.val (B.atom j.v z)))
  rw [along_at,r.at_letter]
  exact single v M j z

end Splice
end Interval
end IU1636.Relative
