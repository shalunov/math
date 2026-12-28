import SpliceAction1636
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

def Both (w : Bilinear G G D) :=
  ∀ X Y : GroupCode V, Abelian X → Abelian Y →
    V.AtMost X.carrier (V.power V.omega) → V.AtMost Y.carrier (V.power V.omega) →
    ∀ z : Bilinear X Y D, ∃ (p : Arrow X G) (q : Arrow Y G),
      ∀ x y, Tor x → Tor y → w.val (p.val x) (q.val y) = z.val x y

theorem correct (M : CompatibleWords E.L (AdicWord.evaluation v))
    (u : Displays V) (d : Abelian D) (k : Law R) (ρ : BorelFunctions.Roots R) :
    ∃ p : Bilinear M.H M.H D, p.Borel M.Q M.Q R ∧ Both p := by
  obtain ⟨w,b,h⟩ := AdicTor.universal S u d k
  obtain ⟨a⟩ := action M b d k ρ
  refine ⟨a.val,a.borel,?_⟩
  intro X Y g l i j z
  obtain ⟨A,⟨r⟩⟩ := Cosets.restrict (tor g)
  obtain ⟨B,⟨s⟩⟩ := Cosets.restrict (tor l)
  obtain ⟨α,τ⟩ := Guest.torsion r g
  obtain ⟨β,σ⟩ := Guest.torsion s l
  obtain ⟨p,q,e⟩ := h A B α β τ σ (IU16410.ZFCModel.trans (sub_bound r.sub) i)
    (IU16410.ZFCModel.trans (sub_bound s.sub) j) (Truncation.pull z r.toArrow s.toArrow)
  obtain ⟨p',f⟩ := Guest.extend a.extended S.swap (Essential.small S.U) g i r p
  obtain ⟨q',o⟩ := Guest.extend a.extended S.swap (Essential.small S.U) l j s q
  refine ⟨p',q',?_⟩
  intro x y t u
  have m (x y) : a.extended.val.val (p'.val (r.val x)) (q'.val (s.val y)) =
      z.val (r.val x) (s.val y) := by
    rw [f,o,a.extended.exact_val]
    exact e x y
  have n := m (Point.read A x.v) (Point.read B y.v)
  rwa [r.back t,s.back u] at n

end Splice
end Interval
end IU1636.Relative
