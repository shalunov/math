import SpliceGraph1636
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

structure Action (M : CompatibleWords E.L (AdicWord.evaluation v)) (w : Bilinear S.H S.H D)
    (R : Presentation V D.carrier) where
  val : Bilinear M.H M.H D
  borel : val.Borel M.Q M.Q R
  embed : Arrow S.H M.H
  exact_val : ∀ s t, val.val (embed.val s) (embed.val t) = w.val s t
  letter : V.obj → Point E.F → Point M.H
  df : Coefficients letter
  linear : Preserves Y.H.carrier letter
  agree : ∀ y : Point Y.H, ∀ k, letter y.v (E.r.val k) = embed.val (Y.eval.val y k)

variable {w : Bilinear S.H S.H D}

def Action.extended (a : Action M w R) : Normalized.Extension E Y w R :=
  ⟨M.H,M.swap,M.Q,M.law,a.val,a.borel,a.embed,a.exact_val,a.letter,a.df,a.linear,a.agree⟩

theorem action (M : CompatibleWords E.L (AdicWord.evaluation v))
    (b : w.Borel S.U S.U R) (d : Abelian D) (k : Law R) (ρ : BorelFunctions.Roots R) :
    Nonempty (Action M w R) := by
  obtain ⟨B⟩ := direct_sum E.swap Y.H.carrier
  obtain ⟨N⟩ := direct_sum E.comm Y.H.carrier
  obtain ⟨U,h⟩ := layout v.R v.Q E.F.unit_mem B.carrier
  obtain ⟨W,m⟩ := layout v.R v.P E.K.unit_mem N.carrier
  obtain ⟨e,_,f⟩ := Normalized.evaluation (N₂':=N) S.swap S.law v.chart.borel m
  obtain ⟨c⟩ := Resolution.choices E S.torsion
  obtain ⟨u,z,t,ub,zb,tb,a,o⟩ := Normalized.blocks (N₂':=N) (B₂':=B)
    c S.swap S.law v.chart.borel b d k ρ h f
  obtain ⟨T⟩ := Heisenberg.twist (null S.H B.H) B.abelian
  obtain ⟨L,i⟩ := Normalized.product T S.law (h.law B (Palette.law E.small v.Q))
  obtain ⟨r⟩ := reading (B:=B) v h
  let q : Cosets.Quot ((Normalized.graph (B:=B) (N:=N) T S.swap e).image (whole N.H)) M.H :=
    ⟨push M r T,choice M r T,choiceD M r T,right M r T,kernel M r T e f⟩
  obtain ⟨p,γ,δ⟩ := Normalized.descend q (measurable M r T h i)
    (Normalized.square T w u z t d)
    (Normalized.measurable T w u z t d k i b ub zb tb) (Normalized.kill S.swap d a o T)
  let c₀ := compose (Normalized.first T) q.toArrow
  let c₁ := compose (Normalized.last T) q.toArrow
  refine ⟨⟨p,γ,c₀,fun x y => (δ _ _).trans (Normalized.original T w u z t d x y),
    fun i x => c₁.val (B.atom i x),fun i x => c₁.df (B.atomD i x),
    fun i _ x y => by simp only [B.atom_mul,c₁.times],?_⟩⟩
  intro y k
  have n := Normalized.graph_eq (B:=B) (N:=N) T S.swap e q (N.atom y.v k)
  rw [Normalized.inc,along_at,f] at n
  exact n

end Splice
end Interval
end IU1636.Relative
