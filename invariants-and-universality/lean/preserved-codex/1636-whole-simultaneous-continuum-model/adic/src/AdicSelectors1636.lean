import AdicRepresentatives1636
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
namespace Adic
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
variable {F : Factorial V} {B : Sparse.Sum G I} {P : Presentation V I}
  {Q : Presentation V B.H.carrier} {C : Cube G V.omega} {W : Presentation V C.H.carrier}

structure Selector (G : GroupCode V) where
  cut : V.N → Point G → Point G
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {k : 𝒳 → V.N} {x : 𝒳 → Point G}, DN 𝒞 k → DG 𝒞 x →
    DG 𝒞 (fun t => cut (k t) (x t))
  one : ∀ n, cut n 1 = 1
  same : ∀ n x, Cong n x (cut n x)
  constant : ∀ n x y, Cong n x y → cut n x = cut n y

theorem selectors (g : Abelian G) : Nonempty (Selector G) := by
  obtain ⟨M,s⟩ := V.map_space G.carrier G.carrier
  obtain ⟨r,d⟩ := V.defineRel V.omega M (fun n f => Canonical G (N.read V n) f)
    (canonicalD (DN.read DF.here1) (DF.here _))
  obtain ⟨f,m,e⟩ := select d (fun n _ => by
    obtain ⟨l,h,i⟩ := canonical g (N.read V n)
    exact ⟨l,(s _).mpr h,i⟩)
  have t (n : V.N) : Canonical G n (V.ev f n.val) := by
    rw [ev_map m n.nat]
    simpa only [N.read_val] using e _ n.nat
  exact ⟨⟨fun n => Envelope.rep G (V.ev f n.val),
    fun n x => Envelope.repD ((DF.const _ _).ev n) x,
    fun n => (t n).1,fun n => (t n).2.1,fun n => (t n).2.2⟩⟩

structure Roots (G : GroupCode V) where
  get : V.N → Point G → Point G
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {k : 𝒳 → V.N} {x : 𝒳 → Point G}, DN 𝒞 k → DG 𝒞 x →
    DG 𝒞 (fun t => get (k t) (x t))
  one : ∀ n, get n 1 = 1
  exactAt : ∀ n x, multiples G n x → power (get n x) n = x

theorem roots (G : GroupCode V) : Nonempty (Roots G) := by
  let R (n : V.N) (x y : Point G) :=
    (x = 1 → y = 1) ∧ (multiples G n x → power y n = x)
  obtain ⟨r,d⟩ := V.defineRel (cross V V.omega G.carrier) G.carrier
    (fun z y => R (topN V z) (Point.read G (π₁ V z)) (Point.read G y)) (by
      apply DP.both
      · exact (IU16410.DP.eqG (DG.read (G:=G) (fieldDF V true DF.here1)) (DG.const _ _)).imp
          (IU16410.DP.eqG (DG.read (DF.here _)) (DG.const _ _))
      apply DP.imp
      · apply IU16410.DP.exG
        exact IU16410.DP.eqG (internal_power (DG.read (DF.here _)) (topD DF.here1.up)) (DG.read (G:=G) (fieldDF V true DF.here1)).up
      exact IU16410.DP.eqG (internal_power (DG.read (DF.here _)) (topD DF.here1)) (DG.read (G:=G) (fieldDF V true DF.here1)))
  have a (n : V.N) (x : Point G) : ∃ y, R n x y := by
    by_cases h : x = 1
    · exact ⟨1,fun _ => rfl,fun _ => (unit _).trans h.symm⟩
    by_cases k : multiples G n x
    · obtain ⟨y,e⟩ := k
      exact ⟨y,fun l => (h l).elim,fun _ => e⟩
    exact ⟨1,fun _ => rfl,fun l => (k l).elim⟩
  obtain ⟨f,m,e⟩ := select d (fun z _ => by
    obtain ⟨y,h⟩ := a (topN V z) (Point.read G (π₁ V z))
    exact ⟨_,y.mem,by rw [Point.read_v];exact h⟩)
  let p (n : V.N) (x : Point G) := Point.read G (V.ev f (V.ordered n.val x.v))
  have b (n x) : R n x (p n x) := by
    have t := pair_mem n.nat x.mem
    unfold p;rw [ev_map m t]
    simpa only [topN,π₀_pair,π₁_pair,N.read_val,Point.read_v] using e _ t
  exact ⟨⟨p,fun i x => DG.read ((DF.const _ _).ev (DF.ordered i x.val)),
    fun n => (b n 1).1 rfl,fun n x => (b n x).2⟩⟩

end Adic
end Interval
end IU1636.Relative
