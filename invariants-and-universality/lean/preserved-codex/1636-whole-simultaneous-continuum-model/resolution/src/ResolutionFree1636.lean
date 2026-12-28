import ResolutionIntegers1636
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
namespace Resolution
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

variable (Z : Integers V)
theorem scale (d : Abelian D) : ∃ f, ∀ y : Point D,
    TorsionPairs.Linear Z.G D (V.ev f y.v) ∧ Residue.read D (V.ev f y.v) Z.gen = y := by
  obtain ⟨X,t⟩ := V.map_space Z.G.carrier D.carrier
  obtain ⟨_,k⟩ := V.defineRel D.carrier X (fun y r => TorsionPairs.Linear Z.G D r ∧
    Residue.read D r Z.gen = Point.read D y)
    ((TorsionPairs.linD _ _ (DF.here _)).both
      (IU16410.DP.eqG (Residue.readD (DF.here _) (DG.const _ _)) (DG.read DF.here1)))
  obtain ⟨f,m,h⟩ := select k (fun y _ => by
    obtain ⟨p,u⟩ := Z.choose d (Point.read D y)
    obtain ⟨g,r,l,e⟩ := TorsionPairs.encode p
    exact ⟨_,(t _).mpr r,l,(e _).trans u⟩)
  refine ⟨f,fun y => ?_⟩
  have e := h _ y.mem
  rw [Point.read_v] at e
  rw [ev_map m y.mem]
  exact e

variable (F : Sparse.Sum Z.G I)

theorem free (d : Abelian D) {φ : V.obj → Point D}
    (k : InternalFn V (fun i => (φ i).v)) :
    ∃ p : Arrow F.H D, ∀ i, V.mem i I → p.val (F.atom i Z.gen) = φ i := by
  obtain ⟨f,h⟩ := scale Z d
  obtain ⟨p,e⟩ := Palette.free F d (φ:=fun i => Residue.read D (V.ev f (φ i).v))
    (fun i x => Residue.readD ((DF.const _ _).ev (k i)) x) (fun i _ => (h _).1)
  exact ⟨p,fun i t => (e i t _).trans (h _).2⟩

theorem unique (p q : Arrow F.H D) (e : ∀ i, V.mem i I →
    p.val (F.atom i Z.gen) = q.val (F.atom i Z.gen)) (x) : p.val x = q.val x :=
  Fold.unique (B':=F) (q:=p) (r:=q)
    (fun i t => Z.unique (Summands.compose (F.axis i) p) (Summands.compose (F.axis i) q) (e i t)) x

variable {B : Point D → Prop}
theorem lift (d : Abelian D) (q : Cosets.Quot B T') (p : Arrow F.H T') :
    ∃ r : Arrow F.H D, ∀ x, q.val (r.val x) = p.val x := by
  obtain ⟨r,e⟩ := free Z F d (φ:=fun i => q.sectionAt (p.val (F.atom i Z.gen)))
    (fun i => (q.lift_df (p.df (F.atomD i (DG.const _ _)))).val)
  refine ⟨r,unique Z F (Summands.compose r q.toArrow) p ?_⟩
  intro i t
  exact (congrArg q.val (e _ t)).trans (q.back _)
end Resolution
end Interval
end IU1636.Relative
