import EnvelopeAlphabet1636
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
namespace Envelope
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
open Basic Summands
open Heisenberg (Twist null row col both row_eq col_eq)
variable {Z' : Resolution.Integers V} {A' : Alphabet V} {B' : Sparse.Sum H I}

theorem select_maps (a : Rich G H) :
    ∃ f, ∀ x : Point G, Summands.Good x H (V.ev f x.v) := by
  obtain ⟨M,s⟩ := V.map_space H.carrier G.carrier
  obtain ⟨r,u⟩ := V.defineRel G.carrier (cross V H.carrier M)
    (fun x p => Summands.Good (Point.read G x) H p) (goodD (DF.here _) (DG.read DF.here1))
  obtain ⟨f,m,e⟩ := select u (fun i _ => by
    obtain ⟨y,q,c,l⟩ := a (Point.read G i)
    obtain ⟨g,d,t⟩ := V.func H.carrier G.carrier (fun j => (q.val (Point.read H j)).v)
      (q.df (DG.read (DF.input V))).val (fun _ _ => Point.mem _)
    let p := V.ordered y.v g
    have w : Summands.mark H p = y := by unfold p;rw [Summands.mark,π₀_pair,Point.read_v]
    have b (z : Point H) : readBack G H p z = q.val z := by
      unfold p;rw [readBack,π₁_pair,t _ z.mem,Point.read_v,Point.read_v]
    refine ⟨p,pair_mem y.mem ((s _).mpr d),?_⟩
    unfold Summands.Good
    simp only [w,b]
    exact ⟨c,l,q.times⟩)
  exact ⟨f,fun x => by rw [ev_map m x.mem];simpa only [Point.read_v] using e _ x.mem⟩

structure Section (G H : GroupCode V) where
  out : Arrow H G
  put : Point G → Point H
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G}, DG 𝒞 x → DG 𝒞 (fun t => put (x t))
  order : ∀ x, Compatible x (put x)
  back : ∀ x, out.val (put x) = x

theorem section_of_sum (B : Sparse.Sum H X) (a : Abelian G) (u : Rich G H)
    (h : V.AtMost G.carrier X) : Nonempty (Section G B.H) := by
  obtain ⟨f,c⟩ := select_maps u
  obtain ⟨l,j,m,r⟩ := IU1634.Native.Palette.inverse h
  let φ (x : Point G) := B.atom (V.ev l x.v) (Summands.mark H (V.ev f x.v))
  let index (i : V.obj) := Point.read G (V.ev j i)
  let ψ (i : V.obj) := readBack G H (V.ev f (index i).v)
  obtain ⟨p,e⟩ := Palette.free B a (φ:=ψ)
    (fun d y => readD ((DF.const _ f).ev (DG.read (G:=G) ((DF.const _ j).ev d)).val) y)
    (fun i _ => (c (index i)).2.2)
  refine ⟨⟨p,φ,fun d => B.atomD ((DF.const _ _).ev d.val) (markD ((DF.const _ _).ev d.val)),?_,?_⟩⟩
  · intro x k t
    change power ((B.axis _).val _) _ = _
    rw [←Arrow.pow,(c x).1 _ t,Arrow.one]
  intro x
  unfold φ
  rw [e _ (ev_mem m x.mem)]
  unfold ψ index
  rw [r _ x.mem,Point.read_v]
  exact (c x).2.1

end Envelope
end Interval
end IU1636.Relative
