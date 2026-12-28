import NormalizedChart1636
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

theorem coord (B : Sparse.Sum G I) (N : Sparse.Sum H I) (d : Internal f)
    (p : f 1 = 1) (x : Point B.H) (b : V.mem i I) :
    N.get (route B N (fun _ => f) x) i = f (B.get x i) := by
  let v := vec V I (fun i => (f (B.get x i)).v)
  have u : InternalFn V (fun i => (f (B.get x i)).v) := fun i =>
    (d (B.df (DG.const _ _) i)).val
  have m : V.Map v I H.carrier := vector u (fun _ _ => Point.mem _)
  have e (j) (h : V.mem j I) : V.ev v j = (f (B.get x j)).v :=
    (ev_map m h).trans (value u h)
  have l : V.mem v N.H.carrier := by
    apply (N.carrier _).mpr
    refine ⟨m,finite_sub ?_ (B.bound x)⟩
    intro j h
    obtain ⟨a,n⟩ := support_iff.mp h
    by_contra k
    rw [e _ a,Fold.ext _ _ (fun _ t => t) a k,p] at n
    exact n rfl
  let z : Point N.H := ⟨v,l⟩
  have t : route B N (fun _ => f) x = z := Point.read_v z
  apply Point.ext
  rw [t,N.at_val b]
  exact e _ b

theorem route_internal (B : Sparse.Sum G I) (N : Sparse.Sum H I) (d : Internal f) :
    Internal (route B N (fun _ => f)) :=
  fun t => routeD B N (Φ:=fun _ _ => f) (fun _ => fun _ v => d v) t (fun _ v => d v)

theorem route_plot (b : Layout QI P₁ G.id PB) (c : Layout QI P₂ H.id PN)
    (d : Internal f) (p : f 1 = 1) (r : Regular P₁ P₂ f) :
    Regular PB PN (route B' N' (fun _ => f)) := by
  intro Z A x a h
  obtain ⟨w,s⟩ := b.support a h
  have t : InternalFn V (fun t => (route B' N' (fun _ => f) (x t)).v) :=
    fun t => (route_internal B' N' d (h.dg t)).val
  refine c.from_cover a t (fun _ _ => Point.mem _) w ?_ ?_
  · intro z e i g n
    apply s z e i g
    apply (B'.nonzero g _).mpr
    intro k
    apply (N'.nonzero g _).mp n
    rw [coord _ _ d p _ g,k,p]
  intro β e
  refine plot_congr _ (r a (b.at_plot B' a h e)) (fun z => (t z).ev (e.1 z)) ?_
  intro z i
  dsimp only
  rw [←N'.at_val (e.2.1 _ i),coord _ _ d p _ (e.2.1 _ i)]

def along (B : Sparse.Sum G I) (N : Sparse.Sum H I) (q : Arrow G H) : Arrow B.H N.H where
  val := route B N (fun _ => q.val)
  df := route_internal _ _ q.df
  times := by
    intro x y
    apply N.ext
    intro i h
    rw [N.times h,coord _ _ q.df q.one _ h,coord _ _ q.df q.one _ h,
      coord _ _ q.df q.one _ h,B.times h,q.times]

theorem along_at (B : Sparse.Sum G I) (N : Sparse.Sum H I) (q : Arrow G H)
    (x : Point G) :
    (along B N q).val (B.atom i x) = N.atom i (q.val x) := by
  apply N.ext
  intro j h
  change N.get (route B N (fun _ => q.val) _) j = _
  rw [coord _ _ q.df q.one _ h,B.at_atom _ _ h,N.at_atom _ _ h]
  split
  · rfl
  exact q.one
end Normalized
end Interval
end IU1636.Relative
