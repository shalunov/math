import ClosureRelative1636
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
namespace FiniteForm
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
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}

variable (C : Cube G V.omega) (w : Bilinear G G G)

def Trace (x t : V.obj) :=
  V.ev t V.empty = (atN C (Point.read C.H x) 0).v ∧
  ∀ i : V.N, V.ev t i.next.val =
    (w.val (Point.read G (V.ev t i.val)) (atN C (Point.read C.H x) i.next)).v

theorem trace (x : Point C.H) : ∃ t, V.Map t V.omega G.carrier ∧ Trace C w x.v t := by
  let step (z) := (w.val (Point.read G (π₁ V z)) (atN C x (topN V z).next)).v
  obtain ⟨f,m,e⟩ := V.func (cross V V.omega G.carrier) G.carrier step
    (w.df (DG.read (fieldDF V true (DF.input V))) (C.df (DG.const _ x)
      (topD (DF.input V)).next)).val (fun _ _ => Point.mem _)
  obtain ⟨t,a,b,d⟩ := TorsionPairs.recurse (atN C x 0).mem m
  refine ⟨t,a,?_,?_⟩
  · rwa [Point.read_v]
  intro i
  rw [d,e _ (pair_mem i.nat (ev_mem a i.nat))]
  simp only [step,topN,π₀_pair,π₁_pair,N.read_val,Point.read_v]

theorem paths : ∃ p, ∀ x : Point C.H, V.Map (V.ev p x.v) V.omega G.carrier ∧
    Trace C w x.v (V.ev p x.v) := by
  obtain ⟨B,b⟩ := V.map_space V.omega G.carrier
  obtain ⟨r,h⟩ := V.defineRel C.H.carrier B (Trace C w) (by
    unfold Trace
    apply DP.both
    · exact DP.eq ((DF.here _).ev (DF.const _ _))
        (C.df (DG.read DF.here1) (DF.const _ _)).val
    apply DP.allN
    exact DP.eq (DF.here1.ev (DN.read (DF.here _)).next)
      (w.df (DG.read (DF.here1.ev (DN.read (DF.here _))))
        (C.df (DG.read DF.here2) (DN.read (DF.here _)).next)).val)
  obtain ⟨p,m,s⟩ := select h (fun x a => by
    obtain ⟨t,j,k⟩ := trace C w ⟨x,a⟩
    exact ⟨t,(b _).mpr j,k⟩)
  refine ⟨p,fun x => ?_⟩
  rw [ev_map m x.mem]
  exact ⟨(b _).mp (m.2 _ x.mem).1,s _ x.mem⟩

def run (x : Point C.H) (n : V.N) : Point G :=
  ⟨_,ev_mem ((paths C w).choose_spec x).1 n.nat⟩

theorem runD {x : 𝒳 → Point C.H} {n : 𝒳 → V.N} (a : DG 𝒞 x) (b : DN 𝒞 n) :
    DG 𝒞 (fun z => run C w (x z) (n z)) :=
  ((DF.const _ _).ev a.val).ev b

theorem start (x : Point C.H) : run C w x 0 = atN C x 0 :=
  Point.ext (by have h := ((paths C w).choose_spec x).2.1;rw [Point.read_v] at h;exact h)

theorem next (x : Point C.H) (n : V.N) :
    run C w x n.next = w.val (run C w x n) (atN C x n.next) := by
  have h := ((paths C w).choose_spec x).2.2 n
  change (run C w x n.next).v =
    (w.val (Point.read G (run C w x n).v) (atN C (Point.read C.H x.v) n.next)).v at h
  exact Point.ext (by simpa only [Point.read_v] using h)

end FiniteForm
end Interval
end IU1636.Relative
