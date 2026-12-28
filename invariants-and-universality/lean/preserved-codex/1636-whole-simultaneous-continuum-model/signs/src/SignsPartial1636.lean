import ValuesModel1636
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
namespace Signs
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
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}

variable (B : Cube D V.omega)

def Rule (x t : V.obj) :=
  V.ev t V.empty = D.id ∧
  ∀ i : V.N, V.ev t i.next.val =
    (Point.read D (V.ev t i.val) * atN B (Point.read B.H x) i).v

theorem orbit (x : Point B.H) : ∃ t, V.Map t V.omega D.carrier ∧ Rule B x.v t := by
  let step (z) := (Point.read D (π₁ V z) * atN B x (topN V z)).v
  obtain ⟨f,m,e⟩ := V.func (cross V V.omega D.carrier) D.carrier step
    ((DG.read (fieldDF V true (DF.input V))).mul (B.df (DG.const _ x)
      (topD (DF.input V)))).val (fun _ _ => Point.mem _)
  obtain ⟨t,a,b,d⟩ := TorsionPairs.recurse D.unit_mem m
  refine ⟨t,a,b,?_⟩
  intro i
  rw [d,e _ (pair_mem i.nat (ev_mem a i.nat))]
  simp only [step,topN,π₀_pair,π₁_pair,N.read_val,Point.read_v]

theorem orbits : ∃ p, ∀ x : Point B.H, V.Map (V.ev p x.v) V.omega D.carrier ∧
    Rule B x.v (V.ev p x.v) := by
  obtain ⟨A,b⟩ := V.map_space V.omega D.carrier
  obtain ⟨r,h⟩ := V.defineRel B.H.carrier A (Rule B) (by
    unfold Rule
    apply DP.both (DP.eq ((DF.here _).ev (DF.const _ _)) (DF.const _ _))
    apply DP.allN
    exact DP.eq (DF.here1.ev (DN.read (DF.here _)).next)
      ((DG.read (DF.here1.ev (DN.read (DF.here _)))).mul
        (B.df (DG.read DF.here2) (DN.read (DF.here _)))).val)
  obtain ⟨p,m,s⟩ := select h (fun x a => by
    obtain ⟨t,j,k⟩ := orbit B ⟨x,a⟩
    exact ⟨t,(b _).mpr j,k⟩)
  refine ⟨p,fun x => ?_⟩
  rw [ev_map m x.mem]
  exact ⟨(b _).mp (m.2 _ x.mem).1,s _ x.mem⟩

def accum (x : Point B.H) (n : V.N) : Point D :=
  ⟨_,ev_mem ((orbits B).choose_spec x).1 n.nat⟩

theorem accumD {x : 𝒳 → Point B.H} {n : 𝒳 → V.N} (a : DG 𝒞 x) (b : DN 𝒞 n) :
    DG 𝒞 (fun z => accum B (x z) (n z)) :=
  ((DF.const _ _).ev a.val).ev b

theorem initial (x : Point B.H) : accum B x 0 = 1 :=
  Point.ext ((orbits B).choose_spec x).2.1

theorem more (x : Point B.H) (n : V.N) :
    accum B x n.next = accum B x n * atN B x n := by
  have h := ((orbits B).choose_spec x).2.2 n
  change (accum B x n.next).v =
    (Point.read D (accum B x n).v * atN B (Point.read B.H x.v) n).v at h
  exact Point.ext (by simpa only [Point.read_v] using h)

end Signs
end Interval
end IU1636.Relative
