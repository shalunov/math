import TorsionPairsRecursion1636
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
namespace TorsionPairs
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
open Truncation (Forms Quiet)
variable {Y' : GroupCode V} {C₁ : Cube Y' V.omega} {P₄ : Presentation V D.carrier}
  {Q₁ : Presentation V Y'.carrier} {D₁ : Factorial V} {F₁ : Forms Y' D}

def eval (D : GroupCode V) (f : V.obj) (x : Point G) (y : Point H) :=
  Point.read D (V.ev f (V.ordered x.v y.v))

theorem evalD {x : 𝒳 → Point G} {y : 𝒳 → Point H} {f : 𝒳 → V.obj}
    (p : DF 𝒞 f) (u : DG 𝒞 x) (v : DG 𝒞 y) :
    DG 𝒞 (fun t => eval D (f t) (x t) (y t)) :=
  DG.read (p.ev (u.val.ordered v.val))

def Grid (G H D : GroupCode V) (X : V.obj) :=
  ∀ f, V.mem f X ↔ V.Map f (cross V G.carrier H.carrier) D.carrier

theorem write {u : Point G → Point H → Point D}
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G} {y : 𝒳 → Point H},
      DG 𝒞 x → DG 𝒞 y → DG 𝒞 (fun t => u (x t) (y t)))
    (h : Grid G H D X) : ∃ f, V.mem f X ∧ ∀ x y, eval D f x y = u x y := by
  obtain ⟨f,m,k⟩ := V.func (cross V G.carrier H.carrier) D.carrier
    (fun i => (u (Heisenberg.left G i) (Heisenberg.right H i)).v)
    (d (leftD (DF.input _)) (rightD (DF.input _))).val (fun _ _ => Point.mem _)
  refine ⟨_,(h _).mpr m,?_⟩
  intro x y
  rw [eval,k _ (pair_mem x.mem y.mem),Point.read_v,Heisenberg.left,Heisenberg.right,
    π₀_pair,π₁_pair,Point.read_v,Point.read_v]

theorem iterate {T : V.N → V.obj → Point G → Point H → Point D}
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i : 𝒳 → V.N} {f : 𝒳 → V.obj}
        {x : 𝒳 → Point G} {y : 𝒳 → Point H}, DN 𝒞 i → DF 𝒞 f →
      DG 𝒞 x → DG 𝒞 y → DG 𝒞 (fun t => T (i t) (f t) (x t) (y t)))
    (h : Grid G H D X) (a : V.mem f X) :
    ∃ s, V.Map s V.omega X ∧ V.ev s V.empty = f ∧ ∀ n : V.N, ∀ x y,
      eval D (V.ev s n.next.val) x y = T n (V.ev s n.val) x y := by
  let R (z g : V.obj) := ∀ x y, eval D g x y = T (topN V z) (π₁ V z) x y
  obtain ⟨p,m⟩ := V.defineRel (cross V V.omega X) X R (by
    apply IU16410.DP.allG
    apply IU16410.DP.allG
    exact IU16410.DP.eqG (evalD (DF.here _).up.up (DG.read DF.here1) (DG.read (DF.here _)))
      (d (topD DF.here1.up.up) (fieldDF V true DF.here1.up.up)
        (DG.read DF.here1) (DG.read (DF.here _))))
  obtain ⟨g,b,u⟩ := select m (fun z _ => write (u:=T (topN V z) (π₁ V z))
    (fun x y => d (DN.const _ _) (DF.const _ _) x y) h)
  obtain ⟨s,i,j,k⟩ := recurse a b
  refine ⟨s,i,j,?_⟩
  intro n x y
  have v := pair_mem n.nat (ev_mem i n.nat)
  rw [k,ev_map b v,u _ v x y,topN,π₀_pair,π₁_pair,N.read_val]
end TorsionPairs
end Interval
end IU1636.Relative
