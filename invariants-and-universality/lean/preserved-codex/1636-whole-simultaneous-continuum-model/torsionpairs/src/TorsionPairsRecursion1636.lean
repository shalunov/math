import TruncationHost1636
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

theorem recurse (e : V.mem x X) (p : V.Map f (cross V V.omega X) X) :
    ∃ s, V.Map s V.omega X ∧ V.ev s V.empty = x ∧
      ∀ n : V.N, V.ev s n.next.val = V.ev f (V.ordered n.val (V.ev s n.val)) := by
  let Y := cross V V.omega X
  let T (z) := V.ordered (topN V z).next.val (V.ev f z)
  obtain ⟨g,m,u⟩ := V.func Y Y T
    (DF.ordered (topD (DF.input V)).next ((DF.const _ _).ev (DF.input _)))
    (fun _ h => pair_mem (N.nat _) (ev_mem p h))
  have a := pair_mem (0 : V.N).nat e
  obtain ⟨r,b,h⟩ := V.iterate m a
  have z : V.ev r (0 : V.N).val = V.ordered (0 : V.N).val x :=
    (ev_map b (0 : V.N).nat).trans (map_at b h.1)
  have q (n : V.N) : V.ev r n.next.val = T (V.ev r n.val) := by
    rw [ev_map b n.next.nat,ev_map b n.nat]
    exact (V.run_eval m b h _ n.nat).trans
      ((ev_map m (b.2 _ n.nat).1).symm.trans (u _ (b.2 _ n.nat).1))
  have l (i : V.N) : V.ev r i.val = V.ordered i.val (π₁ V (V.ev r i.val)) := by
    refine N.ind (P:=fun n => V.ev r n.val = V.ordered n.val (π₁ V (V.ev r n.val))) ?_ ?_ ?_ i
    · exact DP.eq ((DF.const _ _).ev (DN.read (DF.input V)))
        ((DF.valN (DN.read (DF.input V))).ordered
          (fieldDF V true ((DF.const _ _).ev (DN.read (DF.input V)))))
    · rw [z,π₁_pair]
    intro n ih
    have k : topN V (V.ev r n.val) = n := by rw [ih,topN,π₀_pair,N.read_val]
    rw [q]
    simp only [T,k,π₁_pair]
  obtain ⟨s,d,j⟩ := V.func V.omega X (fun i => π₁ V (V.ev r i)) (by cells1634) (by
    intro i t
    obtain ⟨y,w,_,c,k⟩ := (cross_spec V _ _ _).mp (ev_mem b t)
    rwa [k,π₁_pair])
  refine ⟨s,d,?_,?_⟩
  · change V.ev s (0 : V.N).val = _
    rw [j _ (0 : V.N).nat,z,π₁_pair]
  intro n
  rw [j _ n.next.nat,j _ n.nat,q]
  unfold T
  rw [π₁_pair,←l]

end TorsionPairs
end Interval
end IU1636.Relative
