import IntegralFormsLocal1636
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
namespace IntegralForms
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
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
open Stitch (Late)
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}

variable (C' : Cube D V.omega)
def Stable (x : Point C'.H) (y : Point D) :=
  Late (V:=V) fun i => C'.get x i.val = y

theorem stableD : Formula (Stable C') := by
  intro _ _ _ _ u v
  apply DP.exN
  apply DP.allN
  exact (DP.leN (DN.read DF.here1) (DN.read (DF.here _))).imp
    (IU16410.DP.eqG (C'.df u.up.up (DF.valN (DN.read (DF.here _)))) v.up.up)

theorem plane : Plane (Stable C') := by
  refine ⟨⟨0,fun i _ => C'.one i.nat⟩,?_,?_⟩
  · intro x y z w u v
    exact Late.mono (Late.both u v) (fun i h => by rw [C'.times i.nat,h.1,h.2])
  intro x y u
  exact Late.mono u (fun i h => by rw [C'.inverse i.nat,h])

theorem average (d : Abelian D) (v : Divisible D) :
    ∃ q : Arrow C'.H D, ∀ x y, Stable C' x y → q.val x = y := by
  have e : Single (Stable C') := by
    intro y h
    obtain ⟨i,b⟩ := Late.now h
    exact b.symm.trans (C'.one i.nat)
  obtain ⟨f,m,t⟩ := extend_graph C'.swap d v (stableD C') (plane C') e
  exact ⟨Arrow.ofMap m,fun x y h => Point.ext ((ev_map m.1 x.mem).symm.trans (t _ _ h))⟩

theorem equal (q : Arrow C'.H D) (e : ∀ x y, Stable C' x y → q.val x = y)
    (x y : Point C'.H) (h : Late (V:=V) fun i => C'.get x i.val = C'.get y i.val) :
    q.val x = q.val y := by
  apply mul_inv_eq_one.mp
  rw [←q.inverse,←q.times]
  exact e _ _ (Late.mono h (fun i t => by rw [C'.times i.nat,C'.inverse i.nat,t,mul_inv_cancel]))

theorem covers (h : Cyclic.Sequence G U J) (x : Point G) :
    Late (V:=V) fun i => part G (V.ev U i.val) x := by
  obtain ⟨i,a⟩ := h.2.2.2.2 x
  refine ⟨i,fun j e => ?_⟩
  obtain ⟨k,rfl⟩ := N.gap e
  refine N.ind (P:=fun n => V.mem x.v (V.ev U (i+n).val)) (by expo1636) ?_ ?_ k
  · rwa [add_zero]
  intro n t
  rw [N.addS]
  exact h.2.2.2.1 _ _ t

end IntegralForms
end Interval
end IU1636.Relative
