import ClosureStack1636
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
namespace Closure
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
open Heisenberg (Twist null col both row)
open Summands (compose)
variable {X' Y' A' B' : GroupCode V} {R : Presentation V D.carrier}
variable {P₄ : Presentation V X'.carrier} {P₅ : Presentation V Y'.carrier}
variable {T : Twist (null G H)} {P₆ : Presentation V T.H.carrier}
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
variable {C : Cube G V.omega} {i' j' : V.N}

variable (C : Cube G V.omega) (s : Slots V)

def slot (i : V.N) : Arrow C.H C.H :=
  stack C (u:=fun j => coord C (s.op i j))
    (fun j x => C.df x (s.code (DN.const _ _) j))

theorem at_slot (i : V.N) (x : Point C.H) (j : V.N) :
    atN C ((slot C s i).val x) j = atN C x (s.op i j) :=
  access C (u:=fun j => coord C (s.op i j))
    (fun j x => C.df x (s.code (DN.const _ _) j)) x j

theorem slots_joint : Joint (slot C s) := by
  intro _ _ i x h k
  exact assembleD C (φ:=fun t j => atN C (x t) (s.op (i t) j))
    (fun t {_ _ _} j => C.df (DG.const _ _) (s.code (DN.const _ _) j))
    (fun j => C.df k.up.up (s.code h.up.up j))

theorem slot_plot (i : V.N) : Regular (chart C P₁) (chart C P₁) (slot C s i).val := by
  intro Z A x a h
  apply samples (C:=C) (fun t => ((slot C s i).df (h.dg t)).val)
  intro j
  simp only [at_slot]
  exact entry a h _

theorem gather (u : V.N → Arrow H C.H) (d : Joint u) :
    ∃ t : Arrow H C.H, ∀ i x, (slot C s i).val (t.val x) = (u i).val x := by
  let f (i) := compose (u (s.key i)) (coord C (s.sub i))
  have e : Joint f := fun i x => C.df (d (s.keyD i) x) (s.subD i)
  refine ⟨stack C (u:=f) e,fun i x => ext (C:=C) (fun j => ?_)⟩
  rw [at_slot,access]
  simp only [f,Summands.compose,coord,s.first,s.second]

include s in
theorem split (P : Presentation V G.carrier) : Nonempty (Split (chart C P)) := by
  refine ⟨⟨slot C s 0,slot C s 1,slot_plot C s _,slot_plot C s _,?_⟩⟩
  intro X f g
  let u (i : V.N) := if i=0 then f else g
  have d : Joint u := by
    intro _ _ i x h k
    simp only [u,ite_apply,apply_ite Arrow.val]
    exact Profiles.branchDG (DP.eqN h.up (DN.const _ _)) (f.df k) (g.df k)
  obtain ⟨p,b⟩ := gather C s u d
  exact ⟨p,fun x => ⟨by simpa only [u,ite_eq_left rfl] using b 0 x,
    by simpa only [u,ite_eq_right one_ne_zero] using b 1 x⟩⟩

end Closure
end Interval
end IU1636.Relative
