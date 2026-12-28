import HeisenbergLaws1636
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
namespace Heisenberg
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
variable {A' : Twist b'} {K' : Point G → Prop} {c' : Character K' D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}

variable {α' : V.obj → Point G}
theorem powers_measurable (l : Law P₁) (a : Family V Z A)
    (u : Sample P₁ Z A α') (n : V.N) :
    Sample P₁ Z A (fun z => power (α' z) n) := by
  let E (m : V.N) := Signal V Z A P₁.K (fun t => P₁.put (power (α' t) m).v)
  have h (m : V.N) (i : E m) : Sample P₁ Z A (fun z => power (α' z) m) :=
    ⟨fun d => (internal_power (u.dg d) (DN.const _ _)).val,fun _ _ => Point.mem _,i⟩
  apply h
  refine N.ind (P:=E) ?_ ?_ ?_ n
  · unfold E Signal Event
    apply DP.every
    apply DP.imp (by cells1634)
    apply DP.some
    apply DP.both (by cells1634)
    apply DP.every
    apply DP.imp (by cells1634)
    exact (DP.mem (DF.here _) DF.here1).iff (DP.mem DF.here2
      (P₁.encode (internal_power (u.dg (DF.here _)) (DN.read (DF.input V).up.up.up)).val))
  · unfold E
    simp only [start]
    exact (P₁.const a G.unit_mem).2.2
  intro k r
  unfold E
  simp only [step]
  exact (l.mul a (h _ r) u).2.2

theorem power_test (l : Law P₁) (a : Family V Z A)
    (u : Sample P₁ Z A α') (n : V.N) :
    Event V Z A (fun t => power (α' t) n = 1) := by
  have h := P₁.equal_plot a (powers_measurable l a u n) (P₁.const a G.unit_mem)
  exact h.congr (fun _ _ => ⟨fun t => Point.ext t,fun t => congrArg Point.v t⟩)

def BorelSet (P : Presentation V G.carrier) (K : Point G → Prop) :=
  ∀ {Z A} {α : V.obj → Point G}, Family V Z A → Sample P Z A α →
    Event V Z A (fun t => K (α t))

theorem both_sets {B : Point G → Prop} (a : BorelSet P₁ K') (b : BorelSet P₁ B) :
    BorelSet P₁ (fun x => K' x ∧ B x) :=
  fun t u => t.both (a t u) (b t u)

end Heisenberg
end Interval
end IU1636.Relative
