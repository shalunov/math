import CanonicalProjection1636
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
namespace Canonical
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
open Values (Output Engine)
open Heisenberg (Kills)
open Discrete (StandardAbelian AbelianOn)
variable {L : Rational.Line V} {E : Circle V} {O : Output V}
variable {D : GroupCode V} {R : Presentation V D.carrier}
variable {Y₀ L₀ K₀ N O₀ Λ J₀ g h v b c : V.obj}
open Discrete (Total Bundle Placed Accepts)
open Operation (AddAt)
open Summands (Into)
open Values (Linear)
open Signs (Alternating)
variable {S₁ T₁ N₁ W₁ F₁ B₁ J₁ Θ Z₀ X₀ X₁ Y₁ F₀ : V.obj}
variable {r₁ : Realization (G:=G) P₁} {r₂ : Realization (G:=D) R}
variable {φ : Point C.H → Point D}
open FiniteForm (Axis Word Form Aligned)
variable {J₂ : Engine O} {A₂ : Cube J₂.C.H V.omega}
variable {r₀ : Realization (G:=O.group) O.P} {r₃ : Realization (G:=J₂.C.H) J₂.space}

theorem shared_guest (C : Cube G V.omega) (r : Realization (G:=D) R)
    (b : Shared V.toSets n.next.val G.carrier G.mul r.R r.M f)
    (a : Vanishes V.toSets n.next.val G.carrier (R.put D.id) f) :
    ∃ ψ : Point C.H → Point D, Internal ψ ∧ Linear C n ψ ∧ Alternating C n.next ψ ∧
      ∀ t, V.Map t n.next.val G.carrier → R.put (ψ (Values.fill C t)).v = V.app f t := by
  let ψ (x : Point C.H) := read R f (trunc C n x)
  obtain ⟨B,k,m,l⟩ := b
  have u (x : Point C.H) := (k _).mpr (trunc_map C n x)
  have v (x : Point C.H) : R.put (ψ x).v = V.app f (trunc C n x) := at_read r m (u x)
  refine ⟨ψ,fun d => DG.read (R.decode ((DF.const _ _).ev (truncD C n d))),⟨?_,?_⟩,?_,?_⟩
  · intro x y e
    exact congrArg (read R f) (trunc_eq e)
  · intro i x y z j h
    apply Point.ext
    apply R.injective (Point.mem _) (Point.mem _)
    rw [←r.times,v,v,v]
    exact l i.val (N.lt_next_iff.mpr j) _ _ _ (u x) (u y) (u z) (trunc_triple j h)
  · intro x i j p q h
    apply Point.ext
    apply R.injective (Point.mem _) D.unit_mem
    rw [v]
    apply a _ (trunc_map C n x) i.val j.val p q
    rw [trunc_at C n x (p.trans q),trunc_at C n x q,h]
  intro t h
  rw [v,trunc_fill C h]

end Canonical
end Interval
end IU1636.Relative
