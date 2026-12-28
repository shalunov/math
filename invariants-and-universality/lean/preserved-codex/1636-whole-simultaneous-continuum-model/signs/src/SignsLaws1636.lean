import SignsFormula1636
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

namespace Operator
variable (W : Operator C B)

theorem stageD {i : 𝒳 → V.N} {t : 𝒳 → V.obj} (b : DN 𝒞 i) (d : DF 𝒞 t) :
    DF 𝒞 (fun z => save (W.stage (t z) (i z))) :=
  vectorsDF (φ:=fun z a => (W.stage (t z) (i z) (Point.read C.H a)).v)
    (fun _ {_ _ _} a => (W.df (DF.const _ _) (DN.const _ _) (DG.read a)).val)
    (W.df d.up.up b.up.up (DG.read (DF.here _))).val

theorem checkD (n : V.N) {i : 𝒳 → V.N} {t : 𝒳 → V.obj} (b : DN 𝒞 i) (d : DF 𝒞 t) :
    DP 𝒞 (fun z => Linear C n (W.stage (t z) (i z)) ∧
      Alternating C (i z) (W.stage (t z) (i z))) := by
  apply DP.congr ((linearD C D n (W.stageD b d)).both (alternatingD C D b (W.stageD b d)))
  intro z
  rw [recover (W.internal _ _)]

theorem laws {φ : Point C.H → Point D} (d : Internal φ) (a : Abelian D)
    (h : Linear C n φ) (p : k ≤ n.next) : Linear C n (W.alt φ k) ∧ Alternating C k (W.alt φ k) := by
  refine N.ind (P:=fun i => i ≤ n.next → Linear C n (W.alt φ i) ∧ Alternating C i (W.alt φ i))
    ?_ ?_ ?_ k p
  · exact (DP.leN (DN.read (DF.input V)) (DN.const _ _)).imp
      (W.checkD n (DN.read (DF.input V)) (DF.const _ _))
  · intro _
    rw [W.start d]
    exact ⟨h,fun _ _ j _ l => (not_lt_of_ge j.nonneg l).elim⟩
  intro j ih e
  obtain ⟨l,m⟩ := ih (j.lt_next.le.trans e)
  have r := N.lt_next_iff.mp (N.next_le_iff.mp e)
  rw [W.step d]
  exact ⟨linear C B _ a (W.internal _ _) l r,cancel B (W.internal _ _) l m r⟩

theorem correct {φ : Point C.H → Point D} (d : Internal φ) (a : Abelian D)
    (h : Linear C n φ) (l : Law R) (f : Regular (chart C P₁) R φ) :
    Internal (W.alt φ n.next) ∧ Regular (chart C P₁) R (W.alt φ n.next) ∧
      Linear C n (W.alt φ n.next) ∧ Alternating C n.next (W.alt φ n.next) :=
  ⟨W.internal _ _,W.borel d l f _,W.laws d a h le_rfl⟩
end Operator

end Signs
end Interval
end IU1636.Relative
