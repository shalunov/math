import SignsSample1636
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

def turn (i j k : V.N) := if k = i then j else if k = j then i else k

theorem turnD {i j k : 𝒳 → V.N} (a : DN 𝒞 i) (b : DN 𝒞 j) (c : DN 𝒞 k) :
    DN 𝒞 (fun z => turn (i z) (j z) (k z)) := by
  unfold DN turn
  simp only [apply_ite N.val]
  exact branch (DP.eqN c.up a.up) b (branch (DP.eqN c.up b.up) a c)

theorem left (i j : V.N) : turn i j i = j := by simp [turn]

theorem right (i j : V.N) : turn i j j = i := by
  by_cases e : j=i <;> simp [turn,e]

theorem other (a : k ≠ i) (b : k ≠ j) : turn i j k = k := by simp [turn,a,b]

theorem undo (i j k : V.N) : turn i j (turn i j k) = k := by
  by_cases h : k=i
  · rw [h,left,right]
  by_cases b : k=j
  · rw [b,right,left]
  rw [other h b,other h b]

theorem inj (i j : V.N) : Function.Injective (turn i j) :=
  Function.LeftInverse.injective (undo i j)

theorem below (a : i ≤ n) (b : j ≤ n) (c : k ≤ n) : turn i j k ≤ n := by
  unfold turn
  split
  · exact b
  split
  · exact a
  exact c

theorem same (i k : V.N) : turn i i k = k := by by_cases e : k=i <;> simp [turn,e]

theorem equivariant (f : V.N → V.N) (h : Function.Injective f) (i j k : V.N) :
    f (turn i j k) = turn (f i) (f j) (f k) := by
  by_cases a : k=i
  · rw [a,left,left]
  by_cases b : k=j
  · rw [b,right,right]
  rw [other a b,other (h.ne a) (h.ne b)]

end Signs
end Interval
end IU1636.Relative
