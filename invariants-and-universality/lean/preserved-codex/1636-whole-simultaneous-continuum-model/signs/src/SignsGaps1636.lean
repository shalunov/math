import SignsPrefix1636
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

variable (B : Cube D V.omega) {a : Point B.H}

theorem gap (t : k ≤ n) (e : ∀ i, k ≤ i → i < n → atN B a i = 1) :
    accum B a n = accum B a k := by
  refine N.ind (P:=fun i => k ≤ i → i ≤ n → accum B a i = accum B a k) ?_ ?_ ?_ n t le_rfl
  · have h := DN.read (DF.input V)
    exact (DP.leN (DN.const _ _) h).imp ((DP.leN h (DN.const _ _)).imp
      (IU16410.DP.eqG (accumD B (DG.const _ _) h) (DG.const _ _)))
  · intro z _
    rw [le_antisymm z k.nonneg]
  intro i h l r
  rcases l.eq_or_lt with s|s
  · rw [s]
  have u := N.lt_next_iff.mp s
  have v := N.next_le_iff.mp r
  rw [more,e i u v,mul_one,h u v.le]

theorem empty (h : ∀ i, i < n → atN B a i = 1) : accum B a n = 1 :=
  (gap B n.nonneg (fun i _ => h i)).trans (initial _ _)

theorem single (t : k < n) (h : ∀ i, i < n → i ≠ k → atN B a i = 1) :
    accum B a n = atN B a k := by
  rw [gap B (N.next_le_iff.mpr t) (fun i l u => h i u (N.next_le_iff.mp l).ne'),
    more,empty B (fun i l => h i (l.trans t) l.ne),one_mul]

theorem two (s : i < j) (t : j < n)
    (h : ∀ k, k < n → k ≠ i → k ≠ j → atN B a k = 1) :
    accum B a n = atN B a i * atN B a j := by
  have e (k) (b : j.next ≤ k) (l : k < n) := h k l (s.trans (N.next_le_iff.mp b)).ne'
    (N.next_le_iff.mp b).ne'
  rw [gap B (N.next_le_iff.mpr t) e,more,single B s (fun k u p => h k (u.trans t) p u.ne)]

end Signs
end Interval
end IU1636.Relative
