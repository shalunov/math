import ExpandOrder1636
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
namespace Expand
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
open Cyclic (Basis whole hull_le)
open Summands (Compatible)
open Signs (put read_put kept putD act actD active codes save saved recover)
variable {φ ψ τ : Point C.H → Point D}
variable {Q : Cube D C.H.carrier}
open Signs (turn swap read_swap Alternating)
open Heisenberg (before)
variable {f : V.obj} {W : Signs.Operator C B}

theorem highest (r : Ranks G f) (h : Alternating C n.next φ) (p : φ x ≠ 1) (t : k ≤ n) :
    ∃ i, i ≤ k ∧ Peak C f x k i := by
  refine N.ind (P:=fun m => m ≤ n → ∃ i, i ≤ m ∧ Peak C f x m i) ?_ ?_ ?_ k t
  · apply DP.imp (DP.leN (DN.read (DF.input V)) (DN.const _ _))
    apply DP.exN
    exact (DP.leN (DN.read (DF.here _)) (DN.read (DF.input V).up)).both
      (peakD (DG.const _ _) (DN.read (DF.input V).up) (DN.read (DF.here _)))
  · exact fun _ => ⟨0,le_rfl,fun j l b => (b (le_antisymm l j.nonneg)).elim⟩
  intro m ih b
  obtain ⟨i,l,e⟩ := ih (m.lt_next.le.trans b)
  have a := lt_of_le_of_lt l m.lt_next
  rcases r.trich (atN C x i) (atN C x m.next) with u|u|u
  · exact (p (h x i m.next a (N.lt_next_iff.mpr b) u)).elim
  · refine ⟨m.next,le_rfl,?_⟩
    intro j v g
    by_cases z : j=i
    · rw [z]
      exact u
    exact r.trans _ _ _ (e j (N.lt_next_iff.mp (lt_of_le_of_ne v g)) z) u
  refine ⟨i,a.le,?_⟩
  intro j v g
  rcases v.eq_or_lt with q|q
  · rwa [q]
  exact e j (N.lt_next_iff.mp q) g

theorem peak_swap (u : i ≤ k) (v : j ≤ k) :
    Peak C f (swap C x i j) k r ↔ Peak C f x k (turn i j r) := by
  constructor
  · intro h m s b
    have p : turn i j m ≠ r := fun e => b (by rw [←e,Signs.undo])
    have z := h _ (Signs.below u v s) p
    rwa [read_swap,read_swap,Signs.undo] at z
  intro h m s b
  rw [read_swap,read_swap]
  exact h _ (Signs.below u v s) ((Signs.inj i j).ne b)

theorem tail_swap (a : i ≤ k) :
    Tail C f n (swap C x i k) k.next ↔ Tail C f n x k.next := by
  have u (j) (h : k.next ≤ j) : Peak C f (swap C x i k) j j ↔ Peak C f x j j := by
    have d := N.next_le_iff.mp h
    rw [peak_swap (a.trans d.le) d.le,Signs.other (lt_of_le_of_lt a d).ne' d.ne']
  exact ⟨fun r j t b => (u j t).mp (r j t b),fun r j t b => (u j t).mpr (r j t b)⟩

theorem advance (a : k ≤ n) :
    Tail C f n x k ↔ Tail C f n x k.next ∧ Peak C f x k k := by
  refine ⟨fun h => ⟨fun j u => h j (k.lt_next.le.trans u),h k le_rfl a⟩,?_⟩
  intro h j t b
  rcases t.eq_or_lt with p|p
  · rw [←p]
    exact h.2
  exact h.1 j (N.next_le_iff.mpr p) b

theorem criterion (a : k ≤ n) (v : i ≤ k) :
    Tail C f n (swap C x i k) k ↔ Tail C f n x k.next ∧ Peak C f x k i := by
  rw [advance a,tail_swap v,peak_swap v le_rfl,Signs.right]

end Expand
end Interval
end IU1636.Relative
