import ExpandHighest1636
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

def mask (C : Cube G V.omega) (f : V.obj) (n k : V.N)
    (φ : Point C.H → Point D) (x : Point C.H) :=
  if Tail C f n x k then φ x else 1

theorem maskD {k : 𝒳 → V.N} {x : 𝒳 → Point C.H} (d : Internal φ)
    (b : DN 𝒞 k) (a : DG 𝒞 x) :
    DG 𝒞 (fun z => mask C f n (k z) φ (x z)) :=
  Profiles.branchDG (tailD a.up b.up) (d a) (DG.const _ _)

theorem agrees (h : Prefix C n φ) : Prefix C n (mask C f n k φ) := by
  intro x y e
  have u : Tail C f n x k ↔ Tail C f n y k := by
    unfold Tail Peak
    refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun l => ?_
    refine forall_congr' fun j => forall_congr' fun t => forall_congr' fun _ => ?_
    rw [e i l,e j (t.trans l)]
  simp only [mask,u,h _ _ e]

theorem legal (h : Allowed C n φ) : Allowed C n (mask C f n k φ) := by
  intro i t x j a
  unfold mask
  split
  · exact h i t x j a
  exact Exponents.unit _

theorem initial (a : Abelian G) (b : Abelian D) (e : Basis (whole G) I) (f : V.obj)
    (d : Internal φ) (l : Linear C n φ) :
    ∃ ψ : Point C.H → Point D, Internal ψ ∧ Linear C n ψ ∧
      ∀ x, Letters C I n x → ψ x = mask C f n 0 φ x :=
  interpolate a b e (fun t => maskD d (DN.const _ _) t) (agrees l.1) (legal (allowed d l))

theorem switched (t : Letters C I n x) (a : i ≤ n) (b : j ≤ n) :
    Letters C I n (swap C x i j) := by
  intro l h
  rw [read_swap]
  exact t _ (Signs.below a b h)

theorem term_eval (d : Internal ψ) (h : ∀ x, Letters C I n x → ψ x = mask C f n k φ x)
    (l : Linear C n φ) (m : Alternating C n.next φ) (v : k ≤ n) (t : Letters C I n x)
    (a : i < k) (B : Cube D V.omega) :
    atN B (Signs.terms C B ψ k x) i =
      if Tail C f n x k.next ∧ Peak C f x k i then (φ x)⁻¹ else 1 := by
  rw [Signs.at_term C B ψ d,h _ (switched t (a.le.trans v) v),mask]
  have w := Signs.polar l m a (N.lt_next_iff.mpr v) v x
  simp only [criterion v a.le,inv_eq_of_mul_eq_one_right w]

end Expand
end Interval
end IU1636.Relative
