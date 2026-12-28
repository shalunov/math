import AdicWordPredicate1636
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
namespace AdicWord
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
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
open Resolution (Integers)
open Heisenberg (powers_measurable Twist null col both)
open Rational (span span_group)
open Summands (compose)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {P : Presentation V I} {Q : Presentation V Z'.G.carrier}
  {N : Presentation V W.H.carrier}

variable {s : Assignment P P₁}
namespace Graph
variable (D : Graph L' s)

theorem difference (x : Point D.T.rat.H) (a b : Point G) (h : D.valid (D.U.pair x b)) :
    D.valid (D.U.pair x a) ↔ Tor (a*b⁻¹) := by
  have t : D.U.pair x a * (D.U.pair x b)⁻¹ = D.U.pair 1 (a*b⁻¹) := by
    apply Heisenberg.projections D.U
    · rw [Arrow.times,Arrow.inverse,Heisenberg.row_eq,Heisenberg.row_eq,
        Heisenberg.row_eq,mul_inv_cancel]
    rw [Arrow.times,Arrow.inverse,Heisenberg.col_eq,Heisenberg.col_eq,Heisenberg.col_eq]
  rw [←D.pure,←t]
  exact ⟨fun k => D.subgroup.times k (D.subgroup.inv h),
    fun k => by simpa only [inv_mul_cancel_right] using D.subgroup.times k h⟩

theorem root (x : Point D.U.H) (p : 0 < n) (h : D.valid (power x n)) : D.valid x := by
  obtain ⟨m,b,e⟩ := h
  exact ⟨n*m,mul_pos p b,by rw [Exponents.mul];exact e⟩
end Graph

structure CompatibleWords (L : Rational.Line V) (s : Assignment P P₁) where
  D : Graph L s
  H : GroupCode V
  r : Restriction D.valid H
  Q : Presentation V H.carrier
  law : Law Q
  induced : ∀ {Z A} {x : V.obj → Point H}, Sample Q Z A x ↔
    Sample D.R Z A (fun t => r.val (x t))

theorem words (L : Rational.Line V) (s : Assignment P P₁) (g : Abelian G) (l : Law P₁) :
    Nonempty (CompatibleWords L s) := by
  obtain ⟨D⟩ := graph L s g l
  obtain ⟨H,⟨r⟩⟩ := Cosets.restrict D.subgroup
  obtain ⟨Q,b,h⟩ := TorsionPairs.induced D.law.law D.borel r
  exact ⟨⟨D,H,r,Q,b,fun {_ _ _} => h⟩⟩

namespace CompatibleWords
variable (M : CompatibleWords L' s)
theorem swap : Abelian M.H := by
  intro x y
  apply M.r.inj
  rw [M.r.times,M.r.times,M.D.swap]

def word := compose M.r.toArrow (Heisenberg.row M.D.U)
def record := compose M.r.toArrow (col M.D.U)
theorem word_plot : Regular M.Q M.D.T.m M.word.val :=
  fun a h => M.D.law.fst a (M.induced.mp h)
theorem record_plot : Regular M.Q P₁ M.record.val :=
  fun a h => M.D.law.snd a (M.induced.mp h)
theorem pair (x : Point M.H) : M.D.U.pair (M.word.val x) (M.record.val x) = M.r.val x := by
  apply Heisenberg.projections M.D.U
  · exact Heisenberg.row_eq _ _ _
  exact Heisenberg.col_eq _ _ _
theorem valid (x : Point M.H) : M.D.valid (M.D.U.pair (M.word.val x) (M.record.val x)) :=
  (M.pair x).symm ▸ M.r.mem x
end CompatibleWords

end AdicWord
end Interval
end IU1636.Relative
