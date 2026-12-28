import AdicFormsBundle1636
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
namespace AdicTor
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
variable {A : Restriction (Tor (G:=L.H)) H} {B : Presentation V H.carrier}
variable {w : Bilinear G G D} {p q : Point H}
open TorsionPairs (killed killed_later)

theorem divides (F : Factorial V) (h : i ≤ j) : F.val i ∣ F.val j := by
  obtain ⟨k,rfl⟩ := N.gap h
  refine N.ind (P:=fun n => ∃ t, F.val (i+n) = F.val i * t) ?_ ?_ ?_ k
  · apply DP.exN
    exact DP.eqN (F.df (by expo1636)) ((DN.const _ _).mul (DN.read (DF.here _)))
  · exact ⟨1,by rw [add_zero,mul_one]⟩
  rintro n ⟨t,e⟩
  exact ⟨t * (i+n).next,by rw [N.addS,F.step,e,mul_assoc]⟩

theorem later (L : Completion F P₁) (g : Abelian G) (x : Point L.H) (h : i ≤ j) :
    Cong (F.val i) (L.val x i) (L.val x j) := by
  obtain ⟨k,rfl⟩ := N.gap h
  refine N.ind (P:=fun n => Cong (F.val i) (L.val x i) (L.val x (i+n)))
    (congD (DN.const _ _) (DG.const _ _) (L.df (DG.const _ _) (by expo1636))) ?_ ?_ k
  · rw [add_zero];exact Cong.refl _ _
  intro n a
  rw [N.addS]
  exact Cong.trans g a (Cong.down (divides F (le_add_of_nonneg_right n.nonneg)) (L.coherent x _))

def depth (F : Factorial V) (i n : V.N) := i + F.val i * n

theorem depthD {u v : 𝒳 → V.N} (F : Factorial V) (a : DN 𝒞 u) (b : DN 𝒞 v) :
    DN 𝒞 (fun t => depth F (u t) (v t)) := a.add ((F.df a).mul b)

theorem enough (F : Factorial V) (i : V.N) (h : 0 < n) :
    F.val i * n ∣ F.val (depth F i n) :=
  dvd_trans (show F.val i * n ∣ F.val (F.val i * n) from F.divides (mul_pos (F.pos _) h))
    (divides F (le_add_of_nonneg_left i.nonneg))

end AdicTor
end Interval
end IU1636.Relative
