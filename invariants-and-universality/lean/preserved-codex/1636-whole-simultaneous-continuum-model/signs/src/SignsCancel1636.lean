import SignsPolar1636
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

variable {φ : Point C.H → Point D}
theorem Alternating.equal (a : Alternating C r φ) (u : i < r) (v : j < r) (b : i ≠ j)
    (e : atN C x i = atN C x j) : φ x = 1 := by
  rcases lt_or_gt_of_ne b with l|l
  · exact a x i j l v e
  exact a x j i l u e.symm

theorem cancel (B : Cube D V.omega) (d : Internal φ) (h : Linear C n φ)
    (a : Alternating C k φ) (v : k ≤ n) : Alternating C k.next (insert C B φ k) := by
  intro x i j p q e
  unfold insert
  rcases (N.lt_next_iff.mp q).eq_or_lt with b|b
  · subst j
    have u (m) (s : m < k) (l : m ≠ i) : atN B (terms C B φ k x) m = 1 := by
      rw [at_term _ _ _ d]
      apply a.equal p s l.symm
      rw [read_swap,read_swap,other l.symm p.ne,left,e]
    rw [single B p u,at_term _ _ _ d,fixed C e,mul_inv_cancel]
  have u (m) (_ : m < k) (l : m ≠ i) (t : m ≠ j) : atN B (terms C B φ k x) m = 1 := by
    rw [at_term _ _ _ d]
    apply a _ i j p b
    rw [read_swap,read_swap,other l.symm (p.trans b).ne,other t.symm b.ne,e]
  have t := orbit_swap C x i j i k
  rw [fixed C e,left,other (p.trans b).ne' b.ne'] at t
  rw [two B p b u,at_term _ _ _ d,at_term _ _ _ d,t,
    a x i j p b e]
  have g := polar h a p b (b.le.trans v) (swap C x j k)
  rw [←inv_eq_of_mul_eq_one_left g,mul_inv_cancel,inv_one,one_mul]

end Signs
end Interval
end IU1636.Relative
