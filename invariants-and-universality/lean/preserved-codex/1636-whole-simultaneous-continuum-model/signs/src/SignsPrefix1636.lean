import SignsPartial1636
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

variable (B : Cube D V.omega)
variable {a b c : Point B.H}

theorem accum_congr (e : ∀ i, i < n → atN B a i = atN B b i) :
    accum B a n = accum B b n := by
  refine N.ind (P:=fun i => i ≤ n → accum B a i = accum B b i) ?_ ?_ ?_ n le_rfl
  · exact (DP.leN (DN.read (DF.input V)) (DN.const _ _)).imp
      (IU16410.DP.eqG (accumD B (DG.const _ _) (DN.read (DF.input V)))
        (accumD B (DG.const _ _) (DN.read (DF.input V))))
  · intro _
    rw [initial,initial]
  intro k h t
  have l := lt_of_lt_of_le k.lt_next t
  rw [more,more,h l.le,e _ l]

theorem accum_mul (d : Abelian D) (a b : Point B.H) (n : V.N) :
    accum B (a*b) n = accum B a n * accum B b n := by
  refine N.ind (P:=fun i => accum B (a*b) i = accum B a i * accum B b i) ?_ ?_ ?_ n
  · exact IU16410.DP.eqG (accumD B (DG.const _ _) (DN.read (DF.input V)))
      ((accumD B (DG.const _ _) (DN.read (DF.input V))).mul
        (accumD B (DG.const _ _) (DN.read (DF.input V))))
  · rw [initial,initial,initial,one_mul]
  intro k h
  rw [more,more,more,h,atN,B.times k.nat]
  rw [mul_assoc,mul_assoc,←mul_assoc (accum B b k),d (accum B b k) (B.get a k.val),mul_assoc]

theorem accum_one (d : Abelian D) (n : V.N) : accum B 1 n = 1 := by
  have e := accum_mul B d 1 1 n
  rw [one_mul] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

theorem pointwise (d : Abelian D)
    (e : ∀ i, i < n → atN B c i = atN B a i * atN B b i) :
    accum B c n = accum B a n * accum B b n := by
  rw [←accum_mul B d]
  exact accum_congr B fun i t => (e i t).trans (B.times i.nat _ _).symm

end Signs
end Interval
end IU1636.Relative
