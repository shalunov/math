import OperationRelative1636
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
namespace Values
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
open BorelFunctions (Roots)
open Heisenberg (Twist null row col both projections row_eq col_eq)
open Closure (Receives Supplies)
variable {L : Rational.Line V} {E : Circle V}
variable {S : Sparse.Sum L.H (V.power V.omega)} {B : Sparse.Sum E.G (V.power V.omega)}
variable {D : GroupCode V} {R : Presentation V D.carrier}

theorem accepts (T : Twist (null S.H B.H)) : Receives T.H := by
  intro X x b
  obtain ⟨Y,q,a,h,c⟩ := Rational.quotient x
  obtain ⟨p,i⟩ := Rational.into S a c (IU16410.ZFCModel.trans h b)
  obtain ⟨r,k⟩ := Essential.separates B x b
  refine ⟨both T (compose q.toArrow p) r,?_⟩
  intro z y e
  obtain ⟨u,v⟩ := T.same.mp e
  have t : TorsionPairs.Tor (z*y⁻¹) := (q.kernel _).mp (by
    rw [q.times,q.toArrow.inverse,i u,mul_inv_cancel])
  exact mul_inv_eq_one.mp (k _ t (by rw [r.times,r.inverse,v,mul_inv_cancel]))

theorem product_roots {T : Twist (null G H)} {P : Presentation V T.H.carrier}
    (s : Normalized.Product V G H P₁ P₂ T P) (a : Roots P₁) (b : Roots P₂) : Roots P := by
  intro n i
  obtain ⟨f,d,l,e⟩ := a n i
  obtain ⟨g,k,m,j⟩ := b n i
  refine ⟨fun x => T.pair (f ((row T).val x)) (g ((col T).val x)),
    fun u => T.pairD (d ((row T).df u)) (k ((col T).df u)),
    fun t u => s.merge t (l t (s.fst t u)) (m t (s.snd t u)),?_⟩
  intro x
  apply projections T
  · rw [(row T).pow,Heisenberg.row_eq,e]
  rw [(col T).pow,col_eq,j]

end Values
end Interval
end IU1636.Relative
