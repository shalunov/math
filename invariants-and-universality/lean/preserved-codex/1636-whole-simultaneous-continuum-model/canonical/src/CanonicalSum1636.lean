import CanonicalCountable1636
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
namespace Canonical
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
open Values (Output Engine)
open Heisenberg (Kills)
open Discrete (StandardAbelian AbelianOn)
variable {L : Rational.Line V} {E : Circle V} {O : Output V}
variable {D : GroupCode V} {R : Presentation V D.carrier}
variable {Y₀ L₀ K₀ N O₀ Λ J₀ g h v b c : V.obj}

def Row (V : Sets.{0}) (A o x : V.obj) :=
  V.Map x (V.power V.omega) A ∧
  ∃ S n, V.mem n V.omega ∧ V.Equinum S n ∧
    ∀ i, V.mem i S ↔ V.mem i (V.power V.omega) ∧ V.app x i ≠ o

def SumAt (V : Sets.{0}) (A M o F T : V.obj) :=
  (∀ x, V.mem x F ↔ Row V A o x) ∧ Language.Table V F T ∧
  ∀ x y, V.mem x F → V.mem y F → ∀ i, V.mem i (V.power V.omega) →
    V.app (V.productAt T x y) i = V.productAt M (V.app x i) (V.app y i)

def Paired (V : Sets.{0}) (F T B L Y N : V.obj) :=
  ∃ Z p, V.Product F B Z ∧ V.Map p Z Y ∧ V.InjOn p Z ∧ V.Onto p Z Y ∧
  ∀ x y u v, V.mem x F → V.mem y F → V.mem u B → V.mem v B →
    V.app p (V.ordered (V.productAt T x y) (V.productAt L u v)) =
    V.productAt N (V.app p (V.ordered x u)) (V.app p (V.ordered y v))

def DX (V : Sets.{0}) (Y N : V.obj) :=
  ∃ A M o J C R p I F T B L, Rationals V A M o J ∧ Fractions V C R p I ∧
    SumAt V A M o F T ∧ SumAt V C R p B L ∧ Paired V F T B L Y N

theorem row_iff :
    Row V.toSets A o x ↔ SparseMap V (V.power V.omega) A o x := by
  constructor
  · rintro ⟨m,S,n,a,e,t⟩
    have b : S = support V (V.power V.omega) o x := by
      apply V.laws.ext
      intro i
      rw [t,support_iff]
      exact and_congr_right fun h => by rw [ev_map m h]
    exact ⟨m,n,a,b ▸ e⟩
  rintro ⟨m,n,a,e⟩
  refine ⟨m,_,n,a,e,fun i => ?_⟩
  rw [support_iff]
  exact and_congr_right fun h => by rw [ev_map m h]

theorem sum (S : Sparse.Sum G (V.power V.omega)) :
    SumAt V.toSets G.carrier G.mul G.id S.H.carrier S.H.mul := by
  refine ⟨fun x => (S.carrier x).trans row_iff.symm,S.H.binary,?_⟩
  intro x y u v i a
  let α : Point S.H := ⟨x,u⟩
  let β : Point S.H := ⟨y,v⟩
  have h := congrArg Point.v (S.times a α β)
  change (S.get (α*β) i).v = V.productAt G.mul (S.get α i).v (S.get β i).v at h
  rw [S.at_val a,S.at_val a,S.at_val a,ev_map (S.map _) a,
    ev_map (S.map _) a,ev_map (S.map _) a] at h
  exact h

end Canonical
end Interval
end IU1636.Relative
