import FiniteFormUnary1636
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
namespace FiniteForm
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

variable (T : Closure.Self V) (C : Cube T.H V.omega)

theorem successor (c : V.Equinum (V.power V.omega) V.omegaTwo)
    (u : V.AtMost U V.omegaTwo) (z : Axis V U X M n.next.val)
    (ih : Universal C T.t U X M n) : Universal C T.t U X M n.next := by
  obtain ⟨h,H,a,b,g⟩ := z
  intro f t
  obtain ⟨φ,q,d,j,e⟩ := factor (T:=T) (n:=n.next) c u h a b g
    (fun x => (DG.read ((DF.const _ f).ev x)).val) t
  obtain ⟨p,r⟩ := code T.H U X n.next.val (φ:=φ) d
  have y : Form U X M n.next.val (val T.H p) := by
    intro i l x y z s b w o
    rw [r x s,r y b,r z w]
    exact j _ l _ _ _ s b w o
  obtain ⟨K,m,l,o⟩ := ih p y
  obtain ⟨k,i,v⟩ := input q
  rw [←a,←b] at i
  have w := pooled h i.1
  refine ⟨_,plug_map m w,extend_input l i m w,?_⟩
  intro x s
  obtain ⟨x,y,j,i,t,rfl⟩ := drop s
  let α : Point H := ⟨y,by rwa [←a]⟩
  rw [extend_run _ _ m w j.1 t,o x j,r x j]
  change T.t.val _ (Point.read _ (V.ev k α.v)) = _
  rw [v,Point.read_v]
  exact e _ j α

theorem universal (c : V.Equinum (V.power V.omega) V.omegaTwo)
    (u : V.AtMost U V.omegaTwo) (h : ∀ i, V.mem i n.next.val → Axis V U X M i) :
    Universal C T.t U X M n := by
  let P (j : V.N) := j ≤ n → Universal C T.t U X M j
  refine N.ind (P:=P) ?_ ?_ ?_ n le_rfl
  · have d := DN.read (DF.input V)
    exact (DP.leN d (DN.const _ n)).imp (universalD C T.t U X M d)
  · exact fun _ => unary T C (h _ (N.lt_next_iff.mpr n.nonneg))
  intro j a b
  exact successor T C c u (h _ (N.lt_next_iff.mpr b))
    (a (le_trans (le_of_lt j.lt_next) b))

end FiniteForm
end Interval
end IU1636.Relative
