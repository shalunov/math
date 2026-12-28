import FiniteFormInduction1636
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

theorem exact (T : Closure.Self V) (C : Cube T.H V.omega)
    (c : V.Equinum (V.power V.omega) V.omegaTwo) (u : V.AtMost U V.omegaTwo)
    (h : ∀ i, V.mem i n.next.val → Axis V U X M i)
    {φ : V.obj → Point T.H} (d : InternalFn V (fun x => (φ x).v)) (v : Form U X M n.next.val φ) :
    ∃ K, V.Map K n.next.val (Pool V U T.H.carrier) ∧ Labels T.H X M n.next.val K ∧
      ∀ t, Word V U X n.next.val t → run C T.t (feed C K t) n = φ t := by
  obtain ⟨p,r⟩ := code T.H U X n.next.val (φ:=φ) d
  have y : Form U X M n.next.val (val T.H p) := by
    intro i l x y z s b w o
    rw [r x s,r y b,r z w]
    exact v _ l _ _ _ s b w o
  obtain ⟨K,m,k,e⟩ := universal T C c u h p y
  exact ⟨K,m,k,fun t a => (e t a).trans (r t a)⟩

theorem final (c : V.Equinum (V.power V.omega) V.omegaTwo) (d : Displays V) :
    ∃ (T : Closure.Self V) (C : Cube T.H V.omega), ∀ n : V.N,
    Regular (chart C T.P) T.P (fun x => run C T.t x n) ∧
    (∀ i x y z, i ≤ n → Triple C n i x y z →
      run C T.t z n = run C T.t x n * run C T.t y n) ∧
    (∀ U X M, V.AtMost U V.omegaTwo →
      (∀ i, V.mem i n.next.val → Axis V U X M i) → Universal C T.t U X M n) := by
  obtain ⟨T⟩ := Closure.complete d
  obtain ⟨C⟩ := cube T.comm V.omega
  exact ⟨T,C,fun n => ⟨fun a h => measurable C T.t T.borel a h n,
    linear C T.t n,fun _ _ _ => universal T C c⟩⟩

end FiniteForm
end Interval
end IU1636.Relative
