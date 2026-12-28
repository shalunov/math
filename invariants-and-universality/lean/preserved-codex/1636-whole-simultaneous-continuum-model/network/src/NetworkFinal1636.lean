import NetworkPlot1636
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
namespace Network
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
open FiniteForm (Axis Form Word Aligned Pool Input pooled feed)
open Discrete (Words Action)
variable {h g c b B₀ R₀ F₀ S₀ : V.obj}

def Embeds (D : Machine V A b) (S U X M s d p : V.obj) :=
  ∃ e : V.obj → V.obj → Point D.B.H, Binary V (fun i x => (e i x).v) ∧
    (∀ i, V.mem i S → ∀ x y, V.mem x (V.ev X i) → V.mem y (V.ev X i) →
      (e i x = e i y → x = y) ∧
      e i (V.ev (V.ev M i) (V.ordered x y)) = e i x * e i y) ∧
    (∀ a, V.mem a A → ∀ x, Args V U X b s a x → ∀ y,
      (∀ i, V.mem i (size V b a).next.val →
        V.ev y i = (e (src V s a i) (V.ev x i)).v) → D.out a y = e (V.ev d a) (op V p a x))

theorem embeds (D : Machine V A b) (c : V.Equinum (V.power V.omega) V.omegaTwo)
    (q : Diagram V A S U X M b s d p) : Embeds D S U X M s d p := by
  obtain ⟨R⟩ := records D.T D.C D.P c q
  exact ⟨D.embed R,fun i x => (D.embedD R i x).val,
    fun _ j _ _ x y => ⟨D.injective R j x y,D.times R j x y⟩,
    fun _ j _ x _ => D.commutes R j x⟩

theorem final (c : V.Equinum (V.power V.omega) V.omegaTwo) (d : Displays V)
    (u : V.AtMost A V.omega) (b : V.obj) :
    ∃ (D : Machine V A b) (r : Realization (G:=D.B.H) D.PP),
      Discrete.StandardAbelian V.toSets r.R r.M (D.PP.put D.B.H.id) r.J D.PP.K ∧
      (∀ a, V.mem a A → ∀ Z E, Family V Z E → ∀ α : V.obj → V.obj, InternalFn V α →
        (∀ i, V.mem i V.omega → Sample D.PP Z E (fun t => Point.read D.B.H (V.ev (α t) i))) →
          Sample D.PP Z E (fun t => D.out a (α t))) ∧
      ∀ S U X M s d p, Diagram V A S U X M b s d p → Embeds D S U X M s d p := by
  obtain ⟨D⟩ := machine u b d
  obtain ⟨r⟩ := Sparse.realize D.law
  exact ⟨D,r,r.abelian D.B.swap,fun _ h _ _ j _ => D.measurable h j,
    fun _ _ _ _ _ _ _ => embeds D c⟩

end Network
end Interval
end IU1636.Relative
