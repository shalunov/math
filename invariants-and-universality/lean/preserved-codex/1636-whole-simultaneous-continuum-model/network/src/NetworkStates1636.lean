import FiniteFormFinal1636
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

def size (V : ZFCModel.{0}) (b a : V.obj) := N.read V (V.ev b a)

def src (V : ZFCModel.{0}) (s a i : V.obj) := V.ev (V.ev s a) i

def op (V : ZFCModel.{0}) (p a t : V.obj) := V.ev (V.ev p a) t

def State (G : GroupCode V) (S U X M h : V.obj) :=
  V.Map h S (Pool V U G.carrier) ∧ FiniteForm.Labels G X M S h

def Faithful (V : ZFCModel.{0}) (S X h : V.obj) :=
  ∀ i, V.mem i S → ∀ x y, V.mem x (V.ev X i) → V.mem y (V.ev X i) →
    V.ev (V.ev h i) x = V.ev (V.ev h i) y → x = y

theorem states (G : GroupCode V) (S U X M : V.obj) :
    ∃ J, ∀ h, V.mem h J ↔ State G S U X M h := by
  obtain ⟨B,b⟩ := V.map_space S (Pool V U G.carrier)
  obtain ⟨J,j⟩ := V.defineSet B (FiniteForm.Labels G X M S)
    (FiniteForm.labelsD (DF.const _ _) (DF.input V))
  exact ⟨J,fun t => by rw [j,b];rfl⟩

theorem initial (T : Closure.Self V) (c : V.Equinum (V.power V.omega) V.omegaTwo)
    (u : V.AtMost U V.omegaTwo) (h : ∀ i, V.mem i S → Axis V U X M i) :
    ∃ f, State T.H S U X M f ∧ Faithful V S X f := by
  let R (i k) := Input T.H (V.ev X i) (V.ev M i) k ∧
    ∀ x y, V.mem x (V.ev X i) → V.mem y (V.ev X i) → V.ev k x = V.ev k y → x=y
  obtain ⟨r,a⟩ := V.defineRel S (Pool V U T.H.carrier) R (by
    apply DP.both (FiniteForm.inputD ((DF.const _ X).ev DF.here1)
      ((DF.const _ M).ev DF.here1) (DF.here _))
    cells1634)
  obtain ⟨f,m,e⟩ := select a (by
    intro i l
    obtain ⟨b,H,t,z,g⟩ := h i l
    have n := IU16410.ZFCModel.trans (sub_bound b) (IU16410.ZFCModel.trans u (sym_bound c))
    rw [t] at n
    obtain ⟨p,j⟩ := T.accepts H g n
    obtain ⟨k,o,v⟩ := FiniteForm.input p
    rw [←t,←z] at o
    refine ⟨k,pooled b o.1,o,?_⟩
    intro x y s q eq
    let α : Point H := ⟨x,t ▸ s⟩
    let β : Point H := ⟨y,t ▸ q⟩
    have r : p.val α = p.val β := Point.ext (by rw [←v,←v];exact eq)
    exact congrArg Point.v (j r))
  have v (i) (t : V.mem i S) : R i (V.ev f i) := by rw [ev_map m t];exact e _ t
  exact ⟨f,⟨m,fun i t => (v i t).1⟩,fun i t => (v i t).2⟩

end Network
end Interval
end IU1636.Relative
