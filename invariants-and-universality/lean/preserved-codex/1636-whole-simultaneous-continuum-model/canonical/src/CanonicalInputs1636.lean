import CanonicalGeneral1636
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
open Discrete (Total Bundle Placed Accepts)
open Operation (AddAt)
open Summands (Into)
open Values (Linear)
open Signs (Alternating)
variable {S₁ T₁ N₁ W₁ F₁ B₁ J₁ Θ Z₀ X₀ X₁ Y₁ F₀ : V.obj}
variable {r₁ : Realization (G:=G) P₁} {r₂ : Realization (G:=D) R}
variable {φ : Point C.H → Point D}
open FiniteForm (Axis Word Form Aligned)
variable {J₂ : Engine O} {A₂ : Cube J₂.C.H V.omega}
variable {r₀ : Realization (G:=O.group) O.P} {r₃ : Realization (G:=J₂.C.H) J₂.space}

theorem bound (c : V.Equinum (V.power V.omega) V.omegaTwo)
    (a : Axes V.toSets n.next.val X M) :
    ∃ U, V.AtMost U V.omegaTwo ∧ ∀ i, V.mem i n.next.val → Axis V U X M i := by
  have l := IU16410.ZFCModel.trans (sub_bound (V.omega_ord.1 _ n.next.nat))
    (sub_bound (inf_sub (inf_two V)))
  obtain ⟨U,u,h⟩ := common_space (φ:=V.ev X) (fun i => (DF.const _ X).ev i) l (by
    intro i t
    rw [a.1.eq t]
    exact IU16410.ZFCModel.trans (a.2.2 i t).1 (IU16410.small_of_equinum c))
  refine ⟨U,u,fun i t => ⟨h _ t,?_⟩⟩
  obtain ⟨_,o,J,y⟩ := a.2.2 i t
  rw [a.1.eq t,a.2.1.eq t]
  exact ⟨Conjugation.group y.1,rfl,rfl,Discrete.abelian y⟩

theorem args (a : Axes V.toSets N X M) (h : ∀ i, V.mem i N → Axis V U X M i) :
    Word V U X N x ↔ Args V.toSets N X x := by
  constructor
  · intro t
    refine ⟨⟨U,t.1⟩,fun i j => ?_⟩
    rw [←a.1.eq j,←ev_map t.1 j]
    exact t.2 i j
  rintro ⟨⟨B,m⟩,t⟩
  have k (i) (j : V.mem i N) : V.mem (V.ev x i) (V.ev X i) := by
    rw [ev_map m j,a.1.eq j]
    exact t i j
  exact ⟨⟨m.1,fun i j => ⟨(h i j).1 _ (by rw [←ev_map m j];exact k i j),(m.2 i j).2⟩⟩,k⟩

theorem table (a : Axes V.toSets N X M) (j : V.mem i N) :
    V.Map (V.ev M i) (cross V (V.ev X i) (V.ev X i)) (V.ev X i) := by
  obtain ⟨_,o,I,t⟩ := a.2.2 _ j
  rw [a.1.eq j,a.2.1.eq j]
  exact Language.table_map.mp t.1.1

theorem at_mul (a : Axes V.toSets N X M) (j : V.mem i N) (m : V.mem x (V.ev X i))
    (t : V.mem y (V.ev X i)) :
    V.ev (V.ev M i) (V.ordered x y) = V.productAt (V.app M i) x y := by
  rw [ev_map (table a j) (pair_mem m t),a.2.1.eq j]
  rfl

theorem aligned (a : Axes V.toSets N X M) (l : V.mem i N)
    (t : Word V U X N x) (v : Word V U X N y) (w : Word V U X N z)
    (h : Aligned V M N i x y z) :
    AddAt V.toSets N i x y z (V.app M i) := by
  constructor
  · rw [←ev_map t.1 l,←ev_map v.1 l,←ev_map w.1 l,
      ←at_mul a l (t.2 _ l) (v.2 _ l),h.1]
  intro j e k
  rw [←ev_map t.1 e,←ev_map v.1 e,←ev_map w.1 e]
  exact h.2 _ e k

end Canonical
end Interval
end IU1636.Relative
