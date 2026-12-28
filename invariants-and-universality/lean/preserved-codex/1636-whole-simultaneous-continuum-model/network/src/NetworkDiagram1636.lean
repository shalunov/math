import NetworkStates1636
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

def profile (V : ZFCModel.{0}) (X s a : V.obj) :=
  vec V V.omega (fun i => V.ev X (src V s a i))

theorem profileD (X s : V.obj) : InternalFn V (profile V X s) := by
  intro _ _ a h
  unfold profile src
  exact vectorsDF (φ:=fun z i => V.ev X (V.ev (V.ev s (a z)) i))
    (fun _ => fun i => (DF.const _ _).ev (((DF.const _ _).ev (DF.const _ _)).ev i))
    ((DF.const _ _).ev (((DF.const _ _).ev h.up.up).ev (DF.here _)))

theorem at_profile (X : V.obj) (b : V.mem i V.omega) :
    V.ev (profile V X s a) i = V.ev X (src V s a i) := by
  have d : InternalFn V (fun j => V.ev X (src V s a j)) :=
    fun j => (DF.const _ _).ev (((DF.const _ _).ev (DF.const _ _)).ev j)
  obtain ⟨B,m,_⟩ := image_family (φ:=fun j => V.ev X (src V s a j)) d V.omega
  exact Interval.read (α:=fun j => V.ev X (src V s a j)) d (X:=B) (fun j h => (m _).mpr ⟨j,h,rfl⟩) b

def Args (V : ZFCModel.{0}) (U X b s a t : V.obj) :=
  Word V U (profile V X s a) (size V b a).next.val t

structure Diagram (V : ZFCModel.{0}) (A S U X M b s d p : V.obj) : Prop where
  bound : V.AtMost U V.omegaTwo
  axis : ∀ i, V.mem i S → Axis V U X M i
  fromSlot : ∀ a, V.mem a A → ∀ i, V.mem i (size V b a).next.val → V.mem (src V s a i) S
  target : ∀ a, V.mem a A → V.mem (V.ev d a) S
  typed : ∀ a, V.mem a A → ∀ x, Args V U X b s a x → V.mem (op V p a x) (V.ev X (V.ev d a))
  additive : ∀ a, V.mem a A → ∀ i, V.mem i (size V b a).next.val → ∀ x y z,
    Args V U X b s a x → Args V U X b s a y → Args V U X b s a z →
    Aligned V (profile V M s a) (size V b a).next.val i x y z →
    op V p a z = V.ev (V.ev M (V.ev d a)) (V.ordered (op V p a x) (op V p a y))

theorem axis (q : Diagram V A S U X M b s d p) (h : V.mem a A)
    (e : V.mem i (size V b a).next.val) :
    Axis V U (profile V X s a) (profile V M s a) i := by
  have l := V.omega_ord.1 _ (size V b a).next.nat _ e
  unfold Axis
  rw [at_profile _ l,at_profile _ l]
  exact q.axis _ (q.fromSlot _ h _ e)

end Network
end Interval
end IU1636.Relative
