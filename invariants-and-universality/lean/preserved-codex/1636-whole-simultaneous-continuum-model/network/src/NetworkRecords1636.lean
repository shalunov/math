import NetworkAction1636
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

abbrev Paths (V : ZFCModel.{0}) (A : V.obj) := Discrete.Words V (cross V A V.omega)

def child (P : Paths V A) (a i w : V.obj) := P.push (V.ordered a i) w

theorem child_mem (P : Paths V A) (a₁ : V.mem a A) (i₁ : V.mem i V.omega)
    (w₁ : V.mem w P.W) : V.mem (child P a i w) P.W :=
  P.cons (pair_mem a₁ i₁) w₁

structure Records (T : Closure.Self V) (C : Cube T.H V.omega)
    (P : Paths V A) (S U X M b s d p : V.obj) where
  R : V.obj
  state : ∀ w, V.mem w P.W → State T.H S U X M (V.ev R w)
  faithful : Faithful V S X (V.ev R V.empty)
  link : ∀ a w, V.mem a A → V.mem w P.W →
    ∃ K, Plan T C U X M b s d p a (V.ev R w) K ∧
      ∀ i, V.mem i (size V b a).next.val →
        V.ev (V.ev R (child P a i w)) (src V s a i) = V.ev K i

theorem records (T : Closure.Self V) (C : Cube T.H V.omega) (P : Paths V A)
    (c : V.Equinum (V.power V.omega) V.omegaTwo) (q : Diagram V A S U X M b s d p) :
    Nonempty (Records T C P S U X M b s d p) := by
  obtain ⟨f,u,l⟩ := initial T c q.bound q.axis
  obtain ⟨J,r⟩ := states T.H S U X M
  obtain ⟨K,m⟩ := plans T C c q r
  have closed : ∀ ⦃z h⦄, V.mem z (cross V A V.omega) → V.mem h J →
      V.mem (update V S b s K z h) J := by
    intro z h e j
    obtain ⟨a,i,v,_,rfl⟩ := (cross_spec V _ _ _).mp e
    exact (r _).mpr (updated (m _ _ v j) ((r _).mp j) i).1
  let D : Discrete.Action V (cross V A V.omega) :=
    ⟨J,f,update V S b s K,updateD V S b s K,(r _).mpr u,closed⟩
  obtain ⟨R,t,v,e⟩ := Discrete.Action.run P D
  refine ⟨⟨R,fun w i => (r _).mp (ev_mem t i),by rw [v];exact l,?_⟩⟩
  intro a w j k
  have y : V.mem (V.ev R w) J := ev_mem t k
  have h := m a _ j y
  refine ⟨_,h,?_⟩
  intro i a'
  have o := V.omega_ord.1 _ (size V b a).next.nat _ a'
  rw [child,e _ _ (pair_mem j o) k]
  exact ((updated h ((r _).mp y) i).2 _ (q.fromSlot _ j _ a')).trans
    (ite_eq_left ⟨a',rfl⟩)

end Network
end Interval
end IU1636.Relative
