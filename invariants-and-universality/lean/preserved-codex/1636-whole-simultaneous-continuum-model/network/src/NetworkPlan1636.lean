import NetworkDiagram1636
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

theorem read_eq (g : V.mem x G.carrier) : (Point.read G x).v = x :=
  congrArg Point.v (Point.read_v ⟨x,g⟩)

variable (T : Closure.Self V) (C : Cube T.H V.omega)

def Plan (U X M b s d p a h K : V.obj) :=
  V.Map K (size V b a).next.val (Pool V U T.H.carrier) ∧
  FiniteForm.Labels T.H (profile V X s a) (profile V M s a) (size V b a).next.val K ∧
  ∀ t, Args V U X b s a t →
    (FiniteForm.run C T.t (feed C K t) (size V b a)).v = V.ev (V.ev h (V.ev d a)) (op V p a t)

theorem plan (c : V.Equinum (V.power V.omega) V.omegaTwo)
    (q : Diagram V A S U X M b s d p) (u : V.mem a A) (j : State T.H S U X M h) :
    ∃ K, Plan T C U X M b s d p a h K := by
  let f (x) := Point.read T.H (V.ev (V.ev h (V.ev d a)) (op V p a x))
  have i := j.2 _ (q.target _ u)
  have r (x) (t : Args V U X b s a x) :
      (f x).v = V.ev (V.ev h (V.ev d a)) (op V p a x) :=
    read_eq (ev_mem i.1 (q.typed _ u _ t))
  have e : Form U (profile V X s a) (profile V M s a) (size V b a).next.val f := by
    intro n l x y z α β γ k
    apply Point.ext
    rw [FiniteForm.atom_product,r _ α,r _ β,r _ γ,q.additive _ u _ l _ _ _ α β γ k]
    exact i.2 _ _ (q.typed _ u _ α) (q.typed _ u _ β)
  obtain ⟨K,m,l,g⟩ := FiniteForm.exact T C c q.bound (n:=size V b a) (fun _ => axis q u) (φ:=f)
    (fun t => (DG.read ((DF.const _ _).ev ((DF.const _ _).ev t))).val) e
  exact ⟨K,m,l,fun x y => (congrArg Point.v (g _ y)).trans (r _ y)⟩

end Network
end Interval
end IU1636.Relative
