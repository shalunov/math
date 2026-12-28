import FiniteFormAppend1636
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

def Form (U X M n : V.obj) (f : V.obj → Point G) :=
  ∀ i, V.mem i n → ∀ x y z, Word V U X n x → Word V U X n y → Word V U X n z →
    Aligned V M n i x y z → f z = f x * f y

theorem drop (h : Word V U X n.next.val x) :
    ∃ t y, Word V U X n.val t ∧ V.mem y (V.ev X n.val) ∧
      V.mem y U ∧ plug V n.val t y = x := by
  obtain ⟨t,m,e⟩ := V.func n.val U (V.ev x) (by cells1634)
    (fun _ l => ev_mem h.1 ((V.mem_succ _ _).mpr (.inl l)))
  have a := ev_mem h.1 n.lt_next
  refine ⟨t,_,⟨m,fun j l => by rw [e j l]; exact h.2 j ((V.mem_succ _ _).mpr (.inl l))⟩,
    h.2 _ n.lt_next,a,ev_ext (plug_map m a) h.1 ?_⟩
  intro i b
  rcases (V.mem_succ _ _).mp b with l|rfl
  · rw [before m a l,e _ l]
  exact last m a

theorem vertical (h : V.sub (V.ev X n.val) U) (t : Word V U X n.val x)
    {a b c : V.obj} (i : V.mem a (V.ev X n.val)) (j : V.mem b (V.ev X n.val))
    (k : V.mem c (V.ev X n.val)) (p : c = V.ev (V.ev M n.val) (V.ordered a b)) :
    Aligned V M n.next.val n.val (plug V n.val x a) (plug V n.val x b) (plug V n.val x c) := by
  constructor
  · rwa [last t.1 (h _ i),last t.1 (h _ j),last t.1 (h _ k)]
  intro u v l
  have e := ((V.mem_succ _ _).mp v).resolve_right l
  rw [before t.1 (h _ i) e,before t.1 (h _ j) e,before t.1 (h _ k) e]
  exact ⟨rfl,rfl⟩

theorem horizontal (t : Word V U X n.val x) (u : Word V U X n.val y)
    (v : Word V U X n.val z) (a : V.mem i n.val) (b : V.mem k U)
    (s : Aligned V M n.val i x y z) :
    Aligned V M n.next.val i (plug V n.val x k) (plug V n.val y k) (plug V n.val z k) := by
  constructor
  · rw [before t.1 b a,before u.1 b a,before v.1 b a]
    exact s.1
  intro j h l
  rcases (V.mem_succ _ _).mp h with d|rfl
  · rw [before t.1 b d,before u.1 b d,before v.1 b d]
    exact s.2 _ d l
  rw [last t.1 b,last u.1 b,last v.1 b]
  exact ⟨rfl,rfl⟩

end FiniteForm
end Interval
end IU1636.Relative
