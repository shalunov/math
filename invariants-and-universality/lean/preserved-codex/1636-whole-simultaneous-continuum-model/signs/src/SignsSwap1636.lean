import SignsTurn1636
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
namespace Signs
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
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}

variable (C : Cube G V.omega) {x y z : Point C.H}

def swap (x : Point C.H) (i j : V.N) :=
  assemble C (fun k => atN C x (turn i j k))

theorem swapD {x : 𝒳 → Point C.H} {i j : 𝒳 → V.N} (a : DG 𝒞 x)
    (b : DN 𝒞 i) (c : DN 𝒞 j) :
    DG 𝒞 (fun z => swap C (x z) (i z) (j z)) :=
  assembleD C (φ:=fun z k => atN C (x z) (turn (i z) (j z) k))
    (fun _ {_ _ _} k => C.df (DG.const _ _) (turnD (DN.const _ _) (DN.const _ _) k))
    (fun k => C.df a.up.up (turnD b.up.up c.up.up k))

theorem read_swap (x : Point C.H) (i j k : V.N) :
    atN C (swap C x i j) k = atN C x (turn i j k) :=
  at_assemble C (φ:=fun k => atN C x (turn i j k))
    (fun l => C.df (DG.const _ _) (turnD (DN.const _ _) (DN.const _ _) l)) k

theorem ext {x y : Point C.H} (h : ∀ k, atN C x k = atN C y k) : x=y :=
  C.ext fun k a => h ⟨k,a⟩

theorem fixed (e : atN C x i = atN C x j) : swap C x i j = x := by
  apply ext
  intro k
  rw [read_swap]
  by_cases a : k=i
  · rw [a,left,e]
  by_cases b : k=j
  · rw [b,right,e]
  rw [other a b]

theorem orbit_swap (x : Point C.H) (i j s t : V.N) :
    swap C (swap C x i j) s t = swap C (swap C x (turn i j s) (turn i j t)) i j := by
  apply ext
  intro k
  simp only [read_swap,equivariant _ (inj i j) s t k]

theorem swap_plot (i j : V.N) : Regular (chart C P₁) (chart C P₁)
    (fun x => swap C x i j) := by
  intro Z A x a h
  apply samples (fun d => (swapD C (h.dg d) (DN.const _ _) (DN.const _ _)).val)
  intro k
  simp only [read_swap]
  exact entry a h _

theorem swap_triple (a : i ≤ n) (b : j ≤ n) (l : Triple C n k x y z) :
    Triple C n (turn i j k) (swap C x i j) (swap C y i j) (swap C z i j) := by
  constructor
  · simp only [read_swap,undo,l.1]
  intro r h e
  have u : turn i j r ≠ k := fun w => e (by rw [← w,undo])
  simp only [read_swap]
  exact l.2 _ (below a b h) u

end Signs
end Interval
end IU1636.Relative
