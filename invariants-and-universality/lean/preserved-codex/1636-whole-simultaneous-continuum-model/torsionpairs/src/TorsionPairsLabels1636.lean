import TorsionPairsSequence1636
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
namespace TorsionPairs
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open Truncation (Forms Quiet)
variable {Y' : GroupCode V} {C₁ : Cube Y' V.omega} {P₄ : Presentation V D.carrier}
  {Q₁ : Presentation V Y'.carrier} {D₁ : Factorial V} {F₁ : Forms Y' D}
open Residue (read readD)
variable {c : V.obj} {D₂ : Factorial V} {s : V.obj}

theorem label (C₁ : Cube Y' V.omega) {u : V.N → V.obj}
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i : 𝒳 → V.N},
      DN 𝒞 i → DF 𝒞 (fun t => u (i t)))
    (l : ∀ n, Linear G Y' (u n)) :
    ∃ q : Arrow G C₁.H, ∀ n : V.N, ∀ x, C₁.get (q.val x) n.val = Residue.read Y' (u n) x := by
  let φ (x : Point G) (i) := (Residue.read Y' (u (N.read V i)) x).v
  have h (x) : InternalFn V (φ x) :=
    fun i => (Residue.readD (d (DN.read i)) (DG.const _ _)).val
  let p (x : Point G) : Point C₁.H :=
    ⟨vec V V.omega (φ x),(C₁.carrier _).mpr (vector (h x) (fun _ _ => Point.mem _))⟩
  have e (n : V.N) (x) : C₁.get (p x) n.val = Residue.read Y' (u n) x := by
    apply Point.ext
    rw [Cube.get,point_v (C₁.map _) n.nat,ev_map (C₁.map _) n.nat]
    change V.app (vec V V.omega (φ x)) n.val = _
    rw [Interval.value (h x) n.nat];simp only [φ,N.read_val]
  refine ⟨⟨p,?_,?_⟩,e⟩
  · intro _ _ x a
    exact vectorsDF (φ:=fun t => φ (x t)) (fun _ => h _)
      (Residue.readD (d (DN.read (DF.here _))) a.up.up).val
  intro x y
  apply C₁.ext
  intro i b
  let n : V.N := ⟨i,b⟩
  change C₁.get _ n.val = C₁.get _ n.val
  rw [C₁.times n.nat,e,e,e,l n x y]

def labels (V : ZFCModel.{0}) (s c : V.obj) (i : V.N) := take V c i (V.ev s i.val)

theorem labelsD {i : 𝒳 → V.N} (a : DN 𝒞 i) :
    DF 𝒞 (fun t => labels V s c (i t)) :=
  takeD a ((DF.const _ s).ev a)

theorem paired (C₁ : Cube Y' V.omega) (h : Run D₁ F₁ w' s c) :
    ∃ (q : Arrow G C₁.H) (r : Arrow H C₁.H), ∀ n : V.N, ∀ x y,
      eval D (V.ev s n.next.val) x y = eval D (V.ev s n.val) x y *
        ((F₁.val (D₁.val n)).val (C₁.get (q.val x) n.val) (C₁.get (r.val y) n.val))⁻¹ := by
  obtain ⟨q,b⟩ := label C₁ (G:=G) (u:=fun i => π₀ V (labels V s c i))
    (fun a => fieldDF _ false (labelsD a)) (fun n => (h.2 n).2.1.1)
  obtain ⟨r,d⟩ := label C₁ (G:=H) (u:=fun i => π₁ V (labels V s c i))
    (fun a => fieldDF _ true (labelsD a)) (fun n => (h.2 n).2.1.2.1)
  exact ⟨q,r,fun n x y => by rw [b,d];exact (h.2 n).2.2 x y⟩
end TorsionPairs
end Interval
end IU1636.Relative
