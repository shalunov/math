import GuestRelative1636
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
namespace Character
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
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}
open Rational (Dual)
open BorelFunctions (idArrow)
variable {R₁ : Rational.Line V}
variable {M : Dual T' D} {N : Dual H D} {B : Sparse.Sum C.G (Tag V)} {Y' : Dual C.G B.H}
variable {PB : Presentation V B.H.carrier} {PY : Presentation V Y'.H.carrier}

structure Triple (G H T D : GroupCode V) where
  val : Point G → Point H → Point T → Point D
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G} {y : 𝒳 → Point H} {z : 𝒳 → Point T},
    DG 𝒞 x → DG 𝒞 y → DG 𝒞 z → DG 𝒞 (fun u => val (x u) (y u) (z u))
  first : ∀ i j k l, val (i*j) k l = val i k l * val j k l
  mid : ∀ i j k l, val i (j*k) l = val i j l * val i k l
  last : ∀ i j k l, val i j (k*l) = val i j k * val i j l

theorem curry (L : Dual T' D) (w : Triple G H T' D) :
    ∃ v : Bilinear G H L.H, ∀ x y z, L.eval.val (v.val x y) z = w.val x y z := by
  let P (i : V.obj) (t : Point L.H) := ∀ z,
    L.eval.val t z = w.val (Heisenberg.left G i) (Heisenberg.right H i) z
  obtain ⟨f,_,h⟩ := Guest.family (cross V G.carrier H.carrier) (P:=P) (by
    intro _ _ _ _ i t
    apply IU16410.DP.allG
    exact IU16410.DP.eqG (L.eval.df t.up (DG.read (DF.here _)))
      (w.df (leftD i.up) (rightD i.up) (DG.read (DF.here _))))
    (fun i _ => L.chars ⟨w.val (Heisenberg.left G i) (Heisenberg.right H i),
      fun z => w.df (DG.const _ _) (DG.const _ _) z,w.last _ _⟩)
  let t := TorsionPairs.eval (G:=G) (H:=H) L.H f
  have e (x y z) : L.eval.val (t x y) z = w.val x y z := by
    have k := h _ (pair_mem x.mem y.mem) z
    rw [Heisenberg.left,Heisenberg.right,π₀_pair,π₁_pair,Point.read_v,Point.read_v] at k
    exact k
  refine ⟨⟨t,fun x y => TorsionPairs.evalD (DF.const _ _) x y,?_,?_⟩,e⟩
  · intro x y z
    apply L.ext
    intro a
    rw [L.eval.left,e,e,e,w.first]
  intro x y z
  apply L.ext
  intro a
  rw [L.eval.left,e,e,e,w.mid]

def exchange (L : Dual T' D) (w : Bilinear G H L.H) : Triple T' G H D where
  val t x y := L.eval.val (w.val x y) t
  df t x y := L.eval.df (w.df x y) t
  first _ _ _ _ := L.eval.right _ _ _
  mid _ _ _ _ := by rw [w.left,L.eval.left]
  last _ _ _ _ := by rw [w.right,L.eval.left]

def nested (L : Dual T' G) (w : Bilinear G H D) : Triple L.H H T' D where
  val x y t := w.val (L.eval.val x t) y
  df x y t := w.df (L.eval.df x t) y
  first _ _ _ _ := by rw [L.eval.left,w.left]
  mid _ _ _ _ := w.right _ _ _
  last _ _ _ _ := by rw [L.eval.right,w.left]
end Character
end Interval
end IU1636.Relative
