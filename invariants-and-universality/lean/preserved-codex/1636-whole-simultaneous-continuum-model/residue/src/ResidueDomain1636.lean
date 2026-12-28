import ResidueBox1636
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
namespace Residue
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
variable {B' : Box G} {E' : Box D} {R : Presentation V D.carrier}

namespace Box
variable (B' : Box G) (P₁ : Presentation V G.carrier)
abbrev product := P₁.array (V.refl_bound V.omega) B'.C.carrier

theorem entry (a : Family V Z A) (h : (B'.product P₁).Plot Z A α) (b : V.mem i V.omega) :
    Sample P₁ Z A (fun t => Point.read G (V.ev (α t) i)) :=
  Law.read (P₁.project _ _ a h b)

variable {P₁ : Presentation V G.carrier}

def valid (_ : Box G) (x : V.obj) :=
  ∀ i, V.mem i V.omega → power (Point.read G (V.ev x i)) (N.read V i).next = 1

theorem valid_iff (a : V.mem x B'.C.H.carrier) :
    V.mem x B'.H.carrier ↔ B'.valid x := by
  rw [show V.mem x B'.H.carrier ↔ Bound B'.C ⟨_,a⟩ from B'.r.image ⟨_,a⟩]
  constructor
  · intro h i u
    let j : V.N := ⟨i,u⟩
    change power (Point.read G (V.ev x j.val)) (N.read V j.val).next = 1
    rw [N.read_val]
    exact h j
  intro h n
  have q := h _ n.nat
  rw [N.read_val] at q
  exact q

theorem domain (l : Law P₁) : acceptable (B'.product P₁) B'.H.carrier := by
  refine ⟨B'.r.sub,?_⟩
  intro Z A α a h
  have e : Event V Z A (fun t => B'.valid (α t)) := by
    apply a.every (V.refl_bound _)
    · exact fun i t => IU16410.DP.eqG
        (internal_power (DG.read ((h.1 t).ev i)) (DN.read i).next) (DG.const _ _)
    exact fun _ u => power_test l a (B'.entry _ a h u) _
  exact e.congr fun _ u => (B'.valid_iff (h.2.1 _ u)).symm

def chart (l : Law P₁) := Charts.restrict (B'.product P₁) (B'.domain l) B'.H.unit_mem

theorem read (l : Law P₁) {x : V.obj → Point B'.H} (a : Family V Z A)
    (b : Sample (B'.chart l) Z A x) (u : V.mem i V.omega) :
    Sample P₁ Z A (fun t => B'.get (x t) i) := by
  have h : (B'.product P₁).Plot Z A (fun t => (x t).v) :=
    ⟨b.1,fun _ _ => B'.r.sub _ (Point.mem _),b.2.2⟩
  exact plot_congr _ (P₁.project _ _ a h u) (fun t => (B'.df (b.dg t) (DF.const _ i)).val)
    (fun _ _ => (B'.value _ u).symm)

theorem write (l : Law P₁) {x : V.obj → Point B'.H}
    (d : InternalFn V (fun t => (x t).v))
    (p : ∀ i, V.mem i V.omega → Sample P₁ Z A (fun t => B'.get (x t) i)) :
    Sample (B'.chart l) Z A x := by
  have e : (B'.product P₁).Plot Z A (fun t => (x t).v) := by
    apply P₁.assemble _ _ d (fun _ _ => B'.map _)
    intro i h
    exact plot_congr _ (p _ h) (fun t => (d t).ev (DF.const _ _)) (fun _ _ => B'.value _ h)
  exact ⟨d,fun _ _ => Point.mem _,e.2.2⟩
end Box

end Residue
end Interval
end IU1636.Relative
