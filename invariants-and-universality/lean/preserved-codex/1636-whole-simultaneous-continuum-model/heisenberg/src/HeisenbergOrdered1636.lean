import HeisenbergAxes1636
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
namespace Heisenberg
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
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {A' : Twist b'} {K' : Point G → Prop} {c' : Character K' D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}

def before (f : V.obj) (x y : Point G) := V.mem (V.ev f x.v) (V.ev f y.v)

theorem order (h : V.AtMost G.carrier V.omegaTwo) :
    ∃ f, ∀ x y : Point G, x = y ∨ (before f x y ∧ ¬before f y x) ∨
      (before f y x ∧ ¬before f x y) := by
  obtain ⟨f,m,j⟩ := h
  have e (x y : Point G) (u : before f x y) (v : before f y x) : False :=
    IU16410.not_self V _ ((inf_two V).1.1.2.1 _ (ev_mem m x.mem) _ v _ u)
  refine ⟨f,fun x y => ?_⟩
  rcases (inf_two V).1.1.2.2 _ _ (ev_mem m x.mem) (ev_mem m y.mem) with h|h|h
  · exact .inl (Point.ext (ev_inj m j x.mem y.mem h))
  · exact .inr (.inl ⟨h,e x y h⟩)
  exact .inr (.inr ⟨h,e y x h⟩)

def slice (b : Bilinear G G D) (f : V.obj) (x y : Point G) :=
  if before f x y then b.val x y else 1

theorem sliceD {u v : 𝒳 → Point G} (a : DG 𝒞 u) (d : DG 𝒞 v) :
    DG 𝒞 (fun t => slice b' f (u t) (v t)) := by
  change DF 𝒞 (fun t => (slice b' f (u t) (v t)).v)
  simp only [slice,apply_ite Point.v]
  exact branch (DP.mem ((DF.const _ _).ev a.up.val) ((DF.const _ _).ev d.up.val))
    (b'.df a d).val (DF.const _ _)

theorem sliced (b : Bilinear G G D) (f : V.obj) (x y : Point G) (i : V.N) :
    (power x i = 1 ∨ power y i = 1) → power (slice b f x y) i = 1 := by
  intro h
  unfold slice
  split
  · rcases h with h|h
    · let q : Arrow G D := ⟨fun z => b.val z y,fun a => b.df a (DG.const _ _),fun _ _ => b.left _ _ _⟩
      exact (q.pow x i).symm.trans ((congrArg q.val h).trans q.one)
    let q : Arrow G D := ⟨b.val x,fun a => b.df (DG.const _ _) a,b.right _⟩
    exact (q.pow y i).symm.trans ((congrArg q.val h).trans q.one)
  exact Exponents.unit _

end Heisenberg
end Interval
end IU1636.Relative
