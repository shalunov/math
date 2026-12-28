import HeisenbergLift1636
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

theorem same_chart (h : Y = X) (P : Presentation V X) :
    ∃ Q : Presentation V Y, ∀ {Z A} {u : V.obj → V.obj}, Q.Plot Z A u ↔ P.Plot Z A u := by
  subst Y
  exact ⟨P,fun {_ _ _} => Iff.rfl⟩

variable {R₁ : Presentation V D.carrier}

theorem chart (A' : Twist b') (l : Law P₁) (k : Law R₁) (b : b'.Borel P₁ P₁ R₁) :
    ∃ Q : Presentation V A'.H.carrier, Law Q ∧
      ∀ {Z A} {u : V.obj → V.obj}, Q.Plot Z A u ↔ (Charts.pair P₁ R₁).Plot Z A u := by
  obtain ⟨Q,e⟩ := same_chart A'.carrier (Charts.pair P₁ R₁)
  refine ⟨Q,⟨?_,?_⟩,e⟩
  · intro Z A u v a h i
    have x := Law.read (Charts.fst P₁ R₁ a (e.mp h))
    have y := Law.read (Charts.fst P₁ R₁ a (e.mp i))
    have z := Law.read (Charts.snd P₁ R₁ a (e.mp h))
    have w := Law.read (Charts.snd P₁ R₁ a (e.mp i))
    have r := Charts.ordered P₁ R₁ a (l.mul a x y) (k.mul a (k.mul a z w) (b a x y))
    exact e.mpr (plot_congr _ r (fun d => ((h.dg d).mul (i.dg d)).val)
      (fun _ _ => (A'.times _ _).symm))
  intro Z A u a h
  have x := Law.read (Charts.fst P₁ R₁ a (e.mp h))
  have z := Law.read (Charts.snd P₁ R₁ a (e.mp h))
  have r := Charts.ordered P₁ R₁ a (l.inv a x) (k.mul a (k.inv a z) (b a x x))
  exact e.mpr (plot_congr _ r (fun d => (h.dg d).inv.val) (fun _ _ => (A'.inv _).symm))

def null (G D : GroupCode V) : Bilinear G G D where
  val _ _ := 1
  df _ _ := DG.const _ _
  left _ _ _ := (one_mul _).symm
  right _ _ _ := (one_mul _).symm

theorem null_borel (P : Presentation V G.carrier) (Q : Presentation V D.carrier) :
    (null G D).Borel P P Q := fun a _ _ => Q.const a D.unit_mem

theorem swap (A : Twist (null G D)) (a : Abelian G) (d : Abelian D) : Abelian A.H := by
  intro x y
  obtain ⟨x,u,rfl⟩ := A.decompose x
  obtain ⟨y,v,rfl⟩ := A.decompose y
  rw [A.product,A.product,a x y,d u v]
  rfl

end Heisenberg
end Interval
end IU1636.Relative
