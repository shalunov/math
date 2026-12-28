import ResidueSelect1636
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
variable {w : Bilinear G G D} {V₁ V₂ : GroupCode V} {W : Bilinear V₁ V₂ E'.H}

def Complete (w : Bilinear G G D) :=
  ∀ H K : GroupCode V, Abelian H → Abelian K →
    V.AtMost H.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
    ∀ v : Bilinear H K D, ∃ (p : Arrow H G) (q : Arrow K G),
      (∀ x, p.val x = 1 ↔ Residual H x) ∧ (∀ y, q.val y = 1 ↔ Residual K y) ∧
      ∀ x y, w.val (p.val x) (q.val y) = v.val x y

theorem complete (B : Box G) (E : Box D) (r : Represents w) :
    Complete (tensor B E w) := by
  intro H K a b l m W
  obtain ⟨f,t⟩ := codes E W r a b l m
  obtain ⟨p,h,j⟩ := assemble (H:=H) B
    (α:=fun i => π₀ V (V.ev f i)) (fun i => fieldDF _ false ((DF.const _ _).ev i))
    (fun _ u => (t _ u).1)
  obtain ⟨q,k,o⟩ := assemble (H:=K) B
    (α:=fun i => π₁ V (V.ev f i)) (fun i => fieldDF _ true ((DF.const _ _).ev i))
    (fun _ u => (t _ u).2.1)
  refine ⟨p,q,h,k,fun x y => E.ext ?_⟩
  intro n
  change E.get (action B E w _ _) _ = _
  rw [act _ _ _ _ _ n.nat,j _ _ n.nat,o _ _ n.nat]
  exact (t _ n.nat).2.2 _ _

theorem Box.separated (B : Box G) : Separated B.H := by
  intro x h
  apply B.ext
  intro i
  obtain ⟨z,t⟩ := h i.next (N.pos (N.next_ne _))
  let q : Arrow B.H G := ⟨fun u => B.get u i.val,fun u => B.df u (DF.const _ _),
    fun _ _ => B.times _ _ i.nat⟩
  rw [←t,B.one i.nat]
  exact (q.pow _ _).trans (B.kills z i)

theorem injective (q : Arrow H G) (a : Separated H) (h : ∀ x, q.val x = 1 ↔ Residual H x) :
    Function.Injective q.val := by
  intro x y e
  apply mul_inv_eq_one.mp
  apply a
  rw [←h,q.times,q.inverse,e,mul_inv_cancel]

theorem factors (r : Complete w) (a : Abelian V₁) (b : Abelian V₂)
    (l : V.AtMost V₁.carrier (V.power V.omega)) (m : V.AtMost V₂.carrier (V.power V.omega))
    (i : Separated V₁) (j : Separated V₂) (v : Bilinear V₁ V₂ D) : Palette.Factors v w := by
  obtain ⟨p,q,h,k,e⟩ := r _ _ a b l m v
  exact ⟨p,q,injective p i h,injective q j k,e⟩

end Residue
end Interval
end IU1636.Relative
