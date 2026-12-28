import IntegralFormsReduction1636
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
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}

def multiples (G : GroupCode V) (n : V.N) (x : Point G) := ∃ y, power y n = x

theorem normal (g : Abelian G) (n : V.N) : Normal (multiples G n) := by
  refine ⟨⟨?_,⟨1,Exponents.unit n⟩,?_,?_⟩,?_⟩
  · intro _ _ _ h
    apply IU16410.DP.exG
    exact IU16410.DP.eqG (internal_power (DG.read (DF.here _)) (DN.const _ _)) h.up
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,prod (g x y) n⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,Exponents.inv x n⟩
  intro x y h
  rw [g x y,mul_inv_cancel_right]
  exact h

theorem quotient (g : Abelian G) (n : V.N) :
    ∃ (Q : GroupCode V) (_ : Cosets.Quot (multiples G n) Q),
      Abelian Q ∧ V.AtMost Q.carrier G.carrier ∧ Exponent Q n := by
  obtain ⟨Q,t,⟨q⟩⟩ := (normal g n).quotient
  refine ⟨Q,q,?_,t,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := q.onto x
    obtain ⟨y,rfl⟩ := q.onto y
    rw [←q.times,←q.times,g]
  intro x
  obtain ⟨x,rfl⟩ := q.onto x
  rw [←q.toArrow.pow,q.kernel]
  exact ⟨x,rfl⟩

theorem factor (q : Cosets.Quot (multiples G n') T') (r : Arrow G D)
    (h : ∀ x, power (r.val x) n' = 1) (x y) (e : q.val x = q.val y) :
    r.val x = r.val y := by
  obtain ⟨z,t⟩ := (q.eq_iff _ _).mp e
  apply mul_inv_eq_one.mp
  rw [←r.inverse,←r.times,←t,r.pow,h]

def left (w : Bilinear G H D) (y : Point H) : Arrow G D :=
  ⟨fun x => w.val x y,fun d => w.df d (DG.const _ _),fun _ _ => w.left _ _ _⟩
def right (w : Bilinear G H D) (x : Point G) : Arrow H D :=
  ⟨w.val x,fun d => w.df (DG.const _ _) d,w.right _⟩

theorem descend (q : Cosets.Quot (multiples G n') T') (r : Cosets.Quot (multiples H n') W')
    (w : Bilinear G H D) (h : ∀ x y, power (w.val x y) n' = 1) :
    ∃ v : Bilinear T' W' D, ∀ x y, v.val (q.val x) (r.val y) = w.val x y := by
  let F x y := w.val (q.sectionAt x) (r.sectionAt y)
  have t (x y) : F (q.val x) (r.val y) = w.val x y :=
    (factor q (left w _) (fun _ => h _ _) _ _ (q.back (q.val x))).trans
      (factor r (right w x) (h x) _ _ (r.back (r.val y)))
  refine ⟨⟨F,fun a b => w.df (q.lift_df a) (r.lift_df b),?_,?_⟩,t⟩
  · intro x y z
    obtain ⟨x,rfl⟩ := q.onto x
    obtain ⟨y,rfl⟩ := q.onto y
    obtain ⟨z,rfl⟩ := r.onto z
    rw [←q.times,t,t,t,w.left]
  intro x y z
  obtain ⟨x,rfl⟩ := q.onto x
  obtain ⟨y,rfl⟩ := r.onto y
  obtain ⟨z,rfl⟩ := r.onto z
  rw [←r.times,t,t,t,w.right]

end Residue
end Interval
end IU1636.Relative
