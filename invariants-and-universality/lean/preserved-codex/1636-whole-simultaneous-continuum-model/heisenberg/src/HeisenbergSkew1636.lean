import HeisenbergTriangle1636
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

def skew (d : Abelian D) (w : Bilinear G G D) : Bilinear G G D := by
  letI : CommGroup (Point D) := { (inferInstance : Group (Point D)) with mul_comm := d }
  refine ⟨fun x y => w.val x y * (w.val y x)⁻¹,
    fun x y => (w.df x y).mul (w.df y x).inv,?_,?_⟩
  all_goals
    intro x y z
    rw [w.left,w.right,mul_inv_rev]
    ac_rfl

theorem same (s : Basis (whole G) I) (q r : Arrow G D)
    (h : ∀ x, part G I x → q.val x = r.val x) (x : Point G) : q.val x = r.val x := by
  have u : Cyclic.Group (fun x => q.val x = r.val x) := by
    refine ⟨fun d => IU16410.DP.eqG (q.df d) (r.df d),q.one.trans r.one.symm,?_,?_⟩
    · intro x y i j
      rw [q.times,r.times,i,j]
    intro x i
    rw [q.inverse,r.inverse,i]
  exact hull_le u h x (s.2.2.2 _ True.intro)

theorem extend (s : Basis (whole G) I) (v w : Bilinear G G D)
    (e : ∀ x y, part G I x → part G I y → v.val x y = w.val x y)
    (x y : Point G) : v.val x y = w.val x y := by
  let a (t : Bilinear G G D) : Arrow G D :=
    ⟨fun z => t.val z y,fun h => t.df h (DG.const _ _),fun _ _ => t.left _ _ _⟩
  apply same s (a v) (a w) _ x
  intro i h
  let b (t : Bilinear G G D) : Arrow G D :=
    ⟨t.val i,fun g => t.df (DG.const _ _) g,t.right _⟩
  exact same s (b v) (b w) (fun _ g => e _ _ h g) y

theorem alternate (a : Abelian G) (d : Abelian D) (s : Basis (whole G) I)
    (h : V.AtMost G.carrier V.omegaTwo) (b : Bilinear G G D) (e : ∀ x, b.val x x = 1) :
    ∃ w : Bilinear G G D, ∀ x y, w.val x y * (w.val y x)⁻¹ = b.val x y := by
  obtain ⟨f,t⟩ := order h
  obtain ⟨w,l⟩ := triangular a d s b f
  refine ⟨w,extend s (skew d w) b ?_⟩
  intro x y u v
  change w.val x y * (w.val y x)⁻¹ = _
  rw [l _ _ u v,l _ _ v u]
  unfold slice
  rcases t x y with rfl|⟨p,q⟩|⟨p,q⟩
  · rw [mul_inv_cancel,e]
  · rw [ite_eq_left p,ite_eq_right q,inv_one,mul_one]
  rw [ite_eq_right q,ite_eq_left p,one_mul]
  have r := e (x*y)
  rw [b.left,b.right,b.right,e,e,one_mul,mul_one] at r
  exact mul_right_cancel ((inv_mul_cancel _).trans r.symm)

end Heisenberg
end Interval
end IU1636.Relative
