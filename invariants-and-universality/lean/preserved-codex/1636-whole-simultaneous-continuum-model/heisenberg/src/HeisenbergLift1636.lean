import HeisenbergExtension1636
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

theorem correct (a : Abelian D) (v : Divisible D) (s : Central K') (m : Matched b' c') :
    Nonempty (Correction b' c') := by
  obtain ⟨A⟩ := twist b' a
  obtain ⟨p,u,t⟩ := A.split a v s m
  let z (x : Point G) := (p.val (A.pair x 1))⁻¹
  have e (x y) : z x = y ↔ p.val (A.pair x y) = 1 := by
    have h := p.times (A.pair x 1) (A.pair 1 y)
    rw [A.product,Heisenberg.unit,mul_one,one_mul,mul_one,u] at h
    rw [h]
    exact ⟨fun w => by rw [←w]; exact mul_inv_cancel _,
      fun r => mul_left_cancel ((mul_inv_cancel _).trans r.symm)⟩
  have l (x) : p.val (A.pair x (z x)) = 1 := (e _ _).mp rfl
  refine ⟨⟨z,fun h => (p.df (A.pairD h (DG.const _ _))).inv,fun x b => (e _ _).mpr (t x b),?_⟩⟩
  intro x y
  apply (e _ _).mpr
  rw [←A.product,p.times,l,l,one_mul]

def pull (q : Arrow G H) (b : Bilinear H H D) : Bilinear G G D where
  val x y := b.val (q.val x) (q.val y)
  df x y := b.df (q.df x) (q.df y)
  left := fun _ _ _ => by rw [q.times,b.left]
  right := fun _ _ _ => by rw [q.times,b.right]

theorem lift (a : Abelian D) (v : Divisible D) (s : Central K') (j : Faithful c')
    {b : Bilinear H H D} (A : Twist b) (q : Arrow G H) (k : ∀ x, q.val x = 1 ↔ K' x)
    (h : ∀ x y, b.val (q.val x) (q.val y) * (b.val (q.val y) (q.val x))⁻¹ = c'.val ⁅x,y⁆) :
    ∃ f : Arrow G A.H, Function.Injective f.val ∧
      (∀ x, K' x → f.val x = A.pair 1 (c'.val x)) ∧
      ∀ x, ∃ z, f.val x = A.pair (q.val x) z := by
  have t : Matched (pull q b) c' := by
    refine ⟨fun x u y => ?_,h⟩
    change b.val (q.val x) _ = 1 ∧ b.val _ (q.val x) = 1
    rw [(k _).mpr u]
    exact ⟨zero _ _,Heisenberg.unit _ _⟩
  obtain ⟨z⟩ := correct a v s t
  let f : Arrow G A.H := ⟨fun x => A.pair (q.val x) (z.val x),fun d => A.pairD (q.df d) (z.df d),
    fun x y => by rw [q.times,z.times,A.product];rfl⟩
  have e (x) (u : K' x) : f.val x = A.pair 1 (c'.val x) := by
    change A.pair (q.val x) (z.val x) = _
    rw [(k _).mpr u,z.on_center x u]
  have n (x) (m : f.val x = 1) : x = 1 := by
    rw [←A.identity] at m
    obtain ⟨i,r⟩ := A.same.mp m
    have l := (k _).mp i
    exact j x 1 l s.sub.one ((z.on_center _ l).symm.trans (r.trans (Profiles.unit c' s.sub).symm))
  refine ⟨f,?_,e,fun x => ⟨_,rfl⟩⟩
  intro x y m
  exact mul_inv_eq_one.mp (n (x*y⁻¹) (by rw [f.times,f.inverse,m,mul_inv_cancel]))

end Heisenberg
end Interval
end IU1636.Relative
