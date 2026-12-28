import HeisenbergDescent1636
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

variable {A : Twist (null H H)} {w' : Bilinear H H D}

structure Image (B : Twist (entry A w')) (G : GroupCode V) where
  q : Arrow G B.H
  inj : Function.Injective q.val
  axes : ∀ n, Derived G n → ∀ x, ∃ u v, q.val x = B.pair u v ∧ power u n = 1

theorem embedding (a : Abelian D) (v : Divisible D) (d : Receives D)
    (c : V.AtMost V.omegaTwo (V.power V.omega)) (p : Summands.Universal w')
    (B : Twist (entry A w')) (cl : Two G)
    (z : V.AtMost G.carrier V.omegaTwo) (l : 0 < n') (r : Derived G n') :
    Nonempty (Image B G) := by
  have s := central_of_class_two cl
  obtain ⟨H₁,h,⟨q⟩⟩ := s.normal.quotient
  obtain ⟨j,t⟩ := s.embed z d
  obtain ⟨b,e,o⟩ := descended cl q j
  have g := q.swap s.small
  have u := exponent_quotient cl r q
  obtain ⟨I,i⟩ := bounded_group g l u
  have k := IU16410.ZFCModel.trans h z
  obtain ⟨w,wx⟩ := alternate g a i k b e
  have m := IU16410.ZFCModel.trans k c
  obtain ⟨f,y,fi,_,eq⟩ := p _ _ g g ⟨_,l,u⟩ ⟨_,l,u⟩ m m w
  let α := both A f y
  let β := Summands.compose q.toArrow α
  have ker (x) : β.val x = 1 ↔ center G x := by
    rw [←q.kernel]
    change α.val (q.val x) = 1 ↔ _
    rw [←α.one,(both_inj A f y fi).eq_iff]
  have mat (x y) : (entry A w').val (β.val x) (β.val y) *
      ((entry A w').val (β.val y) (β.val x))⁻¹ = j.val ⁅x,y⁆ := by
    simp only [β,α,Summands.compose,both,entry_eq,eq]
    exact (wx _ _).trans (o x y)
  obtain ⟨f',i',_,e'⟩ := lift a v s t B β ker mat
  refine ⟨⟨f',i',?_⟩⟩
  intro n h x
  obtain ⟨z,r⟩ := e' x
  refine ⟨_,_,r,?_⟩
  change power (α.val (q.val x)) n = _
  rw [←α.pow,exponent_quotient cl h q,α.one]

end Heisenberg
end Interval
end IU1636.Relative
