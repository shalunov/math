import ClosurePairs1636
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
namespace Closure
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
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
open Heisenberg (Twist null col both row)
open Summands (compose)
variable {X' Y' A' B' : GroupCode V} {R : Presentation V D.carrier}
variable {P₄ : Presentation V X'.carrier} {P₅ : Presentation V Y'.carrier}
variable {T : Twist (null G H)} {P₆ : Presentation V T.H.carrier}

open OneCircle (Image diff)

theorem move {t : Bilinear G H D} (p : Supplies P₄ P₁) (q : Supplies P₄ P₂)
    (b : t.Borel P₁ P₂ R) :
    ∃ w : Bilinear X' X' D, w.Borel P₄ P₄ R ∧
      ∀ (X Y : GroupCode V) (z : Bilinear X Y D), Image z t → Image z w := by
  obtain ⟨f,i,a,k⟩ := p
  obtain ⟨g,j,c,l⟩ := q
  refine ⟨Truncation.pull t f g,fun h x y => b h (a h x) (c h y),?_⟩
  rintro X Y z ⟨u,v,e⟩
  refine ⟨compose u i,compose v j,fun x y => ?_⟩
  simp only [Truncation.pull,Summands.compose,k,l,e]

theorem blend (s : Split P₁) (d : Abelian D) (l : Law R)
    {a b : Bilinear G G D} (h : a.Borel P₁ P₁ R) (k : b.Borel P₁ P₁ R) :
    ∃ w : Bilinear G G D, w.Borel P₁ P₁ R ∧
      ∀ (X Y : GroupCode V) (t z : Bilinear X Y D),
      Image z a → Image (diff d t z) b → Image t w := by
  let u := Truncation.pull a s.left s.left
  let v := Truncation.pull b s.right s.right
  let t : Bilinear G G D := {
    val x y := u.val x y * v.val x y
    df x y := (u.df x y).mul (v.df x y)
    left := by
      let _ : CommGroup (Point D) := { (inferInstance : Group (Point D)) with mul_comm := d }
      intro x y z
      rw [u.left,v.left]
      ac_rfl
    right := by
      let _ : CommGroup (Point D) := { (inferInstance : Group (Point D)) with mul_comm := d }
      intro x y z
      rw [u.right,v.right]
      ac_rfl }
  refine ⟨t,fun r i j => l.mul r (h r (s.first r i) (s.first r j))
    (k r (s.second r i) (s.second r j)),?_⟩
  rintro X Y w z ⟨f,q,p⟩ ⟨i,j,o⟩
  obtain ⟨x,m⟩ := s.merge X f i
  obtain ⟨y,n⟩ := s.merge Y q j
  refine ⟨x,y,fun α β => ?_⟩
  have c := o α β
  change b.val _ _ = w.val α β * (z.val α β)⁻¹ at c
  simp only [t,u,v,Truncation.pull,(m α).1,(m α).2,(n β).1,(n β).2,p,c]
  rw [d,mul_assoc,inv_mul_cancel,mul_one]

end Closure
end Interval
end IU1636.Relative
