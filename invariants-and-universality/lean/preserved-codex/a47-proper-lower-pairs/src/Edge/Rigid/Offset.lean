import Edge.Rigid.ExactRead
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

open Directed.Design
open RR.Internal.Reading
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic)
variable {X Y E O L : Real M} {α : Fn M}
variable {x₀ y₀ z₀ : Γ → Real M}
set_option maxHeartbeats 300000

def invAt (q x : N M) := minim (fun z => z < q ∧ cyc q x z = 0)

theorem invAtD (q : N M) (x : Num A p) : Num A (fun t => invAt q (p t)) := by
  let z := Num.norm (V.last A)
  exact minD (P:=fun t y => y < q ∧ cyc q (p t) y = 0)
    ((z.lt (Num.const _)).and ((cycD q x.up z).eq (Num.const _)))

theorem invAt_spec (a : x < q) : invAt q x < q ∧ cyc q x (invAt q x) = 0 :=
  (min_spec (P:=fun z => z < q ∧ cyc q x z = 0)
    (fun z => (z.lt (Num.const _)).and ((cycD q (Num.const x) z).eq (Num.const _)))
    (rotate a (llt (zle _) a))).1

theorem invAt_inj (a : x < q) (b : y < q) (e : invAt q x = invAt q y) : x = y := by
  apply cyc_cancel (invAt_spec a).1 a b
  rw [cyc_comm, (invAt_spec a).2,e,cyc_comm,(invAt_spec b).2]

theorem cyc_diff (a : x < q) (b : y < q) (c : z < q)
    (h : plus y z = x ∨ plus y z = plus x q) : cyc q (invAt q z) x = y := by
  have t : cyc q y z = x := by
    unfold cyc
    rcases h with e|e
    · rw [e,ite_eq_left a]
    rw [e,ite_eq_right (nlt (leQ _ _)),comm x q,cut_plus]
  rw [cyc_comm,←t,cyc_assoc b c (invAt_spec c).1,(invAt_spec c).2,cyc_zero b]

namespace Task
variable {T : Task M} {U₀ V₀ : Real M}

theorem on_good (l : s ≤ m) (d : accommodates (letters M) m s) (b : NonDyadic R)
    (h : T.scopedAt r s R Z Y U₀ V₀) (g : i < r) :
    cyc T.prime (invAt T.prime (T.value .label r s m (rankAt m R) i))
      (T.value .left r s m (rankAt m Z) i) =
      T.value .right r s m (T.key .right m R Z) i := by
  obtain ⟨u,v,w,a,c,z,f,h₁,h₂,x⟩ := h.1.2.2.2.2 i
  have α := exact_read .label l d b h h₂ g z
  have β := exact_read .left l d b h f g a
  change T.value .label r s m (rankAt m R) i = _ at α
  change T.value .left r s m (rankAt m Z) i = _ at β
  rw [α,β,exact_read .right l d b h h₁ g c]
  exact cyc_diff a c z x

end Task
end Edge.Rigid
