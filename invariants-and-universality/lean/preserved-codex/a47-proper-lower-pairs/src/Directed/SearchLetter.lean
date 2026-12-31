import Directed.CyclicTable
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

namespace Letter
open PrimeRow
variable {u₀ p₀ q₀ h₀ a₀ b₀ c₀ d₀ : N M}

def Find (bound : Fn M) (P : N M → N M → Prop) (i j : N M) :=
  ¬ ((∃ k, k < bound i ∧ P i k) ∧ ¬(j < bound i ∧ P i j))

def seek (bound : Fn M) (P : N M → N M → Prop) (i : N M) :=
  minim (Find bound P i)

variable {bound : Fn M} {E : N M → N M → Prop}

theorem find_check (h : Computes o bound) (p : Check o (fun i => E (lo i) (hi i))) :
    Check o (fun i => Find bound E (lo i) (hi i)) :=
  (((checkSome (T:=E) p h).pre ident.left).both
    ((Check.lt ident.right (h.ap ident.left)).both p).neg).neg

theorem seek_min (h : Computes o bound) (p : Check o (fun i => E (lo i) (hi i))) (i : N M) :
    Machine.Smallest (Find bound E i) (seek bound E i) := by
  apply min_spec (testRow (T:=Find bound E) (find_check h p) i)
  by_cases e : ∃ k, k < bound i ∧ E i k
  · obtain ⟨k,t⟩ := e
    exact ⟨k,fun v => v.2 t⟩
  exact ⟨0,fun v => e v.1⟩

theorem seekPC (h : Computes o bound) (p : Check o (fun i => E (lo i) (hi i))) :
    Computes o (seek bound E) := by
  apply Computes.search (find_check (E:=E) h p)
  intro i
  simp only [lo_cp,hi_cp,ne_eq,zero_test]
  exact seek_min (E:=E) h p i

theorem seek_found (h : Computes o bound) (p : Check o (fun i => E (lo i) (hi i)))
    (v : j < bound i) (t : E i j) : seek bound E i < bound i ∧ E i (seek bound E i) :=
  not_not.mp fun a => (seek_min (E:=E) h p i).1 ⟨⟨j,v,t⟩,a⟩

/-- A bounded search for the unknown letter, including a default outside
the image. -/
def solve (size mul : Fn M) :=
  seek (fun i => size (lo i)) (fun i j => mul
    (cp (lo i) (cp (lo (hi i)) (cp (lo (hi (hi i))) j))) = hi (hi (hi i)))

theorem solvePC (h : Effective a) (v : Effective b) : Effective (solve a b) :=
  fun o => seekPC ((h o).ap ident.left) (Check.eq
    ((v o).ap (ident.left.left.pair
      (ident.left.right.left.pair (ident.left.right.right.left.pair ident.right))))
    ident.left.right.right.right)

def atRow (mul : Fn M) (i k x y : N M) := mul (cp i (cp k (cp x y)))

theorem solve_ok (h : Effective a) (v : Effective b) (p : Latin (a i) (atRow b i k))
    (x : j < a i) (y : l < a i) :
    atRow (solve a b) i k j (atRow b i k j l) = l := by
  let z := cp i (cp k (cp j (atRow b i k j l)))
  let E := fun i j => b (cp (lo i) (cp (lo (hi i)) (cp (lo (hi (hi i))) j))) = hi (hi (hi i))
  have g := seek_found (E:=E) (bound:=fun i => a (lo i)) (i:=z) (j:=l)
    ((h (Null M)).ap ident.left) (Check.eq
      ((v _).ap (ident.left.left.pair
        (ident.left.right.left.pair (ident.left.right.right.left.pair ident.right))))
      ident.left.right.right.right) (by simpa only [z,lo_cp]) (by simp only [E,z,lo_cp,hi_cp,atRow])
  change solve a b z < a (lo z) ∧ E z (solve a b z) at g
  simp only [E,z,lo_cp,hi_cp] at g
  exact (p.cancel x g.1 x y (.inl rfl) g.2).2

end Letter

end Product

end Directed
