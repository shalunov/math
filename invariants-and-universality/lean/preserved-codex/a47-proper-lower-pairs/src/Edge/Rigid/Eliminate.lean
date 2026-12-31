import Edge.Rigid.Diffuse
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

namespace Task
variable (T : Task M)

theorem absent (ad : AD M) : AE (fun X => ¬ T.event X) := by
  apply Classical.byContradiction
  intro g
  obtain ⟨X,h,b⟩ := T.dense ad g T.precision
  let k := plus T.n (Directed.place 0 h)
  obtain ⟨c,w⟩ := (at_place (letters M) h).extend (leQ T.n _)
  rw [←power_left,mul_eq] at w
  have u : 0 < c := by
    apply (zle _).resolve_left
    intro z
    have p := volume_pos (letters M) k
    change volume (letters M) k = _ at w
    rw [w,←z,←mul_eq,times_comm,times0] at p
    exact ir _ p
  let n := plus T.k (4*volume (letters M) k)
  let r := T.α (S n)
  obtain ⟨s,t⟩ := b r
  let m := plus k (plus s (Directed.place 0 s))
  have l : k ≤ m := leP _ _
  have e : s ≤ m := ll (leP _ _) (leQ _ _)
  have a : accommodates (letters M) m s := (at_place _ _).extend (ll (leQ _ _) (leQ _ _))
  obtain ⟨d,p,v⟩ := suffix_count (letters M) l
  obtain ⟨P,Q,p₀,_,z⟩ := T.dense_rect t v w u p
  obtain ⟨i,j⟩ := T.forced l v (leP _ _) e a p z
  exact T.impossible e a v p₀ (ll (leQ _ _) (le_of_lt (Cubical.depth_large n)))
    (ll (leP _ _) (le_of_lt (next n))) j

theorem no_fresh (ad : AD M) : AE (fun Z => AE (fun R => ¬ T.orig R Z)) :=
  Classical.byContradiction fun h => T.independent ad h (T.absent ad)

end Task

/-- Independent-input inactive-prime exclusion for the actual design.
Both the prime index and all depths may be nonstandard in M. -/
theorem no_obstruction (ad : AD M) (O B P : Real M) (i j : N M) :
    ¬ Edge.obstruction (design M) O B P i j := by
  rintro ⟨n,t,e,k,l,m,α,E,a,u,_,_,g⟩
  have h : t ≤ 1 := by
    rcases a with rfl|rfl
    · exact zle _
    exact refl _
  let T : Task M := ⟨B,O,P,E,α,i,j,n,t,e,k,l,m,h,u⟩
  exact g (T.no_fresh ad)

end Edge.Rigid
