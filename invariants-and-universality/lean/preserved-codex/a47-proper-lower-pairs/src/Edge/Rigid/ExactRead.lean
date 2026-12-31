import Edge.Rigid.Tables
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
variable {T : Task M} {U₀ V₀ R' Z' U' V' Y' : Real M}

theorem compatible (p : TapeKind) (l : s ≤ m) (d : accommodates (letters M) m s)
    (b : NonDyadic R) (b' : NonDyadic R') (e : T.key p m R Z = T.key p m R' Z')
    (h : T.scopedAt r s R Z Y U₀ V₀) (h' : T.scopedAt r s R' Z' Y' U' V') :
    Agree (coordinate p Y U₀ V₀) (coordinate p Y' U' V') (T.sizeFor r) := by
  cases p
  · have f := sameBits b' b d e.symm
    exact (h'.2.1.localize (LeastPredecessor.Internal.weave (same _ _) f)).unique h.1.1
  · have a : numeral (letters M) (draws Z') m = numeral (letters M) (draws Z) m :=
      (draws_num _ _).trans (e.symm.trans (draws_num _ _).symm)
    have g := T.oracle_close (expand_inside _ _) (expand_inside _ _) (expand_range _ _)
      (expand_range _ _) l a
    exact (h'.2.2.1.localize g).unique h.1.2.2.1
  have g := T.oracle_close (tail_in (expand_inside _ _) (expand_inside _ _) T.B T.i T.j)
    (tail_in (expand_inside _ _) (expand_inside _ _) T.B T.i T.j)
    (tail_range (expand_range _ _) (expand_range _ _) _ _ _)
    (tail_range (expand_range _ _) (expand_range _ _) _ _ _) l e.symm
  exact (h'.2.2.2.localize g).unique h.1.2.2.2.1

theorem exact_read (p : TapeKind) (l : s ≤ m) (d : accommodates (letters M) m s)
    (b : NonDyadic R) (h : T.scopedAt r s R Z Y U₀ V₀)
    (v : Directed.At (coordinate p Y U₀ V₀) i x) (g : i < r) (a : x < T.prime) :
    T.value p r s m (T.key p m R Z) i = x := by
  let w := T.possible p r s m (T.key p m R Z) i
  have t : LocalPred M w := fun z => T.possibleD p _ _ _ (Num.const _) (Num.const _) z
  have u := (min_spec t ⟨x,a,R,Z,Y,U₀,V₀,b,rfl,h,v⟩).1
  obtain ⟨a',R',Z',Y',U',V',b',e,h',v'⟩ := u
  have c := compatible p l d b b' e.symm h h'
  exact (ite_eq_left a').trans (T.unique_digit v v' c g a).symm

theorem label_agrees (l : s ≤ m) (d : accommodates (letters M) m s)
    (b : NonDyadic R) (h : T.scopedAt r s R Z Y U₀ V₀)
    (b' : NonDyadic R') (h' : T.scopedAt r s R' Z' Y' U' V')
    (e : SamePrefix r (T.value .label r s m (rankAt m R))
      (T.value .label r s m (rankAt m R'))) : Agree Y Y' r := by
  intro j t
  have g := llt (RR.Internal.lo_le _) t
  obtain ⟨_,_,x,_,_,p,_,_,a,_⟩ := h.1.2.2.2.2 (lo j)
  obtain ⟨_,_,x',_,_,p',_,_,a',_⟩ := h'.1.2.2.2.2 (lo j)
  have z : x = x' := (exact_read .label l d b h a g p).symm.trans
    ((e _ g).trans (exact_read .label l d b' h' a' g p'))
  have u := (a (hi j)).trans ((iff_of_eq (congrArg (fun a => hi j = a) z)).trans (a' (hi j)).symm)
  rw [full_pair] at u
  rcases Directed.bit_cases Y j with a|a
  · rw [a]
    exact ((Directed.bit_cases Y' j).resolve_right (fun v => by
      have w := u.mpr v; rw [a] at w; exact nlt (.inl w.symm) (next 0))).symm
  exact a.trans (u.mp a).symm
end Task
end Edge.Rigid
