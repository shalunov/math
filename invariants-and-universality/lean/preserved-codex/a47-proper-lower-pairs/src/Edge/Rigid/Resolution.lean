import Edge.Rigid.Scope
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

open Directed
variable {R' : Real M}

theorem blockAgree (a : NonDyadic R) (w : volume (letters M) m = pow s*d)
    (b : x < d) (e : rankAt m R = Letter.pack d y x) : Cubical.rank R s = y := by
  let g := letters M
  have p : 0 < d := by
    apply (zle _).resolve_left
    intro h
    have v := volume_pos (letters M) m
    rw [w,←h,←mul_eq,times_comm,times0] at v
    exact ir _ v
  obtain ⟨u,v⟩ := part_refine R (pow_pos s) p
  rw [←mul_eq] at w
  rw [←w,binary_part a] at u v
  change _ ≤ rankAt m R at u
  change rankAt m R < _ at v
  rw [e] at u v
  have h := packed (next y) b
  apply anti
  · apply (total _ _).resolve_right
    intro l
    exact nlt (ll (Grid.scaled_mono (Sle.mpr l) d) u) h
  apply (total _ _).resolve_right
  intro l
  exact nlt (ll (by rw [←timesS];exact Grid.scaled_mono (Sle.mpr l) d) (leP _ _)) v

theorem sameBits (a : NonDyadic R) (b : NonDyadic R') (l : accommodates (letters M) m s)
    (e : rankAt m R = rankAt m R') : Agree R R' s := by
  obtain ⟨d,u⟩ := l
  rw [←power_left,mul_eq] at u
  have p : 0 < d := by
    apply (zle _).resolve_left
    intro h
    have v := volume_pos (letters M) m
    rw [u,←h,←mul_eq,times_comm,times0] at v
    exact ir _ v
  let i := rankAt m R'
  have h := (split_spec p i).2.symm
  have r := (blockAgree a u (offI p i) (e.trans h)).trans
    (blockAgree b u (offI p i) h).symm
  apply agreeCyl
  rw [Cubical.rank_inj r]
  exact own _ _

namespace Task
variable (T : Task M)

theorem oracle_close (a : Inside u) (b : Inside v) (h : Range (letters M) u)
    (w : Range (letters M) v) (l : s ≤ m)
    (e : numeral (letters M) u m = numeral (letters M) v m) :
    Agree (T.oracle u) (T.oracle v) s := by
  apply LeastPredecessor.Internal.weave _ (same _ _)
  apply LeastPredecessor.Internal.weave (same _ _)
  apply LeastPredecessor.Internal.weave (same _ _)
  intro k t
  unfold asName
  rw [name_bit (letters M).projectPC a,name_bit (letters M).projectPC b]
  exact question_local _ _ _ _ (fun i p => numeral_inj a b (fun j _ => h j) (fun j _ => w j)
    e i (llt p (tll t l)))

theorem prime_pos : 0 < T.prime := by
  unfold prime
  rw [prime_table]
  exact llt (zle _) (seq_prime _).1

theorem unique_digit (a : Directed.At X i x) (b : Directed.At Y i y)
    (t : Agree X Y (T.sizeFor r)) (l : i < r) (g : x < T.prime) : x = y :=
  (b _).mp ((t _ (ltS.mpr (ll (cp_mono_left (le_of_lt l) _)
    (cp_mono_right (le_of_lt g) _)))).symm.trans ((a _).mpr rfl))

end Task
end Edge.Rigid
