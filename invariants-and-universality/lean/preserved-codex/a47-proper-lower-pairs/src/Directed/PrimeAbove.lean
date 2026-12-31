import Directed.PrimeSearch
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

namespace PrimeRow
variable {u₀ p₀ q₀ h₀ : N M}

theorem divides_fact (v : 0 < d) (h : d ≤ n) : Divides d (fact n) := by
  obtain ⟨j,rfl⟩ := apart h
  apply D.ind (r:=fun k => Divides d (fact (plus d k))) _ _ _ j
  · apply D.exN
    let k := Num.norm (V.root M)
    exact (timesD (Num.norm (V.last _)) (Num.const d)).eq (factD ((Num.const d).add k.up))
  · rw [p0]
    rcases casesN d with rfl|⟨k,rfl⟩
    · exact (ir _ v).elim
    exact ⟨fact k,(fact_step _).symm⟩
  intro i u
  rw [ps,fact_step]
  exact u.chain ⟨_,times_comm _ _⟩

theorem larger (n : N M) : ∃ p, n < p ∧ Prime p := by
  have h : 1 < S (fact n) := ss.mpr (fact_pos n)
  obtain ⟨d,u,v⟩ := has_prime h
  exact ⟨d,(split_lt _ _).resolve_right fun t =>
    misses_next u.1 (divides_fact (llt (zle _) u.1) t) v,u⟩

def above (n : N M) := minim (fun p => n < p ∧ Prime p)

theorem above_min (n : N M) : Machine.Smallest (fun p => n < p ∧ Prime p) (above n) :=
  min_spec (((Check.lt (o:=Null M) (kon n) ident).both (prime_check ident)).localPred) (larger n)

theorem abovePC : Effective (M:=M) above := by
  intro o
  have h : Check o (fun i => lo i < hi i ∧ Prime (hi i)) :=
    (Check.lt ident.left ident.right).both (prime_check ident.right)
  apply Computes.search h
  intro i
  simp only [lo_cp,hi_cp,ne_eq,zero_test]
  exact above_min i

def six (M : Model.{u}) : N M := S (S (S (S (S 1))))

def sequence (n : N M) := iter (above (six M)) (fun _ y => above y) n

theorem sequencePC : Effective (M:=M) sequence :=
  fun o => loop (s:=fun _ _ y => above y) ident (kon _) ((abovePC o).ap ident.right.right)

theorem seq0 (M : Model.{u}) : sequence (0 : N M) = above (six M) :=
  iter_zero _ (s:=fun _ y => above y) (fun _ b => (FnV.fixed abovePC.inside).call b)

theorem seqS (n : N M) : sequence (S n) = above (sequence n) :=
  iter_succ _ (s:=fun _ y => above y) (fun _ b => (FnV.fixed abovePC.inside).call b) _

theorem seq_next (n : N M) : sequence n < sequence (S n) := by
  rw [seqS]
  exact (above_min _).1.1

theorem seq_lt (l : i < j) : sequence i < sequence j := by
  obtain ⟨k,rfl⟩ := apart (Sle.mpr l)
  apply D.ind (r:=fun t => sequence i < sequence (plus (S i) t)) _ _ _ k
  · exact (Num.const _).lt ((FnV.fixed sequencePC.inside).call
      ((Num.const _).add (Num.norm (V.root M))))
  · rw [p0];exact seq_next _
  intro s h
  rw [ps]
  exact tll h (.inr (seq_next _))

end PrimeRow

end Product

end Directed
