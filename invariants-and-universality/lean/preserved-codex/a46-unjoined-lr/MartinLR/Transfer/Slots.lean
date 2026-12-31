import MartinLR.Transfer.Advance

/-! Chunk indices for one sampled scale and offset. The marker at
the next child is strictly before the proposed midpoint. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting
namespace Spacing
variable {L : Fn M} {Y : N M → N M → Real M} {V : N M → N M → Prop}
  {n j k a h w p z u i t r B : N M} {D : Real M}
open RR.Internal.Listing.Lottery.Shift (full_pair)

def radius (w : N M) := pow (lo w)
def endAt (w j : N M) := hi w + j*(radius w+radius w)
def midAt (w j : N M) := cut (endAt w j) (radius w)

structure Spaced (w k B : N M) : Prop where
  gap : 2 ≤ radius w
  room : k*(radius w+radius w) ≤ B
  positive : 0<k
  offset : B≤hi w
  bound : hi w<2*B

theorem parameters (a : 0<lo w) (b : lo w ≤ n) (c : B=2*k*pow (S n))
    (p : 0<k) (u : B≤hi w) (e : hi w<2*B) : Spaced w k B := by
  have l : 2≤radius w :=
    ll (.inl Rates.two.symm) (RR.Internal.Radius.pow_mono (Sle.mpr a))
  have y : radius w ≤ pow (S n) :=
    RR.Internal.Radius.pow_mono (ll b (le_of_lt (next _)))
  refine ⟨l,?_,p,u,e⟩
  rw [c,show k*(radius w+radius w)=2*k*radius w by grind]
  exact monotone _ y

theorem Spaced.base (s : Spaced w k B) (j : N M) : radius w+radius w ≤ endAt w j := by
  have u := s.room
  have v := monotone (radius w+radius w) (show 1 ≤ k from Sle.mpr s.positive)
  rw [←mul_eq,times_comm,unit_times,←mul_eq,times_comm,mul_eq] at v
  exact ll (ll (ll v u) s.offset) (leP _ _)

theorem Spaced.mid (s : Spaced w k B) (j : N M) :
    midAt w j+radius w=endAt w j := by
  have u := ll (leP _ _) (s.base j)
  exact (comm _ _).trans (cut_eq u)

theorem Spaced.end_le (s : Spaced w k B) (a : j≤k) : endAt w j ≤ 4*B := by
  have e := monotone (radius w+radius w) a
  rw [←mul_eq,times_comm,←mul_eq,times_comm (radius w+radius w),mul_eq,mul_eq] at e
  have u := sum_mono (le_of_lt s.bound) (ll e s.room)
  rw [plus_eq,plus_eq,show 2*B+B=3*B by grind] at u
  exact ll u (by rw [show 4*B=3*B+B by grind]; exact leP _ _)

theorem Spaced.mid_le (s : Spaced w k B) (a : j≤k) : midAt w j ≤ 4*B :=
  ll (leP _ _) (ll (.inl (s.mid j)) (s.end_le a))

theorem displacement (w j : N M) :
    endAt w (S j) = endAt w j+(radius w+radius w) := by
  unfold endAt
  rw [succ_add]
  grind

theorem Spaced.strict (s : Spaced w k B) (j : N M) :
    S (endAt w j) < midAt w (S j) := by
  have e := s.mid (S j)
  rw [displacement] at e
  have p := s.gap
  rw [succ_add]
  have u : (1:N M) < 2 := next _
  have l := strictR (endAt w j) (tll u p)
  rw [plus_eq,plus_eq] at l
  grind

theorem midpoint (s : Spaced w k B) (y : Entries Y) (v : SeqDef M V)
    (order : ∀ i j, i≤j → L i≤L j) (pr : Pruned L Y V h)
    (last : Listed L Y V D h (4*B))
    (safe : ¬Ambiguous L Y (4*B) h k w) (trial : j<k) :
    advance L Y V h (endAt w (S j)) (midAt w j) (midAt w (S j))
      (parent L D (midAt w j)) = parent L D (midAt w (S j)) := by
  have p := s.mid j
  have r := s.mid (S j)
  have l := s.end_le (Sle.mpr trial)
  have g : 0<endAt w (S j) := llt (zle _) (tll (s.strict j) (ll (leP _ _) (.inl r)))
  obtain ⟨a,f⟩ : ∃ a, endAt w (S j)=S a := by
    rcases casesN (endAt w (S j)) with e|v
    · exact (ne_of_lt g e.symm).elim
    exact v
  rw [f]
  apply progress y v order pr last safe trial (Sle.mp (f ▸ l)) f.symm _ (r.trans f)
  change midAt w j + (radius w+radius w+radius w) = S a
  rw [←f,displacement]
  grind

end Spacing
end MartinLR.Transfer

