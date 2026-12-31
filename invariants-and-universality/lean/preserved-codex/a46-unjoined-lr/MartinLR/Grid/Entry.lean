import MartinLR.Grid.Crossing
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
open Computes
variable {X T T' : Real M} {s r e p h : N M}

/-- The left endpoint (d,a) is no later than (p,b). -/
def Before (d a p b : N M) := stretch a p ≤ stretch b d

theorem cross_down (u : Before d a p b) (w : Cross X e p b s) : Cross X e d a s := by
  obtain ⟨t,ht,v,i,hi,y,hy,g,z⟩ := w
  refine ⟨t,ht,v,i,hi,y,hy,g,?_⟩
  have v' := stretch_mono i u
  rw [stretch_swap b d i] at v'
  have c := llt v' (stretch_lt d z)
  rw [stretch_swap a p i,stretch_swap y p d] at c
  exact (split_lt _ _).resolve_right (fun q => nlt (stretch_mono _ q) c)

theorem first_before (u : Before d a p b) (w : First X e d a s) (v : First X e p b r) :
    s ≤ r :=
  (total _ _).resolve_right (fun q => w.2 _ q (cross_down u v.1))

theorem replay (w : Real M) (h : Agree T T' n)
    (u : Before d a p b) (z : First (join w T) e d a s)
    (v : First (join w T) e p b r) (l : r ≤ n) :
    s ≤ n ∧ First (join w T') e d a s := by
  have t := ll (first_before u z v) l
  exact ⟨t,(first_local h t w).mp z⟩

/-- u is the number of four-bit blocks. -/
def Admissible (prev i r h s u : N M) :=
  prev < 4*u ∧ 8*(i+r+h+4) ≤ 4*u ∧ s ≤ 4*u

theorem blocks_exist (a i r h s : N M) : ∃ u, Machine.Smallest (Admissible a i r h s) u := by
  apply Machine.least
  · let u := timesD (Num.const (4:N M)) (Num.norm (V.root M))
    exact ((Num.const _).lt u).and (((Num.const _).le u).and ((Num.const _).le u))
  let m := 8*(i+r+h+4)
  refine ⟨a+m+s+1,?_⟩
  change a < 4*(a+m+s+1) ∧ m ≤ 4*(a+m+s+1) ∧ s ≤ 4*(a+m+s+1)
  refine ⟨Sle.mp ?_,slack (4*a+3*m+4*s+4) (by grind),slack (4*a+4*m+3*s+4) (by grind)⟩
  rw [succ_add]
  exact slack (3*a+4*m+4*s+3) (by grind)

def blocks (a i r h s : N M) := (blocks_exist a i r h s).choose
def length (a i r h s : N M) := 4*blocks a i r h s

theorem spec (a i r h s : N M) :
    a < length a i r h s ∧ 8*(i+r+h+4) ≤ length a i r h s ∧ s ≤ length a i r h s :=
  (blocks_exist a i r h s).choose_spec.1

theorem shortest (l : Admissible a i r h s j) : length a i r h s ≤ 4*j :=
  mul_lle _ ((total _ _).resolve_right fun e => (blocks_exist _ _ _ _ _).choose_spec.2 _ e l)

theorem admitPC {o A I R H S U : Fn M}
    (a : Computes o A) (i : Computes o I) (r : Computes o R)
    (h : Computes o H) (s : Computes o S) (u : Computes o U) :
    Check o (fun z => Admissible (A z) (I z) (R z) (H z) (S z) (U z)) := by
  have b := mulPC (kon 4) u
  exact (Check.lt a b).both ((Check.le
    (mulPC (kon 8) (((i.add r).add h).add (kon 4))) b).both (Check.le s b))

theorem lengthPC {o A I R H S : Fn M}
    (a : Computes o A) (i : Computes o I) (r : Computes o R)
    (h : Computes o H) (s : Computes o S) :
    Computes o (fun z => length (A z) (I z) (R z) (H z) (S z)) := by
  let P := fun z u => Machine.Smallest (Admissible (A z) (I z) (R z) (H z) (S z)) u
  have c : Check o (fun j => P (lo j) (hi j)) := by
    apply Check.both (admitPC (a.ap ident.left) (i.ap ident.left) (r.ap ident.left)
      (h.ap ident.left) (s.ap ident.left) ident.right)
    apply checkEvery _ ident.right
    exact (admitPC (a.ap ident.left.left) (i.ap ident.left.left) (r.ap ident.left.left)
      (h.ap ident.left.left) (s.ap ident.left.left) ident.right).neg
  obtain ⟨f,w,v⟩ := choose_check (P:=P) c (fun _ => blocks_exist _ _ _ _ _)
  apply (mulPC (kon 4) w).cong
  intro j
  exact congrArg (fun u => 4*u) ((v j).eq (blocks_exist _ _ _ _ _).choose_spec)

/-- The decision to issue at this length takes place before a possible
    later decision to treat the leaf as completed or as terminal. -/
def Entry (X : Real M) (e d a prev i r h n : N M) :=
  ∃ s, First X e d a s ∧ length prev i r h s = n

theorem entry_local {prev : N M} (w : Real M) (z : Agree T T' n) :
    Entry (join w T) e d a prev i r h n ↔ Entry (join w T') e d a prev i r h n := by
  constructor
  · rintro ⟨s,f,rfl⟩
    exact ⟨s,(first_local z (spec _ _ _ _ s).2.2 w).mp f,rfl⟩
  rintro ⟨s,f,rfl⟩
  exact ⟨s,(first_local z (spec _ _ _ _ s).2.2 w).mpr f,rfl⟩

theorem unique_length {prev : N M} (z : Entry X e d a prev i r h n)
    (v : Entry X e d a prev i r h m) : n = m := by
  obtain ⟨s,g,rfl⟩ := z
  obtain ⟨t,l,rfl⟩ := v
  rw [g.eq l]
end Schedule

end MartinLR.Grid
