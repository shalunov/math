import MartinLR.Transfer.Spacing

/-! Count all the offending offset and spacing pairs, simultaneously
for every terminal rank and trial. Lists may be padded with arbitrary
words because the check is an upper bound. -/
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
variable {L : Fn M} {i j k n m a r c b h w : N M}
variable {Y : N M → N M → Real M} {U T R : Γ → N M}

def Entries (Y : N M → N M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I J : Γ → N M},
    Num A I → Num A J → RV A (fun z => Y (I z) (J z))

def Compare (L : Fn M) (Y : N M → N M → Real M) (n h j a r : N M) :=
  sumEvent (fun s => Offends L (Y n r) (Y (S a) s) (S j) (S a)) h
def Conflict (L : Fn M) (Y : N M → N M → Real M) (n h j a : N M) :=
  sumEvent (Compare L Y n h j a) h
def Trial (L : Fn M) (Y : N M → N M → Real M) (n h j : N M) :=
  sumEvent (Conflict L Y n h j) n
def Ambiguous (L : Fn M) (Y : N M → N M → Real M) (n h k : N M) :=
  sumEvent (Trial L Y n h) k

theorem compareD (u : Inside L) (v : Entries Y) (n h j a : N M) :
    SeqDef M (Compare L Y n h j a) := by
  intro Γ A I W r w
  apply D.exN
  let s := Num.norm (V.last A)
  exact (s.lt (Num.const _)).and
    (offendsD u (v (Num.const _) r.up) (v (Num.const _) s)
      (Num.const _) (Num.const _) w.up)

theorem conflictD (u : Inside L) (v : Entries Y) (n h j : N M) :
    SeqDef M (Conflict L Y n h j) := by
  intro Γ A I W a w
  apply D.exN
  let r := Num.norm (V.last A)
  apply (r.lt (Num.const _)).and
  apply D.exN
  let s := Num.norm (V.last A.up)
  exact (s.lt (Num.const _)).and
    (offendsD u (v (Num.const _) r.up) (v a.s.up.up s)
      (Num.const _) a.s.up.up w.up.up)

theorem trialD (u : Inside L) (v : Entries Y) (n h : N M) :
    SeqDef M (Trial L Y n h) := by
  intro Γ A I W j w
  apply D.exN
  let a := Num.norm (V.last A)
  apply (a.lt (Num.const _)).and
  apply D.exN
  let r := Num.norm (V.last A.up)
  apply (r.lt (Num.const _)).and
  apply D.exN
  let s := Num.norm (V.last A.up.up)
  exact (s.lt (Num.const _)).and
    (offendsD u (v (Num.const _) r.up) (v a.s.up.up s)
      j.s.up.up.up a.s.up.up w.up.up.up)

/-- The L B equally likely pairs are coded by cp. At any cutoff their
bad count is at most 2KNH². Substituting N=4B gives (6). -/
theorem total_price (u : Inside L) (v : Entries Y) (l : ∀ i j, i ≤ j → L i ≤ L j)
    (h k b m : N M) :
    tally (Ambiguous L Y (4*b) h k) m ≤ (8*k*h*h)*b := by
  let n := 4*b
  have z : (8*k*h*h)*b = k*(n*(h*(h*2))) := by unfold n; grind
  rw [z]
  apply union (trialD u v n h)
  intro j _
  apply union (conflictD u v n h j)
  intro a _
  apply union (compareD u v n h j a)
  intro r _
  apply union (F:=fun s => Offends L (Y n r) (Y (S a) s) (S j) (S a))
    (fun s w => offendsD u (RV.const _) (v (Num.const _) s) (Num.const _) (Num.const _) w)
  exact fun s _ => at_most_two u l _ _ _ _ _

/-- No ambiguity at a pair implies the propagation condition, without
conditioning any subsequent probability calculation on this event. -/
theorem unique {s p z : N M} (v : ¬Ambiguous L Y n h k w)
    (trial : j < k) (loc : a < n) (last : r < h) (item : s < h)
    (pair : w = cp (lo w) (hi w))
    (atIndex : S a = hi w + S j * (pow (lo w) + pow (lo w)))
    (prev : p + (pow (lo w)+pow (lo w)+pow (lo w)) = S a)
    (mid : z + pow (lo w) = S a)
    (ag : Agree (Y n r) (Y (S a) s) (L p)) :
    Agree (Y n r) (Y (S a) s) (L z) :=
  not_not.mp fun bad => v ⟨j,trial,a,loc,r,last,s,item,pair,atIndex,p,z,prev,mid,ag,bad⟩

end Spacing
end MartinLR.Transfer

