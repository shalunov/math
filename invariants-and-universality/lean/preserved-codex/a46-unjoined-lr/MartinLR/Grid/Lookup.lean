import MartinLR.Grid.Descriptions
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 235000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Walk
open Computes RR.Internal.Cubical FirstJump.Minima.Internal
variable {U Z Y : Real M} {e s : N M}

def Guarded (U Z : Real M) (e : N M) (f : Fn M) :=
  ∀ d a, if a ≤ rank Z d then First U e d a (f (cp d a)) else f (cp d a) = 0

theorem lookup (v : TLe U Y) (z : TLe Z Y)
    (g : ∀ d a, (∃ s, First U e d a s) ↔ a ≤ rank Z d) :
    ∃ f : Fn M, Computes (IU823FO.bit Y) f ∧ Guarded U Z e f := by
  let P := fun x s => if hi x ≤ rank Z (lo x) then First U e (lo x) (hi x) s else s = 0
  have q : Check (IU823FO.bit Y) (fun i => P (lo i) (hi i)) := by
    have a : Computes (IU823FO.bit Y) (IU823FO.bit U) := v
    have h := a.trans (firstPC U (kon e) ident.left.left ident.left.right ident.right)
    have b := Check.le (o:=IU823FO.bit Y) ident.left.right (rankPC z ident.left.left)
    have c := Check.eq (o:=IU823FO.bit Y) ident.right (kon 0)
    unfold Check at c ⊢
    refine (b.choose h c).cong (fun i => ?_)
    dsimp only [P]
    split <;> rfl
  have ex (x : N M) : ∃ s, P x s := by
    by_cases l : hi x ≤ rank Z (lo x)
    · obtain ⟨s,w⟩ := (g _ _).mpr l
      exact ⟨s,by unfold P;rw [ite_eq_left l];exact w⟩
    exact ⟨0,by unfold P;rw [ite_eq_right l]⟩
  obtain ⟨f,t,r⟩ := choose_check (P:=P) q ex
  refine ⟨f,t,fun d a => ?_⟩
  have w := r (cp d a)
  simp only [P,lo_cp,hi_cp] at w
  exact w

theorem first_pos (u : First U e d a s) : s ≠ 0 := by
  obtain ⟨i,l,_⟩ := u.1
  exact fun t => lt0 _ (t ▸ l)

theorem guarded (g : Guarded U Z e f) (d a : N M) :
    (f (cp d a) ≠ 0 ↔ a ≤ rank Z d) ∧
    (a ≤ rank Z d → First U e d a (f (cp d a))) := by
  have q := g d a
  split at q
  next h => exact ⟨iff_of_true (first_pos q) h,fun _ => q⟩
  next h => exact ⟨iff_of_false (not_not.mpr q) h,fun b => False.elim (h b)⟩

def previous (x : N M) := lo (hi (hi (hi x)))
def limit (x : N M) := lo (hi (hi (hi (hi x))))
def transcript (x : N M) := hi (hi (hi (hi (hi x))))

def request (f : Fn M) (c x : N M) :=
  length (previous x) (lo x) (exponent c) (height c) (f (cp (dep c) (addr c)))
def close (f : Fn M) (c : N M) := f (cp (dep c) (S (addr c)))

def item (c i n s : N M) := cp c (cp i (cp n s))
def effects (g : Fn M) (n a s : N M) := if s = 0 then 0 else full g n a s
def storeLeaf (g : Fn M) (c x n s : N M) :=
  let t := concat (support x) (effects g n (limit x) s)
  let z := cp (item c (lo x) n s) (transcript x)
  cp (S (lo x)) (cp (ledger x) (cp t (cp n (cp (limit x) z))))

def leaf (f g : Fn M) (v : N M) :=
  storeLeaf g (lo v) (hi v) (request f (lo v) (hi v)) (close f (lo v))

theorem leaf_at (f g : Fn M) (c x : N M) :
    leaf f g (cp c x) = storeLeaf g c x (request f c x) (close f c) := by
  simp only [leaf,lo_cp,hi_cp]

theorem requests (u : Guarded U Z e f) (v : addr c ≤ rank Z (dep c)) (x : N M) :
    Entry U e (dep c) (addr c) (previous x) (lo x) (exponent c) (height c)
      (request f c x) :=
  ⟨_,(guarded u _ _).2 v,rfl⟩

theorem length_rule (f : Fn M) (c x : N M) :
    previous x < request f c x ∧
    8*(lo x+exponent c+height c+4) ≤ request f c x ∧
    f (cp (dep c) (addr c)) ≤ request f c x := spec _ _ _ _ _

theorem completed (u : Guarded U Z e f) (v : addr c < rank Z (dep c)) :
    First U e (dep c) (S (addr c)) (close f c) := (guarded u _ _).2 (Sle.mpr v)

theorem terminal (u : Guarded U Z e f) (v : addr c = rank Z (dep c)) :
    close f c = 0 :=
  Classical.byContradiction fun n => ir _ (v ▸ Sle.mp ((guarded u _ _).1.mp n))
end Schedule.Walk

end MartinLR.Grid
