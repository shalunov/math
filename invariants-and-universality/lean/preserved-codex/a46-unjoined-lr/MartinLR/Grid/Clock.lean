import MartinLR.Grid.Priced
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 255000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Clock
open Computes
variable {p s r : N M} {X : Real M}

/-- At a finite stage s a record is waiting or untimely unless
    explicitly tagged. A tagged record gives the absolute parent depth
    and the cylinder to print. k is the positive tree index. -/
def get (f : Fn M) (k s p j : N M) := f (cp k (cp s (cp p j)))
def tagged (a : N M) := lo a = 1
def root (a : N M) := lo (hi a)
def word (a : N M) := hi (hi a)
def depth (a : N M) := lo (word a)
def units (s d : N M) := pow (cut s d)
def amount (s a : N M) := if tagged a then units s (depth a) else 0
def prior (f : Fn M) (k s p j : N M) := sigma j (fun i => amount s (get f k s p i))

def Print (f : Fn M) (k s p j r : N M) :=
  tagged (get f k s p j) ∧ pow r*prior f k s p j < 4*units s (root (get f k s p j))

def emit (f g : Fn M) (z : N M) :=
  if Print f (lo z) (lo (hi z)) (lo (hi (hi z))) (hi (hi (hi z))) (g (pred (lo z))) then
    cp 1 (word (f z)) else 0

theorem printed (f g : Fn M) (k s p j : N M) :
    emit f g (cp k (cp s (cp p j))) =
      if Print f k s p j (g (pred k)) then cp 1 (word (get f k s p j)) else 0 := by
  simp only [emit,get,lo_cp,hi_cp]

theorem amountPC {o H F : Fn M} (s : Computes o H) (f : Computes o F) :
    Computes o (fun i => amount (H i) (F i)) := by
  refine ((Check.eq f.left (kon 1)).choose (powerPC (s.cut f.right.right.left)) (kon 0)).cong
    (fun i => ?_)
  simp only [amount,tagged,units,depth,word]
  split <;> rename_i e <;> simp [e]

theorem priorPC {o K H P J : Fn M} (v : Computes o f)
    (k : Computes o K) (s : Computes o H) (p : Computes o P) (j : Computes o J) :
    Computes o (fun i => prior f (K i) (H i) (P i) (J i)) :=
  Weighted.sigmaPC (F:=fun z i => amount (H z) (get f (K z) (H z) (P z) i)) j
    (amountPC (s.ap ident.left) (v.ap ((k.ap ident.left).pair
      ((s.ap ident.left).pair ((p.ap ident.left).pair ident.right)))))

theorem printPC {o K H P J R : Fn M} (v : Computes o f)
    (k : Computes o K) (s : Computes o H) (p : Computes o P) (j : Computes o J)
    (r : Computes o R) :
    Check o (fun i => Print f (K i) (H i) (P i) (J i) (R i)) := by
  have t := v.ap (k.pair (s.pair (p.pair j)))
  exact (Check.eq t.left (kon 1)).both (Check.lt
    (mulPC (powerPC r) (priorPC v k s p j)) (mulPC (kon 4) (powerPC (s.cut t.right.left))))

theorem emitPC {o : Fn M} (v : Computes o f) (h : Computes o g) :
    Computes o (emit f g) := by
  have b := printPC v ident.left ident.right.left ident.right.right.left ident.right.right.right
    (h.ap ident.left.prev)
  exact b.choose ((kon _).pair v.right.right) (kon 0)

theorem units_eq (l : d ≤ s) : pow d * units s d = pow s := by
  rw [units,←powPlus,←plus_eq,cut_eq l]

theorem refine_units (l : d ≤ s) (b : N M) :
    units (s+b) d = units s d * pow b := by
  obtain ⟨q,rfl⟩ := apart l
  rw [units,units,cut_plus,←plus_eq,IU821FO.add_assoc,cut_plus,plus_eq,powPlus]

theorem fraction (a : m+r ≤ d) (l : d ≤ s) :
    pow r * units s d ≤ units s m := by
  apply dropL (pow_pos m)
  rw [units_eq (ll (leP _ _) (ll a l)),show pow m*(pow r*units s d) = pow m*pow r*units s d by grind,
    ←powPlus]
  exact ll (mul_rle (mpow a) _) (.inl (units_eq l))

theorem cylinder (l : lo x ≤ s) :
    size (fun X => InCyl X x) s = units s (lo x) := by
  have v : Region M (fun X => InCyl X x) := fun h => inCylD h (Num.const _)
  have a : Local (lo x) (fun X => InCyl X x) := fun _ _ t h => h.transfer t
  have eq : size (fun X => InCyl X x) (lo x) = 1 := by
    apply Card.value
    apply Card.one (a:=Cyl (sample x) (lo x))
    intro w
    constructor
    · rintro ⟨u,rfl,h⟩
      exact cyl_eq (h.same (sample_mem _))
    rintro rfl
    exact ⟨_,rfl,sample_mem _⟩
  obtain ⟨b,rfl⟩ := apart l
  rw [size_scale v a b,eq,units,cut_plus]
  rfl
end Schedule.Clock

end MartinLR.Grid
