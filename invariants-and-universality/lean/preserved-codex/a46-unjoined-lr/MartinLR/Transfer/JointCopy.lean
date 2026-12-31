import MartinLR.Transfer.JointUpdate
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}
namespace Joint
variable {d₁ x₁ : Real M} {E : Real M → Prop} {e₁ : N M}
variable (L : Reports.Slots x₁ d₁ E e₁)
variable {T₀ T₁ T₂ : N M → Real M}
open IU8114.Finite

def untouched (r : N M) (R Y : Real M) :=
  ∀ m, m<lo (stamp L R r) → ¬touches (ticket L R Y m) r

def copy (i : N M) (A : Real M) :=
  untouched L (lo i) (evenPart A) (oddPart (oddPart A)) →
    IU823FO.bit (evenPart (oddPart A)) i=IU823FO.bit (oddPart (oddPart A)) i

def measureAt (i : N M) := ev (ev (S i+L.len (L.len (lo i))))

theorem copy_local (i : N M) : Local (measureAt L i) (copy L i) := by
  intro A B h t w
  obtain ⟨a,b⟩ := split_agree h
  obtain ⟨r,s⟩ := split_agree b
  let d := S i+L.len (L.len (lo i))
  have b₀ : L.len (lo i)≤d := ll (SignStream.large L.lenPC.1 L.lenInc _) (leQ _ _)
  have p : Agree (evenPart A) (evenPart B) d := a.mono (leP _ _)
  have v : i<d := Sle.mp (leP _ _)
  rw [←r i v,←s i v]
  apply t
  intro m j
  have f := tll j (ll (lo_le _) (small L _ _))
  have e : L.len m≤d := ll (le_of_lt (L.lenInc _ _ f)) (leQ _ _)
  rw [ticket_local L (p.mono e) (s.mono e)]
  rw [stamp_local L (p.mono b₀)] at j
  exact w _ j

theorem touchesPC (t : Computes o a) (r : Computes o b) :
    Check o (fun i => touches (a i) (b i)) :=
  (livePC t).both (((decodePC t.right.left).get r).both (Check.lt r (widthPC t.right)))

theorem untouchedPC (r : Computes (IU823FO.bit d₁) a) (p : Accessible (IU823FO.bit d₁) T₀)
    (y : Accessible (IU823FO.bit d₁) T₁) :
    Check (IU823FO.bit d₁) (fun i => untouched L (a i) (T₀ i) (T₁ i)) :=
  checkEvery (T:=fun i m => ¬touches (ticket L (T₀ i) (T₁ i) m) (a i))
    (touchesPC (ticketPC L (p.pre ident.left) (y.pre ident.left) ident.right)
      (r.ap ident.left)).neg (stampPC L p r).left

theorem copyPC :
    Check (IU823FO.bit d₁) (fun i => copy L (lo i) (sample (hi i))) :=
  let q := sampleAccess (ident.right (o:=IU823FO.bit d₁))
  impliesPC (untouchedPC L ident.left.left q.even q.odd.odd)
    (Check.eq (bitPC q.odd.even ident.left) (bitPC q.odd.odd ident.left))

theorem copy_tree : PathClass d₁ (fun T => ∀ i, copy L i T) := by
  let a := ident.succ.add (L.lenPC.ap (L.lenPC.ap ident.left))
  exact PathClass.of_constraints (d:=measureAt L) ((a.add a).add (a.add a))
    (copy_local L) (copyPC L)

def graph (K : Real M) (R X Y : Real M) :=
  (∀ m, live (ticket L R Y m) → maps K (hi (ticket L R Y m)) (sign L R m) X Y) ∧
  ∀ r, untouched L r R Y → lane r X=lane r Y

theorem effective (v : TLe K d₁) : Pool.GraphClass d₁ (graph L K) := by
  have e := (move_tree L v).inter (copy_tree L)
  have b : (fun T => (∀ i, move L K i T) ∧ ∀ i, copy L i T) =
      (fun T => graph L K (evenPart T) (evenPart (oddPart T)) (oddPart (oddPart T))) := by
    funext T
    apply propext
    refine and_congr (imposed L K T) ⟨?_,?_⟩
    · intro h r p
      apply Real.by_bit
      intro i
      rw [lane_bit,lane_bit]
      apply h
      rwa [lo_cp]
    intro h i p
    have q := congrArg (fun t => IU823FO.bit t (hi i)) (h (lo i) p)
    rwa [lane_bit,lane_bit,full_pair] at q
  rwa [b] at e

end Joint

end Slots
end Book
end Visits
end MartinLR.Transfer
