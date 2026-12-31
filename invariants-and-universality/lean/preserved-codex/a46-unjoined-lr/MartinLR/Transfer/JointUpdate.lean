import MartinLR.Transfer.JointRead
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

def impose (K : Real M) (m z k : N M) (R X Y : Real M) :=
  let w := ticket L R Y m
  live w ∧ hi w=z → cell K z (sign L R m) k X Y

def move (K : Real M) (i : N M) (A : Real M) :=
  impose L K (lo i) (lo (hi i)) (hi (hi i))
    (evenPart A) (evenPart (oddPart A)) (oddPart (oddPart A))

def extent (K : Real M) (i : N M) :=
  ev (ev (S (L.pos (lo i)) + radius K (lo (hi i)) (hi (hi i))))

theorem move_local (K : Real M) (i : N M) : Local (extent L K i) (move L K i) := by
  intro A B h t
  obtain ⟨a,b⟩ := split_agree h
  obtain ⟨r,s⟩ := split_agree b
  let m := lo i
  let u := L.pos m
  let g := radius K (lo (hi i)) (hi (hi i))
  have l : L.len m≤S u+g := ll (le_of_lt (L.before _)) (ll (le_of_lt (IU823FO.next _)) (leP _ _))
  have y := ticket_local L (m:=m) (a.mono (ll l (leP _ _))) (s.mono l)
  have v : sign L (evenPart A) m=sign L (evenPart B) m :=
    a _ (tll (IU823FO.next _) (ll (leP _ _) (leP _ _)))
  intro w
  exact cell_local (r.mono (leQ _ _)) (s.mono (leQ _ _))
    (v ▸ t (by rwa [y]))

theorem livePC (t : Computes o a) : Check o (fun i => live (a i)) :=
  (Check.eq t.left (kon 0)).neg

theorem impliesPC {P Q : N M → Prop} (a : Check o P) (b : Check o Q) :
    Check o (fun i => P i → Q i) :=
  (a.both b.neg).neg.congr fun _ => ⟨fun e h => not_not.mp (fun t => e ⟨h,t⟩),fun h e => e.2 (h e.1)⟩

theorem movePC (v : TLe K d₁) :
    Check (IU823FO.bit d₁) (fun i => move L K (lo i) (sample (hi i))) :=
  let q := sampleAccess (ident.right (o:=IU823FO.bit d₁))
  let a := ident.left.left (o:=IU823FO.bit d₁)
  let b := ident.left.right.left (o:=IU823FO.bit d₁)
  let w := ticketPC L q.even q.odd.odd a
  impliesPC ((livePC w).both (Check.eq w.right b))
    (cellPC v b (signPC L q.even a) ident.left.right.right q.odd.even q.odd.odd)

theorem move_tree (v : TLe K d₁) :
    PathClass d₁ (fun T => ∀ i, move L K i T) := by
  let a := ((L.posPC.ap ident.left).succ).add (radiusPC v ident.right.left ident.right.right)
  exact PathClass.of_constraints (d:=extent L K) ((a.add a).add (a.add a))
    (move_local L K) (movePC L v)

theorem imposed (K : Real M) (A : Real M) :
    (∀ i, move L K i A) ↔ ∀ m,
      live (ticket L (evenPart A) (oddPart (oddPart A)) m) →
        maps K (hi (ticket L (evenPart A) (oddPart (oddPart A)) m)) (sign L (evenPart A) m)
          (evenPart (oddPart A)) (oddPart (oddPart A)) := by
  constructor
  · intro h m b
    apply maps_iff.mpr
    intro k
    let z := hi (ticket L (evenPart A) (oddPart (oddPart A)) m)
    have t := h (cp m (cp z k))
    simp only [move,lo_cp,hi_cp] at t
    exact t ⟨b,rfl⟩
  intro h i e
  rw [←e.2]
  exact maps_iff.mp (h _ e.1) _

end Joint

end Slots
end Book
end Visits
end MartinLR.Transfer
