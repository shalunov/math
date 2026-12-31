import MartinLR.Transfer.BetweenRoots

/-! The two child markers of an actionable interval. Its first marker
is the first child of the first chunk and the last is the first child
of the final chunk. Every comparison finishes before the latter. -/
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


def opening (c q l z : N M) := indexAt c q l z 1
def closing (c q l z : N M) := indexAt c q l z (fan c q)

theorem first_index (c q l z p : N M) : opening c q l z≤indexAt c q l z p := by
  have f : Chunks.slot (fan c q) 1=0 := by
    rw [Chunks.slot,show pred (1:N M)=0 from pred_s _,ite_eq_left (fan_pos _ _)]
  exact mul_rle (monoR _ (ll (.inl f) (zle _))) _

theorem width_bounds (a : opening c q l z≤i) (b : i≤closing c q l z) :
    ∃ j, j<(plan c q).layout.width (S l) ∧ i=z*(plan c q).layout.width (S l)+j := by
  let L := (plan c q).layout
  let f := fan c q
  let m := chunk c q l
  have e : L.width (S l)=f*m := L.widthS _
  have y : z*L.width (S l)≤i := by
    rw [e,show z*(f*m)=z*f*m by grind]
    exact ll (mul_rle (leP _ _) _) a
  obtain ⟨j,u⟩ := apart y
  rw [plus_eq] at u
  refine ⟨j,?_,u⟩
  have g := ll (.inl u.symm) b
  rw [closing,indexAt,position,serial] at g
  change z*L.width (S l)+j≤(z*f+Chunks.slot f f)*m at g
  rw [e,show z*(f*m)=z*f*m by grind,
    show (z*f+Chunks.slot f f)*m=z*f*m+Chunks.slot f f*m by grind] at g
  rw [e]
  exact llt (drop_add g) (mul_rlt (slot_lt (fan_pos _ _) _) (chunk_pos _ _ _))

theorem strict_end (b : Spaced s n (Chunks.offset c q)) (e : i<n) :
    Spacing.endAt s (S i)<fan c q := by
  let a := Chunks.offset c q
  have h := mul_rle (Sle.mpr e) (radius s+radius s)
  have r := b.room
  have y := b.bound
  simp only [←Counting.mul_eq,Limit.mul_bridge] at r y
  have g := llt (monoR (hi s) (ll h r)) (show hi s+a<2*a+a by
    rw [←plus_eq,comm (hi s),←plus_eq,comm (2*a)]; exact strictR _ y)
  rw [Chunks.arity,Spacing.endAt]
  simp only [←Counting.mul_eq,Limit.mul_bridge]
  apply tll g
  rw [show 4*a=2*a+a+a by grind]
  exact leP _ _

theorem before_close (b : Spaced s n (Chunks.offset c q)) (e : i<n) :
    endTrial c q l z s i ≤ closing c q l z := by
  have p : 0<Spacing.endAt s (S i) := tll (pow_pos _) (ll (leP _ _) (b.base _))
  exact mul_rle (Sle.mpr (strictR _ (slot_strict p (strict_end b e) (refl _)))) _

structure Ticket (T : Real M) (k c x t j l z : N M) : Prop where
  visit : AtCall J k c x t
  free : Processed (Occupation J (roll J O T)) t
  lim : Cut.Limit C.K (cutOf c)
  chosen : (plan c (lo x)).Selected (roll J O T (lo x)) j l z
  ready : Usable J k c (lo x) l z

theorem ticket (e : Selected J O D T k c x t j l z) : Ticket J O T k c x t j l z :=
  ⟨e.1.1,e.1.2.1,e.1.2.2.1,e.2.1,usable J O e⟩

theorem covered (e : Ticket J O T k c x t j l z)
    (a : opening c (lo x) l z≤i) (b : i≤closing c (lo x) l z) :
    (plan c (lo x)).layout.Covers (look (roll J O T (lo x)) j) i :=
  ⟨l,z,e.chosen.2.2,width_bounds a b⟩

theorem occupied (e : Ticket J O T k c x t j l z)
    (a : opening c (lo x) l z≤i) (b : i≤closing c (lo x) l z) :
    Occupation J (roll J O T) (cp (lo x) i) := by
  rw [Occupation,lo_cp,hi_cp,layoutAt,blocks,node_id J e.visit]
  exact ⟨e.chosen.1,j,e.chosen.2.1,covered J O e a b⟩

end Book
end Visits
end MartinLR.Transfer
