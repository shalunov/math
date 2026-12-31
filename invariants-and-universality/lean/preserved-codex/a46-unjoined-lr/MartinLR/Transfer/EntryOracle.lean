import MartinLR.Transfer.Number

/-! The eligibility test uses the unclipped stack, collision,
draw, and every chunk's active-child check. -/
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

def Picked (T : Real M) (q j l z : N M) :=
  (plan (nodeID J q) q).Selected (roll J O T q) j l z

theorem entry_iff :
    Entry J O T q j l z ↔ Eligible J q ∧
      Processed (Occupation J (roll J O T)) (stack J q) ∧
      Picked J O T q j l z ∧ Allocation.Ready J (root J q) (nodeID J q) q l z := by
  constructor
  · intro h
    have s := h.2.chosen
    have u := h.2.ready
    rw [(from_args J h.1).1] at s u
    exact ⟨⟨h.1,h.2.visit,h.2.lim⟩,h.2.free,s,u.2.2⟩
  rintro ⟨⟨h,w,b⟩,a,p,r⟩
  refine ⟨h,⟨w,a,b,?_,?_⟩⟩
  · rw [(from_args J h).1];exact p
  rw [(from_args J h).1]; exact ⟨p.2.2.1,p.2.2.2.1,r⟩

include y' in
theorem entryPC (v₀ : Computes C.o a) (q : Computes C.o b) (j : Computes C.o f)
    (l : Computes C.o g) (z : Computes C.o K') :
    Check C.o (fun i => Entry J O (sample (a i)) (b i) (f i) (g i) (K' i)) := by
  let c := (nodePC J).ap q
  let d := geometryPC c q
  let t := (configPC J).right.right.right.ap q
  let v := rollPC J O y' v₀ q
  let e := trialsPC c q
  have w := (d.collision e v).neg.both ((Check.lt j e).both (d.pick (v.look j) l z))
  exact ((eligiblePC J q).both ((processedPC J O y' v₀ t).both
    (w.both (Allocation.readyPC J ((pointPC J).left.ap q) c q l z)))).congr
    (fun _ => (entry_iff J O).symm)

def ActionAt (T : Real M) (m q j l z i : N M) :=
  Entry J O T q j l z ∧ i<lanesAt J q ∧ pos J q l z i=m

theorem unique (h : ActionAt J O T m q j l z i)
    (p : ActionAt J O T m n j' l' z' i') :
    q=n ∧ j=j' ∧ l=l' ∧ z=z' ∧ i=i' := by
  obtain ⟨b,g⟩ := equal J (allocate J O h.1 (le_of_lt h.2.1))
    (allocate J O p.1 (le_of_lt p.2.1)) (h.2.2.trans p.2.2.symm)
  obtain ⟨_,_,e,_,v,d,w⟩ := same_marker J O h.1.2 p.1.2 b
  exact ⟨(from_args J h.1.1).1.symm.trans ((congrArg lo e).trans (from_args J p.1.1).1),v,d,w,g⟩

theorem before_position (h : ActionAt J O T m q j l z i) : q<m :=
  tll (early J O h.1) (ll (lower J _ _) (.inl h.2.2))

def happens (T : Real M) (m : N M) :=
  ∃ q j l z i, ActionAt J O T m q j l z i

include y' in
theorem actionPC (v₀ : Computes C.o a) (m : Computes C.o W') (q : Computes C.o b)
    (j : Computes C.o f) (l : Computes C.o g) (z : Computes C.o K') (i : Computes C.o L') :
    Check C.o (fun r => ActionAt J O (sample (a r)) (W' r) (b r) (f r) (g r) (K' r) (L' r)) :=
  (entryPC J O y' v₀ q j l z).both
    ((Check.lt i ((lanesPC J).ap q)).both (Check.eq (posPC J q l z i) m))

include y' in
theorem happensPC (v₀ : Computes C.o a) (m : Computes C.o W') :
    Check C.o (fun r => happens J O (sample (a r)) (W' r)) := by
  let L := layoutAt J
  have d : Check C.o (fun r => ∃ q, q<W' r ∧ ∃ j, j<blocks J q ∧
      ∃ l, l<(L q).depth ∧ ∃ z, z<(L q).count (S l) ∧
      ∃ i, i<lanesAt J q ∧ ActionAt J O (sample (a r)) (W' r) q j l z i) := by
    apply checkSome _ m
    apply checkSome _ ((blocksPC J).ap ident.right)
    let w := geometryPC ((nodePC J).ap ident.left.right) ident.left.right
    apply checkSome _ w.depth
    apply checkSome _ (w.up.count ident.right.succ)
    apply checkSome _ ((lanesPC J).ap ident.left.left.left.right)
    exact actionPC J O y' (v₀.ap ident.left.left.left.left.left)
      (m.ap ident.left.left.left.left.left) ident.left.left.left.left.right
      ident.left.left.left.right ident.left.left.right ident.left.right ident.right
  apply d.congr
  intro r
  refine ⟨fun ⟨q,_,j,_,l,_,z,_,i,_,h⟩ => ⟨q,j,l,z,i,h⟩,?_⟩
  rintro ⟨q,j,l,z,i,h⟩
  have w := ((entry_iff J O).mp h.1).2.2.1
  exact ⟨q,before_position J O h,j,w.2.1,l,w.2.2.1,z,w.2.2.2.1,i,h.2.1,h⟩

end Slots
end Book
end Visits
end MartinLR.Transfer
