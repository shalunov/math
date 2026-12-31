import MartinLR.Transfer.FreshGate
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

theorem initial (n : N M) : Card (fun i => i<n) n := by
  have t : Inside (fun i : N M => i) := graph_exists (Num.norm (V.root M))
  exact ⟨graphOf (fun i => i),by
    rw [t.graph.fun_eq]
    exact ⟨fun _ _ _ _ e => e,fun x => ⟨fun h => ⟨x,h,rfl⟩,fun ⟨_,l,e⟩ => e ▸ l⟩⟩⟩

theorem strict_subset (d : LocalPred M U) (e : LocalPred M W)
    (a : i<n) (p : ¬U i) (q : W i) (s : ∀ j, U j → W j) :
    tally U n<tally W n := by
  have v : Card (fun j => j=i) 1 := Card.one (a:=i) (fun _ => Iff.rfl)
  have z := (tally_card d n).add (T:=fun j => U j ∧ j<n ∨ j=i) v
    (fun _ h r => p (r ▸ h.1)) (fun _ => Iff.rfl)
  have l := z.subset (tally_card e n) (fun j t => by
    rcases t with ⟨h,l⟩|rfl
    · exact ⟨s _ h,l⟩
    exact ⟨q,a⟩)
  rw [plus_eq,←succ_add] at l
  exact Sle.mp l

theorem onto (d : LocalPred M U) (a : Inside f)
    (b : ∀ j, U j → j<n → f j<tally U n)
    (e : ∀ i j, U i → U j → i<n → j<n → f i=f j → i=j)
    (l : i<tally U n) : ∃ j, U j ∧ j<n ∧ f j=i := by
  apply Classical.byContradiction
  intro no
  let W := fun j => j≠i
  have w : LocalPred M W := fun j => (j.eq (Num.const _)).neg
  have t : LocalPred M (fun _ => True) :=
    fun j => (j.eq j).congr (fun _ => iff_of_true rfl trivial)
  have z := strict_subset w t l (fun h => h rfl) trivial (fun _ _ => trivial)
  have r := (tally_card (P:=fun _ => True) t (tally U n)).subset (initial _) (fun _ g => g.2)
  exact nlt ((tally_card d n).le (tally_card w (tally U n)) a
    (fun j h => ⟨fun g => no ⟨j,h.1,h.2,g⟩,b _ h.1 h.2⟩)
    (fun i j h v => e i j h.1 v.1 h.2 v.2)) (tll z r)

def place (K : Real M) (U : N M → Prop) (n r : N M) :=
  tally (fun i => U i ∧ Hyp.Lt K i r) n

def row (K : Real M) (U : N M → Prop) (n i : N M) :=
  minim (fun j => U j ∧ j<n ∧ place K U n j=i)

theorem placeIn (K : Real M) (d : LocalPred M U) (n) : Inside (place K U n) :=
  let i := Num.norm (V.root M)
  let j := Num.norm (V.last (base M))
  graph_exists (tallyD (P:=fun z x => U x ∧ Hyp.Lt K x (asN M z))
    ((d j).and (Hyp.ltD (RV.const _) j i.up)) (Num.const _))

theorem predD (K : Real M) (d : LocalPred M U) (r : N M) :
    LocalPred M (fun j => U j ∧ Hyp.Lt K j r) :=
  fun j => (d j).and (Hyp.ltD (RV.const _) j (Num.const _))

theorem bounded (v : Full K) (d : LocalPred M U) (p : U i) (b : i<n) :
    place K U n i<tally U n :=
  strict_subset (predD K d i) d b (fun x => v.1.1.2.1 _ x.2) p (fun _ h => h.1)

theorem strict (v : Full K) (d : LocalPred M U) (p : U i) (b : i<n)
    (l : Hyp.Lt K i j) : place K U n i < place K U n j :=
  strict_subset (predD K d i) (predD K d j) b (fun x => v.1.1.2.1 _ x.2) ⟨p,l⟩
    (fun _ h => ⟨h.1,Cut.lt_trans v h.2 l⟩)

theorem inj (v : Full K) (d : LocalPred M U) (p : U i) (q : U j) (b : i<n) (c : j<n)
    (e : place K U n i=place K U n j) : i=j := by
  rcases Cut.linear v i j with r|r|r
  · exact r
  · exact (ne_of_lt (strict v d p b r) e).elim
  exact (ne_of_lt (strict v d q c r) e.symm).elim

theorem rowIn (K : Real M) (d : LocalPred M U) (n) : Inside (row K U n) :=
  let j := Num.norm (V.last (base M))
  graph_exists (minD (P:=fun z x => U x ∧ x<n ∧ place K U n x=asN M z)
    ((d j).and ((j.lt (Num.const _)).and
      (((FnV.fixed (placeIn K d n)).call j).eq (Num.norm (V.root M)).up))))

theorem locate (v : Full K) (d : LocalPred M U) (b : i<tally U n) :
    U (row K U n i) ∧ row K U n i<n ∧ place K U n (row K U n i)=i :=
  (min_spec (fun j => (d j).and ((j.lt (Num.const _)).and
    (((FnV.fixed (placeIn K d n)).call j).eq (Num.const _))))
    (onto d (placeIn K d n) (fun _ => bounded v d) (fun _ _ => inj v d) b)).1

theorem recover (v : Full K) (d : LocalPred M U) (p : U i) (b : i<n) :
    row K U n (place K U n i)=i := by
  obtain ⟨a,r,e⟩ := locate v d (bounded v d p b)
  exact inj v d a p r b e

theorem ordered (v : Full K) (d : LocalPred M U) (b : i<j) (c : j<tally U n) :
    Hyp.Lt K (row K U n i) (row K U n j) := by
  obtain ⟨a,l,x⟩ := locate v d (IU823FO.trans b c)
  obtain ⟨e,r,y⟩ := locate v d c
  rcases Cut.linear v (row K U n i) (row K U n j) with z|z|z
  · rw [z,y] at x
    exact (ne_of_lt b x.symm).elim
  · exact z
  exact (nlt (le_of_lt b) (by rw [←x,←y];exact strict v d e r z)).elim

end Register
end MartinLR.Transfer

