import MartinLR.Transfer.WindowMarker

/-! Different retained intervals of processed groups do not
interleave. The proof uses collision rejection on the real draws and
the stack barrier for distinct groups. -/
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

def marker (k c x t l z : N M) :=
  lo (branch J k c x t (opening c (lo x) l z))

def release (k c x t l z : N M) :=
  lo (branch J k c x t (closing c (lo x) l z))

theorem spans (v : Ticket J O T k c x t j l z) :
    lo x<marker J k c x t l z ∧ marker J k c x t l z≤release J k c x t l z := by
  let p := branch_ok J v.visit v.lim
  have a := active_index J v.ready 1
  refine ⟨(p _ a).1,?_⟩
  rcases first_index c (lo x) l z (fan c (lo x)) with b|b
  · exact .inl (by rw [marker,release,b];rfl)
  exact .inr (Guard.reverse_siblings J v.visit p a (active_index J v.ready _) b)

theorem at_same (a : AtCall J k c x t) (b : AtCall J k' c' x' t') (w : lo x=lo x') :
    k=k' ∧ c=c' ∧ x=x' ∧ t=t' := by
  obtain ⟨i,g⟩ := a.1
  obtain ⟨j,h⟩ := b.1
  have v := asVisit J g
  rw [w] at v
  obtain ⟨rfl,rfl⟩ := v.unique (asVisit J h)
  have u := g.symm.trans h
  refine ⟨rfl,?_,?_,?_⟩
  · simpa only [nodeAt,visit,hi_cp,lo_cp] using congrArg nodeAt u
  · simpa only [dataAt,visit,hi_cp,lo_cp] using congrArg dataAt u
  simpa only [trail,visit,hi_cp] using congrArg trail u

theorem same_draw (v : Ticket J O T k c x t j l z)
    (v' : Ticket J O T k c x t j' l' z')
    (a : opening c (lo x) l z≤i) (b : i≤closing c (lo x) l z)
    (a' : opening c (lo x) l' z'≤i) (b' : i≤closing c (lo x) l' z') :
    j=j' ∧ l=l' ∧ z=z' := by
  have w := (plan c (lo x)).layout.disjoint v.chosen.1 v.chosen.2.1 v'.chosen.2.1
    (covered J O v a b) (covered J O v' a' b')
  subst j'
  exact ⟨rfl,Allocation.unique_pick v.chosen.2.2 v'.chosen.2.2⟩

theorem same_marker (v : Ticket J O T k c x t j l z)
    (v' : Ticket J O T k' c' x' t' j' l' z')
    (m : marker J k c x t l z=marker J k' c' x' t' l' z') :
    k=k' ∧ c=c' ∧ x=x' ∧ t=t' ∧ j=j' ∧ l=l' ∧ z=z' := by
  let a := opening c (lo x) l z
  let b := opening c' (lo x') l' z'
  have d := (branch_ok J v.visit v.lim a (active_index J v.ready _)).2
  have e := (branch_ok J v'.visit v'.lim b (active_index J v'.ready _)).2
  have f := (at_same J d e m).2.2.2
  have p := congrArg (fun v => hi (lo (hi v))) f
  simp only [stackAt,Walk.push,frame,hi_cp,lo_cp] at p
  have g := congrArg lo p
  simp only [lo_cp] at g
  have h := congrArg hi p
  simp only [hi_cp] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := at_same J v.visit v'.visit g
  exact ⟨rfl,rfl,rfl,rfl,same_draw J O v v' (refl _)
    (first_index _ _ _ _ _) (.inl h.symm) (ll (.inl h) (first_index _ _ _ _ _))⟩

theorem no_interleave (v : Ticket J O T k c x t j l z)
    (v' : Ticket J O T k' c' x' t' j' l' z')
    (m : marker J k c x t l z<marker J k' c' x' t' l' z') :
    release J k c x t l z≤marker J k' c' x' t' l' z' := by
  apply (total _ _).resolve_right
  intro r
  obtain ⟨_,q,a,b⟩ := Guard.barrier J v.visit (branch_ok J v.visit v.lim)
    (active_index J v.ready 1) (active_index J v.ready (fan c (lo x)))
    (fun _ h l => occupied J O v h l) v'.free (branch_ok J v'.visit v'.lim)
    (active_index J v'.ready 1) m r
  obtain ⟨rfl,rfl,rfl,rfl⟩ := at_same J v.visit v'.visit q
  obtain ⟨rfl,rfl,rfl⟩ := same_draw J O v v' a b (refl _) (first_index _ _ _ _ _)
  exact ir _ m

end Book
end Visits
end MartinLR.Transfer
