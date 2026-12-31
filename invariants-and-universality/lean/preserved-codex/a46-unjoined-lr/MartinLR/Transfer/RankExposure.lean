import MartinLR.Transfer.TrackCount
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

open CDF.Kernel

variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}

theorem known_match (u : Known J O a k c q l z s i T T') (r : N M) :
    Matching J O k c q l z s r i T=Matching J O k c q l z s r i T' := by
  funext j
  rw [Matching,Matching,u.start,u.rank]

theorem known_award (u : Known J O a k c q l z s i T T') (p r m : N M) (sign : Prop) :
    Award J O a k c q l z s p r i m sign T ↔
      ¬Eligible J O k c q l z s r i T' ∨
        sampleRank c q p i T=minim (Matching J O k c q l z s r i T') ∧
        Mesh.Trial.PaidAt (sizeAt J O a k c q l z s i) (span J O.width k) (Rates.invDelta (plan c q).s)
          (function J O a k c q l z s i (track J O k c q l z s r T' i) T')
          (choice J O a k c q l z s i (track J O k c q l z s r T' i) T')
          sign m (refineAt J O a k c q l z s i m T) := by
  simp only [Award,Eligible,choice,u.start,known_match J O u r,u.rule]

theorem award_eq (u : Known J O a k c q l z s i T T')
    (e : sampleRank c q p i T=sampleRank c q p i T')
    (b : refineAt J O a k c q l z s i m T=refineAt J O a k c q l z s i m T')
    (r : N M) (sign : Prop) :
    Award J O a k c q l z s p r i m sign T ↔ Award J O a k c q l z s p r i m sign T' := by
  rw [known_award J O u,e,b];rfl

def hold (p i : N M) := lo i=0 ∧ hi i<p
theorem holdD (p : N M) : LocalPred M (hold p) :=
  fun i => (i.lo.eq (Num.const _)).and (i.hi.lt (Num.const _))

def widthAt (c q : N M) := Allocation.rankBits (plan c q).s

theorem rank_from (c q p i : N M) (T Y : Real M) :
    sampleRank c q p i (fill (hold p) T Y)=sampleRank c q p i Y := by
  apply rank_agree
  intro j _
  rw [Binary.tail_bit,Binary.tail_bit,lane_bit,lane_bit,fill_bit (holdD p),ite_eq_right]
  intro h
  have e := h.2
  rw [hi_cp] at e
  exact nlt (ll (leP _ _) (leP _ _)) e

theorem without_zero (d : Usable J k c (lo x) l z) (w : Branches J k c x t a)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (g : i<n)
    (v : slice J a k c (lo x) l z s i r) : r≠0 := by
  intro h
  exact v.2.2 (below_first J w lim (active_index J d _) (index_positive b g) (.inl h) v.2.1)

theorem refine_eq {G : N M}
    (e : ∀ r j, slice J a k c q l z s i r → r<span J O.width k → j<G →
      IU823FO.bit T (cp r j)=IU823FO.bit T' (cp r j)) :
    Register.encode C.K (slice J a k c q l z s i) (span J O.width k) G T=
      Register.encode C.K (slice J a k c q l z s i) (span J O.width k) G T' := by
  have d : LocalPred M (slice J a k c q l z s i) := sliceD J _ _ _ _ _ _ _ _
  apply Register.pack_eq
  intro r b j h
  obtain ⟨v,t,_⟩ := Register.locate C.order d b
  rw [lane_bit,lane_bit,Register.extract_bit _ d,Register.extract_bit _ d,lo_cp,hi_cp]
  exact e _ _ v t h

theorem refine_from (d : Usable J k c (lo x) l z) (w : Branches J k c x t a)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (g : i<n)
    (p m : N M) (T Y : Real M) :
    refineAt J O a k c (lo x) l z s i m (fill (hold p) T Y)=
      refineAt J O a k c (lo x) l z s i m Y := by
  apply refine_eq J O
  intro r j u _ _
  rw [fill_bit (holdD p),ite_eq_right]
  exact fun z => without_zero J d w lim b g u ((lo_cp r j).symm.trans z.1)

def omitted (a : Fn M) (k c q l z s p i m : N M) (Y Y' : Real M) (L : N M) :=
  Register.off (slice J a k c q l z s i) (span J O.width k) (span J O.width k+m)
    (digitAt c q p i) (widthAt c q) Y Y' L

theorem remember (u : span J O.width k≤p) (e : span J O.width k≤h)
    (g : omitted J O a k c q l z s p i m T T' h) (X : Real M) :
    Saved J O a k c q l z s i (fill (hold p) X T) (fill (hold p) X T') := by
  intro r b _ t
  rw [fill_bit (holdD p),fill_bit (holdD p)]
  split
  · rfl
  apply g _ (tll b e)
  rintro (f|f)
  · exact nlt (ll (ll u (leP _ _)) f.2.1) (llt (ll (cpR _ _) (.inl (full_pair _))) b)
  exact f.1.2.2 t

end Book
end Visits
end MartinLR.Transfer
