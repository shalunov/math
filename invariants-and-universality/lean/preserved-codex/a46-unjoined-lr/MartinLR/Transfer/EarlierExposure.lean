import MartinLR.Transfer.RankExposure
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

structure Ample (k c q p n m h : N M) : Prop where
  late : span J O.width k≤p
  array : cp (span J O.width k) (span J O.width k+m)≤h
  ranks : cp 0 (digitAt c q p n)≤h

theorem ample_ranks (u : cp 0 (digitAt c q p n)≤h) (e : i<n) :
    cp 0 (digitAt c q p i + widthAt c q)≤h := by
  have t : digitAt c q p i + widthAt c q ≤ digitAt c q p n := by
    have d := monoR p (mul_rle (Sle.mpr e) (widthAt c q))
    rw [succ_add] at d
    apply ll _ d
    exact .inl (by unfold digitAt widthAt; simp only [plus_eq];grind)
  rcases t with g|g
  · rw [g];exact u
  exact ll (le_of_lt (cp_lt (strictR _ g))) u

theorem prior_rank (d : Usable J k c (lo x) l z) (w : Branches J k c x t a)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (g : j<n)
    (y : i<j) (u : Ample J O k c (lo x) p n m h)
    (e : omitted J O a k c (lo x) l z s p j m T T' h) :
    sampleRank c (lo x) p i T=sampleRank c (lo x) p i T' := by
  apply rank_agree
  intro t l
  rw [Binary.tail_bit,Binary.tail_bit,lane_bit,lane_bit]
  apply e
  · exact tll (cp_lt (strictR 0 (strictR _ l))) (ample_ranks u.ranks (IU823FO.trans y g))
  rintro (f|f)
  · have v := f.2.1
    rw [hi_cp] at v
    have m := strictR p (index_lt y l)
    apply nlt v
    apply llt _ m
    exact .inl (by unfold digitAt; simp only [plus_eq];grind)
  have z := f.1
  rw [lo_cp] at z
  exact without_zero J d w lim b g z rfl

include eq

theorem prior_array (d : Usable J k c (lo x) l z) (w : Branches J k c x t a)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (g : j<n)
    (y : i<j) (u : Ample J O k c (lo x) p n m h)
    (e : omitted J O a k c (lo x) l z s p j m T T' h) :
    refineAt J O a k c (lo x) l z s i m T=refineAt J O a k c (lo x) l z s i m T' := by
  apply refine_eq J O
  intro r j' v a' b'
  apply e
  · exact tll (cp_lt (tll (strictR _ b') (monoL _ (le_of_lt a')))) u.array
  rintro (f|f)
  · exact without_zero J d w lim b (IU823FO.trans y g) v ((lo_cp _ _).symm.trans f.1)
  have l := f.1
  rw [lo_cp] at l
  exact l.2.2 (previous_below J eq w lim (active_index J d _) (index_positive b g)
    (Used.up J (ordered_slots b y g) v.1) v.2.1)

theorem prior_award (d : Usable J k c (lo x) l z) (w : Branches J k c x t a) (a' : Inside a)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (g : j<n)
    (y : i<j) (u : Ample J (J.observer B v v' y') k c (lo x) p n m h)
    (e : omitted J (J.observer B v v' y') a k c (lo x) l z s p j m T T' h)
    (X₀ : Real M) (r : N M) (sign : Prop) :
    let O := J.observer B v v' y'
    Award J O a k c (lo x) l z s p r i m sign (fill (hold p) X₀ T) ↔
      Award J O a k c (lo x) l z s p r i m sign (fill (hold p) X₀ T') := by
  intro O
  have f := remember J O u.late (ll (cpL _ _) u.array) e X₀
  have m := saved_prior J O eq d w lim b g (le_of_lt y) f
  apply award_eq J O (saved_info J v v' y' eq d w a' lim b (IU823FO.trans y g) m)
  · rw [rank_from,rank_from]
    exact prior_rank J O d w lim b g y u e
  rw [refine_from J O d w lim b (IU823FO.trans y g),refine_from J O d w lim b (IU823FO.trans y g)]
  exact prior_array J O eq d w lim b g y u e

end Book
end Visits
end MartinLR.Transfer
