import MartinLR.Transfer.Erased
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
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

variable {i' j' : N M}

theorem supported (a : portion J k c q i j ≠ 0) :
    InPart c q i ((J.board k).depth j) ((J.board k).left j) := by
  rw [portion_eq] at a
  exact Classical.byContradiction (fun h => a (ite_eq_right h))

theorem earlier_leaf (r : j'<J.last k)
    (a : portion J k c q i j ≠ 0) (b : portion J k c q i' j' ≠ 0) (l : i'<i) : j'<j := by
  have g := earlier_trans (supported J b).2
    (earlier_trans (stretch_mono _ (split_before _ _ _ _ l)) (supported J a).1)
  rcases total j j' with (e|e)|e
  · subst j'
    exact (nlt g (stretch_lt _ (IU823FO.next _))).elim
  · have t := ((J.known (le_of_lt r)).2.2.2.2.2 j e).1
    have d := earlier_trans t (earlier_trans (stretch_mono _ (le_of_lt (IU823FO.next _))) g)
    exact (nlt d (stretch_lt _ (IU823FO.next _))).elim
  exact e

theorem cap_sum (v : AtCall J k c x t) (u : Cut.Limit C.K (cutOf c))
    (D T : Real M) (i β : N M) :
    resampled J O D T k c (lo x) i β ≤ R J k c (lo x)*Q J O k := by
  have a : Inside (portion J k c (lo x) i) :=
    graph_exists (portionD J k c (lo x) (Num.const _) (Num.norm (V.root M)))
  apply ll _ (mul_rle (amount_part J v u i) (Q J O k))
  rw [←sum_rmul a]
  exact sigma_mono (termIn J O D T k c (lo x) i β) (fnProd a (inside_const _))
    (fun _ _ => mul_lle _ (word_small J O _ _ _ _ _))

def MonotoneLengths (k : N M) :=
  ∀ i j, i<j → j<J.last k → lengthAt J O k i ≤ lengthAt J O k j

theorem ordered (H : Catalogue w) (u : TLe (join w X) Y) (a : TLe A₀ Y)
    (y : C.o=IU823FO.bit Y) (k : N M) : MonotoneLengths J (J.observer H u a y) k := by
  intro i j p q
  unfold lengthAt
  rw [(J.header_values u a y H (le_of_lt (IU823FO.trans p q))).1,
    (J.header_values u a y H (le_of_lt q)).1]
  exact le_of_lt (J.longer p (le_of_lt q))

theorem resampled_prefix (h : MonotoneLengths J O k) (p : j<J.last k)
    (a : portion J k c q i j ≠ 0) (l : i'<i)
    (d : Agree D D' (lengthAt J O k j)) (T : Real M) (β : N M) :
    resampled J O D T k c q i' β=resampled J O D' T k c q i' β := by
  apply sigma_eq (termIn J O _ _ _ _ _ _ _) (termIn J O _ _ _ _ _ _ _)
  intro r t
  by_cases w : portion J k c q i' r=0
  · rw [w]; grind
  rw [cyl_eq (d.mono (h _ _ (earlier_leaf J t a w l) p))]

theorem erased_prefix (h : MonotoneLengths J O k) (p : j<J.last k)
    (v : portion J k c q i j ≠ 0) (l : i'<i)
    (d : Agree D D' (lengthAt J O k j)) (T : Real M) (a : Fn M) :
    erased J O a D T k c q i'=erased J O a D' T k c q i' := by
  unfold erased ownMass
  simp only [resampled_prefix J O h p v l d T]

end Visits
end MartinLR.Transfer
