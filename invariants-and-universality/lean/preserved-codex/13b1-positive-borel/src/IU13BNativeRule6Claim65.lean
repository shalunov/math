import IU13BNativeRule6Realization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

/-- At length i the visible argument slots are the tree, the i
ordered pairs from the branch, and the moving ordinal. No condition
on the unused part of the full assignment is imposed. -/
def NativeRule6Tuple (V : ZFCModel.{0}) (Tree f i β g : V.obj) : Prop :=
  V.atPair g V.empty Tree ∧
  (∀ j a, V.mem j i → V.atPair f j a → V.atPair g (V.succ j) (V.ordered j a)) ∧
  V.atPair g (V.succ i) β

private theorem rule6_succ_ordinal {β : V.obj} (o : V.Ordinal β) :
    V.Ordinal (V.succ β) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj
    apply (V.mem_succ _ _).mpr
    rcases (V.mem_succ _ _).mp hi with ib | rfl
    · exact .inl (o.1 _ ib _ hj)
    · exact .inl hj
  · intro i hi
    rcases (V.mem_succ _ _).mp hi with ib | rfl
    · exact o.2.1 _ ib
    · exact o.1
  · intro i j hi hj
    rcases (V.mem_succ _ _).mp hi with ib | rfl <;>
      rcases (V.mem_succ _ _).mp hj with jb | rfl
    · exact o.2.2 _ _ ib jb
    · exact .inr (.inl ib)
    · exact .inr (.inr jb)
    · exact .inl rfl

/-- The same finite branch gives the common initial slots and also
identifies the new pair and the displaced final argument. This works
for internally finite i, including zero. -/
theorem native_rule6_tuple_alignment
    {Tree f i β g h High Low Γ : V.obj}
    (iw : V.mem i V.omega) (fm : V.Map f (V.succ i) Γ)
    (gm : V.Map g V.omega High) (hm : V.Map h V.omega Low)
    (old : NativeRule6Tuple V Tree f i β g)
    (new : NativeRule6Tuple V Tree f (V.succ i) β h) :
    (∀ j, V.mem j (V.succ i) → V.app g j = V.app h j) ∧
    V.app h (V.succ i) = V.ordered i (V.app f i) ∧
    V.app g (V.succ i) = V.app h (V.succ (V.succ i)) := by
  have ii : V.mem i (V.succ i) := (V.mem_succ _ _).mpr (.inr rfl)
  refine ⟨?_,map_at hm (new.2.1 _ _ ii (fm.2 _ ii).2),
    (map_at gm old.2.2).trans (map_at hm new.2.2).symm⟩
  intro j ji
  rcases V.pred _ (V.omega_ord.1 _ (V.laws.infinity.1.2 _ iw) _ ji) with rfl | ⟨z,_,rfl⟩
  · exact (map_at gm old.1).trans (map_at hm new.1).symm
  have zs : V.mem z (V.succ z) := (V.mem_succ _ _).mpr (.inr rfl)
  have zi : V.mem z i := by
    rcases (V.mem_succ _ _).mp ji with lt | eq
    · exact V.omega_ord.2.1 _ iw _ lt _ zs
    · exact eq ▸ zs
  have zi' : V.mem z (V.succ i) := (V.mem_succ _ _).mpr (.inl zi)
  have hit := (fm.2 _ zi').2
  exact (map_at gm (old.2.1 _ _ zi hit)).trans (map_at hm (new.2.1 _ _ zi' hit)).symm

/-- Claim 6.5, Rule 6 only. The old token is the actual subtype at
the dated row l. Its rank is β+3 and the new token's rank is β+1.
The assumption on β is ordinalhood, with successors permitted. -/
theorem native_rule6_claim65_exceeds
    {Tokens Ranks Top Rank Arity Domain Lang Payload Sats Cells Pairs Real E
      lens subtypes p l i k u κ τ β Low High C₀ C₁ T₀ T₁ S₀ S₁ g h Tree f Γ : V.obj}
    (cells : V.Product V.omega Top Cells) (pairs : V.Product Ranks (V.power Cells) Pairs)
    (real : V.Rel Tokens Pairs Real
      (NativeRule6RankRealized V V.omega Rank Arity Lang Payload Sats))
    (ext : V.Rel Tokens Tokens E (NativeActualRankExceeds V Arity Domain Rank Real))
    (lm : V.Map lens p V.omega) (sm : V.Map subtypes p Tokens)
    (len : V.atPair lens l i) (step : k = V.succ i)
    (uu : V.mem u Tokens)
    (uA : V.atPair Arity u (V.succ (V.succ k)))
    (wA : V.atPair Arity (V.app subtypes l) (V.succ (V.succ i)))
    (uD : V.atPair Domain u τ) (wD : V.atPair Domain (V.app subtypes l) κ)
    (lt : V.mem κ τ)
    (oβ : V.Ordinal β) (νr : V.mem (V.succ β) Ranks)
    (ηr : V.mem (V.succ (V.succ (V.succ β))) Ranks)
    (low : V.sub Low Top) (high : V.sub High Top)
    (newRank : V.atPair Rank (V.succ β) Low)
    (oldRank : V.atPair Rank (V.succ (V.succ (V.succ β))) High)
    (wC : V.atPair Lang (V.app subtypes l) C₀) (wT : V.atPair Payload (V.app subtypes l) T₀)
    (oldSat : V.atPair Sats (V.succ (V.succ (V.succ β))) S₀)
    (uC : V.atPair Lang u C₁) (uT : V.atPair Payload u T₁)
    (newSat : V.atPair Sats (V.succ β) S₁)
    (gm : V.Map g V.omega High) (hm : V.Map h V.omega Low)
    (oldTruth : ∀ c, V.mem c T₀ ↔ V.mem c C₀ ∧ V.mem (V.ordered c g) S₀)
    (newTruth : ∀ c, V.mem c T₁ ↔ V.mem c C₁ ∧ V.mem (V.ordered c h) S₁)
    (fm : V.Map f k Γ) (old : NativeRule6Tuple V Tree f i β g)
    (new : NativeRule6Tuple V Tree f k β h) :
    V.atPair E u (V.app subtypes l) := by
  subst k
  obtain ⟨lp,iw⟩ := pair_domain lm len
  obtain ⟨prior,_,last⟩ := native_rule6_tuple_alignment iw fm gm hm old new
  have on := rule6_succ_ordinal oβ
  have oe := rule6_succ_ordinal (rule6_succ_ordinal on)
  exact native_rule6_successor_from_truth cells pairs real ext uu (sm.2 _ lp).1
    (V.laws.infinity.1.2 _ iw) uA wA uD wD lt on oe ((V.mem_succ _ _).mpr (.inr rfl))
    νr ηr low high newRank oldRank wC wT oldSat uC uT newSat gm hm oldTruth newTruth prior last

end IU13B1.RankClock
