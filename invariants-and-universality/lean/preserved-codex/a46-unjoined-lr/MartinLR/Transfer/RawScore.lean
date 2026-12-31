import MartinLR.Transfer.ExcludeFirst
import MartinLR.Transfer.Refine
import MartinLR.Grid.Reservation

/-! Encode the score of a full scheduler table with the common
denominator cleared. Only the conditional resampling changes at a cut. -/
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


open MartinLR.Grid MartinLR.Hyp RR.Internal.Listing.Lottery.Shift.Energy
namespace Codes
variable {K x y D : Real M} {i j β m n t u r a b : N M} {c : Coins m}
variable {F : Real M → N M} {V : Real M → Real M → N M}


def raw (c : Coins m) (t : N M) (F : Real M → N M) :=
  cp c.width (cp c.list (cp t (tab (S (lastWord c.width)) (fun w => F (sample w)))))

theorem raw_valid (c : Coins m) (t : N M) (F : Real M → N M) : valid (raw c t F) := by
  simp only [raw,valid,lo_cp,hi_cp,GoodList]
  rw [←Successor.coin_size c]
  exact c.full

theorem raw_table (d : Measured F) (l : Window c.width F) (t : N M) :
    table (raw c t F)=F := by
  have u : Inside (fun w => F (sample w)) :=
    graph_exists (d (sampleD (Num.norm (V.root M))))
  funext x
  simp only [raw,table,lo_cp,hi_cp]
  rw [look_tab u (ltS.mpr (level_le _ _ ⟨x,rfl⟩))]
  exact (l _ _ (agreeCyl (sample_mem _))).symm

theorem raw_score (d : Measured F) (l : Window c.width F) (t : N M) (P : N M → Prop)
    (x : Real M) : value P (raw c t F) x=Schedule.score c P F x := by
  unfold value
  rw [raw_table d l]
  simp only [raw,lo_cp,hi_cp,←Successor.coin_size c]
  rfl

theorem prior_eq (h : Full K) (i : N M) :
    Successor.prior (Hierarchy.order h) i=Schedule.Cut.mask K (S i) :=
  funext fun _ => propext Schedule.Cut.before.symm

theorem through_eq (h : Full K) (p : Schedule.Cut.Last K β i) :
    Successor.through (Hierarchy.order h) i=Schedule.Cut.mask K β := by
  funext j
  unfold Successor.through
  rw [prior_eq]
  exact propext (or_comm.trans (Schedule.Cut.last_spec h p _).symm)

theorem rescale (c : Coins m) {P : N M → Prop} (p : LocalPred M P)
    (d : Measured F) (r : N M) (x : Real M) :
    Schedule.score c P (fun z => pow r*F z) x=pow r*Schedule.score c P F x :=
  sum_lmul _ (measured_in c (F:=fun y => F (fill P x y))
    (fun y => d (fillD p (RV.const _) y))) _

theorem scale_rate (r u s : N M) :
    stretch (pow r*u) s=pow (r+s)*u := by
  rw [←CDF.Steps.scale,powPlus]
  grind

theorem weaker (i j r u : N M) :
    stretch (pow r*u) (rate i j) ≤ pow (r+rate i (S j))*u := by
  rw [scale_rate]
  apply mul_rle
  apply RR.Internal.Radius.pow_mono
  exact monoR _ (monoR _ (sum_mono (sum_mono (le_of_lt (next _)) (le_of_lt (next _)))
    (sum_mono (le_of_lt (next _)) (le_of_lt (next _)))))

theorem scheduler_defect (h : Full K) (p : Schedule.Cut.Last K β j)
    (d : Measured F) (l : Window c.width F)
    (failed : t < pow r*Schedule.score c (Schedule.Cut.mask K β) F x)
    (succeeded : pow (r+rate i (S j))*Schedule.score c (Schedule.Cut.mask K (S j)) F x ≤ t) :
    Miss (Hierarchy.order h) i j (raw c t (fun y => pow r*F y)) x := by
  have u : Measured (fun y => pow r*F y) := fun y => timesD (Num.const _) (d y)
  have v : Window c.width (fun y => pow r*F y) :=
    fun _ _ a => congrArg (fun z => pow r*z) (l _ _ a)
  refine ⟨raw_valid _ _ _,?_,?_⟩
  · rw [prior_eq,raw_score u v,rescale c (Schedule.Cut.maskD _ _) d]
    simp only [threshold,raw,lo_cp,hi_cp]
    exact ll (weaker _ _ _ _) succeeded
  rw [through_eq h p,raw_score u v,rescale c (Schedule.Cut.maskD _ _) d]
  simp only [threshold,raw,lo_cp,hi_cp]
  exact failed

end Codes
end MartinLR.Transfer
