import IUEndJointColorTailReflection1872
import IUPrintedLimitTransferLocationsStock

universe u
namespace InvariantsUniversality.Chapter18
open Set Function Ordinal Order
open Chapter4 Chapter4.Interval Chapter4.Interval.ErasureNames
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {a cut : Ordinal.{u}} (hu : cut≤a)

def jointArrowKeep (T : Set (Rank (a-cut))) : Set (Rank a) :=
  jointTailRank hu '' T

theorem jointArrowKeep_mem {T : Set (Rank (a-cut))} {r : Rank a} (hr : cut≤r.1) :
    r∈jointArrowKeep hu T ↔ jointTailRankRead r hr∈T := by
  constructor
  · rintro ⟨t,ht,h⟩
    have h' : t=jointTailRankRead r hr := (jointTailRank_strictMono hu).injective
      (h.trans (jointTailRank_read_back hu r hr).symm)
    exact h' ▸ ht
  · intro h
    exact ⟨jointTailRankRead r hr,h,jointTailRank_read_back hu r hr⟩

def jointArrowKeepIso (T : Set (Rank (a-cut))) : T ≃o jointArrowKeep hu T := by
  let f (r : T) : jointArrowKeep hu T := ⟨jointTailRank hu r.1,r.1,r.2,rfl⟩
  have hf : StrictMono f := fun x y h=>(jointTailRank_strictMono hu) h
  have hs : Surjective f := by
    rintro ⟨r,⟨s,hs,h⟩⟩
    exact ⟨⟨s,hs⟩,Subtype.ext h⟩
  exact StrictMono.orderIsoOfSurjective f hf hs

theorem jointArrowKeepIso_reads {T : Set (Rank (a-cut))} (r : T) :
    (jointArrowKeepIso hu T r).1=jointTailRank hu r.1 := rfl

theorem jointArrowKeep_cofinal {T : Set (Rank (a-cut))} (lam : Rank (a-cut))
    (hLim : IsSuccLimit lam.1) (hCof : TransferCofinal T lam) :
    TransferCofinal (jointArrowKeep hu T) (jointTailRank hu lam) := by
  intro r
  have hpos : 0<lam.1 := bot_lt_iff_ne_bot.mpr (Ordinal.isSuccLimit_iff.mp hLim).1
  have hcut : cut<(jointTailRank hu lam).1 := lt_add_of_pos_right cut hpos
  let q : Rank a := ⟨max cut r.1.1,(max_lt hcut r.2).trans (jointTailRank hu lam).2⟩
  have hq : cut≤q.1 := le_max_left _ _
  have hqr : q<jointTailRank hu lam := max_lt hcut r.2
  let q' := jointTailRankRead q hq
  have he : jointTailRank hu q'=q := jointTailRank_read_back hu q hq
  have h'q : q'<lam :=
    (jointTailRank_strictMono hu).lt_iff_lt.mp (he.symm ▸ hqr)
  obtain ⟨s,hs,hs'⟩ := hCof ⟨q',h'q⟩
  refine ⟨jointArrowKeepIso hu T s,?_,(jointTailRank_strictMono hu) hs'⟩
  change r.1≤jointTailRank hu s.1
  have hrr : r.1≤q := by
    change r.1.1≤max cut r.1.1
    exact le_max_right _ _
  exact hrr.trans (he ▸ (jointTailRank_strictMono hu).monotone hs)

end
end InvariantsUniversality.Chapter18
#print axioms InvariantsUniversality.Chapter18.jointArrowKeep_cofinal
