import IUChapter4HeadlineFiberTests

universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedBeforeLevel {a : Ordinal.{u}} (r : Rank a) : Iic a :=
  ⟨r.1,mem_Iic.mpr r.2.le⟩

def printedAfterLevel {a : Ordinal.{u}} (r : Rank a) : Iic a :=
  ⟨r.1+1,by change r.1+1≤a; rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt r.2⟩

def printedLastLevel (a : Ordinal.{u}) : Iic a := ⟨a,by exact mem_Iic.mpr (le_refl _)⟩

def printedZeroLevel (a : Ordinal.{u}) : Iic a := ⟨0,by exact mem_Iic.mpr zero_le⟩

/-- The cut vector before the printed pair-type arguments, with actual
order continuity written in its strict-cofinality form. -/
structure PrintedUnitCutChain (a b : Ordinal.{u}) where
  cut : Iic a → Ordinal.{u}
  monotone : Monotone cut
  atZero : cut (printedZeroLevel a)=0
  atTop : cut (printedLastLevel a)=b
  unitStep : ∀ r : Rank a,cut (printedAfterLevel r) ≤ cut (printedBeforeLevel r)+1
  atLimit : ∀ r : Iic a,IsSuccLimit r.1→∀ j<cut r,∃ t : Iic a,t.1<r.1 ∧ j<cut t

variable {a b : Ordinal.{u}} (J : PrintedUnitCutChain a b)

abbrev PrintedUnitCutChain.Active : Type (u+1) :=
  {r : Rank a // J.cut (printedBeforeLevel r) < J.cut (printedAfterLevel r)}

def PrintedUnitCutChain.toLevel (r : J.Active) : Rank b :=
  ⟨J.cut (printedBeforeLevel r.1),r.2.trans_le ((J.monotone (show printedAfterLevel r.1
    ≤printedLastLevel a from (printedAfterLevel r.1).2)).trans_eq J.atTop)⟩

theorem PrintedUnitCutChain.toLevel_strictMono :
    StrictMono J.toLevel := by
  intro r s h
  change r.1.1<s.1.1 at h
  change J.cut (printedBeforeLevel r.1)<J.cut (printedBeforeLevel s.1)
  exact r.2.trans_le (J.monotone (show printedAfterLevel r.1≤printedBeforeLevel s.1 by
    apply (Subtype.coe_le_coe).mp
    change r.1.1+1≤s.1.1
    rw [←Order.succ_eq_add_one]
    exact Order.succ_le_of_lt h))

theorem PrintedUnitCutChain.toLevel_surjective : Surjective J.toLevel := by
  intro j
  let A := {r : Ordinal.{u} | ∃ h : r≤a,j.1<J.cut ⟨r,h⟩}
  have eA : A.Nonempty := ⟨a,le_refl _,J.atTop.symm ▸ j.2⟩
  obtain ⟨r,⟨hr,hjr⟩,hMin⟩ := (wellFounded_lt (α:=Ordinal.{u})).has_min A eA
  rcases Ordinal.zero_or_succ_or_isSuccLimit r with hz|⟨s,hs⟩|hl
  · subst r
    change j.1 < J.cut (printedZeroLevel a) at hjr
    exact (not_lt_zero (J.atZero ▸ hjr)).elim
  · have hs' : s<r := hs ▸ Order.lt_succ s
    have hsa : s<a := hs'.trans_le hr
    let p : Rank a := ⟨s,hsa⟩
    have hEq : printedAfterLevel p = ⟨r,hr⟩ :=
      Subtype.ext ((Order.succ_eq_add_one s).symm.trans hs)
    have he : J.cut (printedBeforeLevel p)≤j.1 := by
      by_contra! h
      exact hMin s ⟨hsa.le,by exact h⟩ hs'
    have ht : j.1 < J.cut (printedAfterLevel p) := hEq.symm ▸ hjr
    have hBack : j.1≤J.cut (printedBeforeLevel p) :=
      lt_add_one_iff.mp (ht.trans_le (J.unitStep p))
    exact ⟨⟨p,lt_of_le_of_lt he ht⟩,Subtype.ext (he.antisymm hBack)⟩
  · obtain ⟨t,ht,hjt⟩ := J.atLimit ⟨r,hr⟩ hl j.1 hjr
    exact (hMin t.1 ⟨t.2,hjt⟩ ht).elim

theorem PrintedUnitCutChain.atLimit_eq_sup (r : Iic a) (hr : IsSuccLimit r.1) :
    J.cut r=Chapter1.cut J.cut {q : Iic a | q.1<r.1} := by
  let S := {q : Iic a | q.1<r.1}
  have bound (q : Iic a) : J.cut q≤b :=
    (J.monotone (show q≤printedLastLevel a from q.2)).trans_eq J.atTop
  apply le_antisymm
  · by_contra! h
    obtain ⟨q,hq,hj⟩ := J.atLimit r hr (Chapter1.cut J.cut S) h
    exact hj.not_ge (Chapter1.le_cut bound (show q∈S from hq))
  · exact (Chapter1.cut_le_iff bound S).mpr (fun q hq=>J.monotone (le_of_lt hq))

/-- Active levels have exactly the order type of the target height.
They may be far from cofinal in the output height. -/
def PrintedUnitCutChain.activeOrderIso : J.Active ≃o Rank b where
  toEquiv := Equiv.ofBijective _ ⟨J.toLevel_strictMono.injective,J.toLevel_surjective⟩
  map_rel_iff' := J.toLevel_strictMono.le_iff_le

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.PrintedUnitCutChain.activeOrderIso
