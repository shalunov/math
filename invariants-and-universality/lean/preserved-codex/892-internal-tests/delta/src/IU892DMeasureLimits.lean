import IU892MCategory
import IU892DMeasureBudget

/-! Outer nullity on the internal completion, and the limit criterion
using two actual sequences of lower and upper approximations. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {w mu c x a b f g : M}

theorem BorelSet.outerNull_iff (Z : ZF M) (hw : Omega w) (hm : Probability mu c w)
    (ha : BorelSet a c w) : OuterNull mu a c w ↔ NullBorel mu a c w := by
  constructor
  · intro h
    apply null_of_budgets Z hw hm ha
    intro d hd hp o ho hpos
    obtain ⟨b,u,hb,hab,hu,hneg⟩ := h.2 d hd hp
    obtain ⟨z,hz⟩ := Z.empty
    have eq : o = u := Z.ext fun t => (ho.single hz Z t).trans (hu.single hz Z t).symm
    exact hneg (eq ▸ hm.mono Z hw ha hb hab hpos)
  · rintro ⟨_,r,hr,hzero⟩
    obtain ⟨_,_,hmap,_⟩ := hm
    obtain ⟨o,ho,_⟩ := Z.one hw
    refine ⟨ha.1,fun d _ _ => ⟨a,o,ha,fun _ h => h,ho,?_⟩⟩
    rintro ⟨t,ht,p,_,hp⟩
    exact hzero p (hmap.2.2 _ _ _ ht hr ▸ hp)

/-- On a completed set, arbitrarily small Borel upper bounds give
one Borel null superset. No countable family of choices is used. -/
theorem completed_outerNull_iff_hull (Z : ZF M) (hw : Omega w) (hm : Probability mu c w) :
    Completed mu x c w ∧ OuterNull mu x c w ↔ ∃ b, NullBorel mu b c w ∧ Sub x b := by
  constructor
  · rintro ⟨h,hx⟩
    obtain ⟨l,u,r,hl,hu,hlx,hxu,hr,hr'⟩ := (completed_iff_matching_borels Z hw hm).mp h
    have hsmall : OuterNull mu l c w := by
      refine ⟨hl.1,fun d hd hp => ?_⟩
      obtain ⟨b,o,hb,hxb,ho,hbud⟩ := hx.2 d hd hp
      exact ⟨b,o,hb,fun y h => hxb _ (hlx y h),ho,hbud⟩
    obtain ⟨_,t,ht,hzero⟩ := (hl.outerNull_iff Z hw hm).mp hsmall
    obtain ⟨_,_,hmap,_⟩ := hm
    exact ⟨u,⟨hu,r,hr',hmap.2.2 _ _ _ ht hr ▸ hzero⟩,hxu⟩
  · rintro ⟨b,hb,hxb⟩
    have hx : Sub x c := fun y h => hb.1.1 y (hxb y h)
    refine ⟨⟨hx,b,b,hb.1,hb,fun y hy => iff_of_false (fun h => hy (hxb y h)) hy⟩,
      hx,fun d hd hp => ?_⟩
    obtain ⟨v,o,hv,hbv,ho,hbud⟩ := ((hb.1.outerNull_iff Z hw hm).mpr hb).2 d hd hp
    exact ⟨v,o,hv,fun y h => hbv y (hxb y h),ho,hbud⟩

/-- The two internal sequences need not be nested. The model forms
their union and intersection, retaining the actual difference as the
exceptional Borel set. -/
theorem completed_of_internal_approximations (Z : ZF M) (hw : Omega w)
    (hm : Probability mu c w) (hf : Graph f w) (hg : Graph g w)
    (hl : ∀ n a, Get f n a → BorelSet a c w ∧ Sub a x)
    (hu : ∀ n b, Get g n b → BorelSet b c w ∧ Sub x b)
    (hgap : ∀ d, d ∈ₘ w → Positive d →
      ∃ i j a b e, Get f i a ∧ Get g j b ∧ DiffSet e b a ∧ Budget mu e d) :
    Completed mu x c w ∧ ∃ l u e r, SeqUnion l f w ∧ MeetIn u c g w ∧
      BorelSet l c w ∧ BorelSet u c w ∧ Sub l x ∧ Sub x u ∧
      DiffSet e u l ∧ NullBorel mu e c w ∧ Get mu l r ∧ Get mu u r := by
  obtain ⟨l,hl'⟩ := Z.collect hf
  obtain ⟨u,hu'⟩ := Z.meet c g w
  obtain ⟨e,he⟩ := Z.diff u l
  have hbl := BorelSet.seq hl' hf (fun _ _ k => (hl _ _ k).1)
  have hbu := meet_borel Z hg (fun _ _ k => (hu _ _ k).1) hu'
  have hlx : Sub l x := by
    intro y hy
    obtain ⟨i,a,_,hia,hy⟩ := (hl' y).mp hy
    exact (hl i a hia).2 y hy
  have hxu : Sub x u := by
    obtain ⟨n,_,hn⟩ := hw.1.1
    obtain ⟨b,hb⟩ := hg.2.1 _ hn
    obtain ⟨hbor,hxb⟩ := hu n b hb
    exact fun y hy => (hu' y).mpr ⟨hbor.1 y (hxb y hy),fun _ _ _ k => (hu _ _ k).2 y hy⟩
  have hbe := hbu.relative_diff Z hbl he
  have hn : NullBorel mu e c w := by
    apply null_of_budgets Z hw hm hbe
    intro d hd hp o ho ha
    obtain ⟨i,j,a,b,v,hia,hjb,hv,hbud⟩ := hgap d hd hp
    apply hbud o ho
    apply hm.mono Z hw hbe ((hu j b hjb).1.relative_diff Z (hl i a hia).1 hv) _ ha
    intro y hy
    obtain ⟨hyu,hyl⟩ := (he y).mp hy
    exact (hv y).mpr ⟨((hu' y).mp hyu).2 j b (hg.domain hjb) hjb,
      fun hya => hyl ((hl' y).mpr ⟨i,a,hf.domain hia,hia,hya⟩)⟩
  obtain ⟨r,hr,hr'⟩ := matching_of_null_gap Z hw hm hbl hbu
    (fun y h => hxu _ (hlx y h)) he hn
  exact ⟨(completed_iff_matching_borels Z hw hm).mpr ⟨l,u,r,hbl,hbu,hlx,hxu,hr,hr'⟩,
    l,u,e,r,hl',hu',hbl,hbu,hlx,hxu,he,hn,hr,hr'⟩

theorem completed_of_closed_open (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (hf : Graph f w) (hg : Graph g w)
    (hl : ∀ n a, Get f n a → DMeasure.Closed a c w ∧ Sub a x)
    (hu : ∀ n b, Get g n b → OpenIn b c w ∧ Sub x b)
    (hgap : ∀ d a b e, Positive d → Get f d a → Get g d b → DiffSet e b a → Budget mu e d) :
    Completed mu x c w ∧ ∃ l u e r, SeqUnion l f w ∧ MeetIn u c g w ∧
      BorelSet l c w ∧ BorelSet u c w ∧ Sub l x ∧ Sub x u ∧
      DiffSet e u l ∧ NullBorel mu e c w ∧ Get mu l r ∧ Get mu u r := by
  refine completed_of_internal_approximations Z hw hm hf hg
    (fun i a h => ⟨DMeasure.closed_borel Z hw hc (hl i a h).1,(hl i a h).2⟩)
    (fun j b h => ⟨DMeasure.open_borel Z hw hc (hu j b h).1,(hu j b h).2⟩) ?_
  intro d hd hp
  obtain ⟨a,ha⟩ := hf.2.1 _ hd
  obtain ⟨b,hb⟩ := hg.2.1 _ hd
  obtain ⟨e,he⟩ := Z.diff b a
  exact ⟨d,d,a,b,e,ha,hb,he,hgap _ _ _ _ hp ha hb he⟩

#check BorelSet.outerNull_iff
#check completed_outerNull_iff_hull
#check completed_of_internal_approximations
#check completed_of_closed_open
#print axioms BorelSet.outerNull_iff
#print axioms completed_outerNull_iff_hull
#print axioms completed_of_internal_approximations
#print axioms completed_of_closed_open
end IU.SmallTests
