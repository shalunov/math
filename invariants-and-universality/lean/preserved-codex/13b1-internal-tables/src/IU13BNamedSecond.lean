import IU13BQuotient

/-! The second forcing in the intermediate extension uses the original
finite commitments and the first filter's actual union, with names fixed
uniformly in the ground. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {K : Set P.Conditions} {F : C → C}

theorem named_second (A : Assigned P) (B : ModelsGround M)
    (U : SequenceFragment M) (V : ModelsRead M) (D : ModelsSeparation M) (sep : Separates M)
    (hc : carrier number (stock A B U V) ∈ M) (ho : order number (stock A B U V) ∈ M) :
    ∃ c ∈ M, ∃ o ∈ M, HereditaryName P c ∧ HereditaryName P o ∧
      ∀ K : Set P.Conditions, Generic P K → ∀ F, Align P K F →
        val P K c = seconds (extension P K) ∧
        val P K o = comparisons (extension P K) F := by
  obtain ⟨c,mc,hc',l⟩ := slice_name P B sep hc
  obtain ⟨o,mo,ho',t⟩ := sync_name P (poset number P hc ho) B sep
  refine ⟨c,mc,o,mo,hc',ho',fun K hg F u => ?_⟩
  exact ⟨ZFSet.ext fun z => (l K hg z).trans
    (carrier_equiv (A := A) (B := B) (U := U) (V := V) D hg u z).symm,
    ZFSet.ext fun z => (t K hg z).trans
    (comparison_equiv (A := A) (B := B) (U := U) (V := V) D hg u z).symm⟩

variable {W : Z}
def quotient (down : ∀ {x y : Z}, y ∈ W → x ∈ y → x ∈ W)
    (c : seconds W ∈ W) (o : comparisons W F ∈ W) : InternalForcing W where
  down := down
  carrier := seconds W
  orderCode := comparisons W F
  carrier_mem := c
  order_mem := o
  order_sub := by
    intro z hz
    obtain ⟨t,rfl⟩ := mem_range.mp hz
    exact pair_mem_prod.mpr ⟨second_iff.mpr t.property.1,second_iff.mpr t.property.2.1⟩
  refl := by
    rintro ⟨_,h⟩
    obtain ⟨b,rfl⟩ := mem_range.mp h
    exact (compare_iff b.property b.property).mpr (Second.ext_refl _ _)
  trans := by
    rintro ⟨_,h⟩ ⟨_,k⟩ ⟨_,l⟩
    obtain ⟨b,rfl⟩ := mem_range.mp h
    obtain ⟨q,rfl⟩ := mem_range.mp k
    obtain ⟨r,rfl⟩ := mem_range.mp l
    intro m n
    exact (compare_iff b.property r.property).mpr
      (((compare_iff b.property q.property).mp m).trans ((compare_iff q.property r.property).mp n))

variable {down : ∀ {x y : Z}, y ∈ W → x ∈ y → x ∈ W}
  {c : seconds W ∈ W} {o : comparisons W F ∈ W}

def encoded (down : ∀ {x y : Z}, y ∈ W → x ∈ y → x ∈ W)
    (c : seconds W ∈ W) (o : comparisons W F ∈ W) (J : Set Second) :
    Set (quotient down c o).Conditions :=
  {t | ∃ b ∈ J, sndCode b = t.val}

theorem encoded_iff {J : Set Second} {b : Second} (h : Allowed W b) :
    (⟨sndCode b,second_iff.mpr h⟩ : (quotient down c o).Conditions) ∈ encoded down c o J ↔ b ∈ J := by
  constructor
  · rintro ⟨t,k,e⟩
    exact snd_inj e ▸ k
  · exact fun k => ⟨_,k,rfl⟩

theorem encoded_generic {J : Set Second} (hg : SecondGeneric W F J) :
    Generic (quotient down c o) (encoded down c o J) := by
  constructor
  · obtain ⟨b,h⟩ := hg.nonempty
    exact ⟨⟨_,second_iff.mpr (hg.legal _ h)⟩,b,h,rfl⟩
  · rintro ⟨_,_⟩ ⟨_,_⟩ ⟨b,hb,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨t,ht,x,y⟩ := hg.directed b hb q hq
    have m := hg.legal _ ht
    exact ⟨⟨_,second_iff.mpr m⟩,⟨_,ht,rfl⟩,(compare_iff m (hg.legal _ hb)).mpr x,
      (compare_iff m (hg.legal _ hq)).mpr y⟩
  · rintro ⟨_,_⟩ ⟨_,l⟩ ⟨b,hb,rfl⟩ e
    obtain ⟨q,rfl⟩ := mem_range.mp l
    exact ⟨_,hg.upward _ hb _ q.property ((compare_iff (hg.legal _ hb) q.property).mp e),rfl⟩
  · intro D hd _ dense
    have d (b : Second) (l : Allowed W b) :
        ∃ q, Allowed W q ∧ q.Ext F b ∧ sndCode q ∈ D := by
      obtain ⟨⟨_,h⟩,e,j⟩ := dense ⟨_,second_iff.mpr l⟩
      obtain ⟨q,rfl⟩ := mem_range.mp h
      exact ⟨_,q.property,(compare_iff q.property l).mp e,j⟩
    obtain ⟨b,hb,k⟩ := hg.meets _ hd d
    exact ⟨⟨_,second_iff.mpr (hg.legal _ hb)⟩,⟨_,hb,rfl⟩,k⟩

end IU13B.Factor
