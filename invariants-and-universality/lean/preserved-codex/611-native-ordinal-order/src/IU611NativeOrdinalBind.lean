import IU611Ground
import IU611NativeOrdinalOrders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410

universe u
namespace IU611.Native
variable {M : Sets.{u}}

/-- The two packages use the same actual pure membership structure.
The recipient requires fewer fields of the original ZF witness. -/
theorem pureZF (z : IU611.ZF M) : IU622.ZF M :=
  { ext := z.ext
    empty := z.empty_spec
    pair := z.pair_spec
    union := z.union_spec
    power := z.power_spec
    infinity := z.infinity
    foundation := z.foundation
    separation := z.separation
    replacement := z.replacement
    application := z.application }

theorem tc_same {a T : M.obj} : IU622.TC M a T ↔ IU611.TC M a T := by
  constructor
  · rintro ⟨ht,ha,h⟩
    exact ⟨ha,ht,fun b hb hbt => h b hbt hb⟩
  · rintro ⟨ha,ht,h⟩
    exact ⟨ht,ha,fun b hbt hb => h b hb hbt⟩

theorem order_to_original (z : IU611.ZF M) {W T : M.obj} (h : IU622.WellOrders M W T) :
    IU611.WellOrder M W T := by
  refine ⟨h.1,h.2.1,fun x y w _ _ _ xy yw => h.2.2.2.1 x y w xy yw,h.2.2.1,?_⟩
  intro b sub ne
  have nonempty : ∃ x, M.mem x b := by
    by_cases someMember : ∃ x, M.mem x b
    · exact someMember
    · exact (ne (z.ext _ _ fun x => ⟨fun hx => (someMember ⟨x,hx⟩).elim,
          fun hx => (z.empty_spec x hx).elim⟩)).elim
  exact h.2.2.2.2 b sub nonempty

/-- This is the precise original IU611.Simultaneous endpoint. It takes
only the ordinal evaluation and coverage still to be derived from the
determinacy/ordinal-definability argument; no assignment is supplied. -/
theorem literal_simultaneous_of_ordinal_decoder [z : IU611.ZF M] (d : Decoder M)
    {S : M.obj} (hS : IU611.SubHC M S)
    (has : ∀ a T, M.mem a S → IU611.TC M a T →
      ∀ x, M.mem x T → ∃ i, M.Ordinal i ∧ d.reads a i x) :
    IU611.Simultaneous M S := by
  have tc : ∀ a, M.mem a S → ∃ T, IU622.TC M a T := by
    intro a ha
    obtain ⟨T,ht,_⟩ := hS a ha
    exact ⟨T,tc_same.mpr ht⟩
  obtain ⟨_,f,mf,hf⟩ := simultaneous_well_orders_of_ordinal_decoder (pureZF z) d S tc
    (fun a T ha ht => has a T ha (tc_same.mp ht))
  refine ⟨f,⟨mf.1,fun a ha => (mf.2 a ha).2⟩,?_⟩
  intro a ha
  obtain ⟨T,ht,hw,_⟩ := hf a ha
  exact ⟨T,tc_same.mp ht,order_to_original z hw⟩

#print axioms tc_same
#print axioms order_to_original
#print axioms literal_simultaneous_of_ordinal_decoder
#check literal_simultaneous_of_ordinal_decoder

end IU611.Native
