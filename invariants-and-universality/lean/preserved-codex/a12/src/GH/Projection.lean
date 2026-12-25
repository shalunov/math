import GH.Separation

namespace GH
open Set TopologicalSpace
universe u
variable {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]
theorem finite_proj (P : Y → X → Prop) (hp : MeasurableSet {p : Y × X | P p.1 p.2})
    (hf : ∀ y, {x | P y x}.Finite) : MeasurableSet {y | ∃ x, P y x} := by
  let := upgradeStandardBorel X
  obtain ⟨b,hb,_,basis⟩ := exists_countable_basis X
  obtain ⟨U,hu⟩ := (hb.insert ∅).exists_eq_range (insert_nonempty _ _)
  have m (n) : MeasurableSet (U n) := by
    have h : U n ∈ insert ∅ b := hu.symm ▸ mem_range_self n
    rcases h with h | h
    · rw [h]; exact MeasurableSet.empty
    · exact (basis.isOpen h).measurableSet
  let D (n : ℕ) := {p : (Y × X) × X | p.1.2 ∉ U n ∨
    (P p.1.1 p.2 ∧ p.1.2 ≠ p.2 ∧ p.2 ∈ U n)}
  have hd (n) : MeasurableSet (D n) :=
    ((m n).preimage measurable_fst.snd).compl.union
      ((hp.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
        ((measurableSet_eq_fun measurable_fst.snd measurable_snd).compl.inter
          ((m n).preimage measurable_snd)))
  have he : ¬ ∃ z, ∀ n, ∃ t, (z,t) ∈ D n := by
    rintro ⟨⟨y,x⟩,bad⟩
    have hx : x ∈ ({z | P y z} \ {x})ᶜ := by simp
    obtain ⟨s,hs,xs,sub⟩ := basis.exists_subset_of_mem_open hx
      ((hf y).sdiff.isClosed.isOpen_compl)
    obtain ⟨n,rfl⟩ := show s ∈ range U from hu ▸ mem_insert_of_mem _ hs
    obtain ⟨z,hz⟩ := bad n
    obtain ⟨p,ne,h⟩ := hz.resolve_left (not_not.mpr xs)
    exact sub h ⟨p, Ne.symm ne⟩
  obtain ⟨C,hc,contains,empty⟩ := separate D hd he
  have e : {y | ∃ x, P y x} = ⋃ n, Prod.fst '' ({p : Y × X | P p.1 p.2} \ C n) := by
    ext y
    constructor
    · rintro ⟨x,hx⟩
      have h : ∃ n, (y,x) ∉ C n := by by_contra! h; exact empty ⟨_,h⟩
      obtain ⟨n,hn⟩ := h
      exact mem_iUnion.mpr ⟨n,(y,x),⟨hx,hn⟩,rfl⟩
    · intro h
      obtain ⟨_,⟨_,x⟩,hx,rfl⟩ := mem_iUnion.mp h
      exact ⟨x,hx.1⟩
  rw [e]
  refine MeasurableSet.iUnion fun n =>
    (hp.diff (hc n)).image_of_measurable_injOn measurable_fst ?_
  rintro ⟨y,x⟩ hx ⟨w,z⟩ hz eq
  change y = w at eq
  subst w
  refine Prod.ext rfl ?_
  by_contra ne
  have h : z ∈ U n := by
    by_contra k
    exact hz.2 (contains n (y,z) z (.inl k))
  exact hx.2 (contains n (y,x) z (.inr ⟨hz.1,ne,h⟩))
end GH
