import IU1636FinalPowers
import IU1636Application

/-! Cardinal arithmetic from the two-valued instances of the power and continuum tests. -/
namespace IU.Model1636
open Cardinal EastonBV EastonBV.Name IU1633 IU1633.Names
open DeltaCount (Stage)

private theorem same_bits_iff {A : Type} {f g : A → Prop} :
    finalSameBits f g ↔ f = g := by
  unfold finalSameBits
  rw [iInf_Prop_eq]
  constructor
  · intro h
    funext i
    exact propext ⟨(h i).1, (h i).2⟩
  · rintro rfl i
    exact ⟨id, id⟩

/-- The covering and omission clauses give the two bounds for the ordinary powerset. -/
theorem prop_power {κ θ : Cardinal.{0}} (h : FinalPower Prop κ θ) :
    (2 : Cardinal.{0}) ^ κ = θ := by
  obtain ⟨⟨f,hf⟩,hm⟩ := h
  have hsize : #(Stage κ → Prop) = (2 : Cardinal.{0}) ^ κ := by
    change #(Set (Stage κ)) = _
    rw [mk_set, mk_ord_toType]
  have hsur : Function.Surjective f := by
    intro g
    have he := hf g
    rw [iSup_Prop_eq] at he
    have hg : ∃ i, finalSameBits g (f i) := by rw [he]; trivial
    obtain ⟨i,hi⟩ := hg
    exact ⟨i,(same_bits_iff.mp hi).symm⟩
  refine le_antisymm (hsize.symm.trans_le
    ((mk_le_of_surjective hsur).trans_eq (mk_ord_toType θ))) ?_
  by_contra! hlt
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType ((2 : Cardinal.{0}) ^ κ)).trans hsize.symm)
  obtain ⟨g,hg⟩ := hm _ hlt e
  obtain ⟨i,rfl⟩ := e.surjective g
  have hmem := same_bits_iff.mpr (rfl : e i = e i)
  rw [hg i] at hmem
  exact hmem

/-- Read the upper bound by normalizing a covering family of W-names to streams,
and the lower bound from the checked ordinal covered by the named reals. -/
theorem prop_continuum (h : IU1633.Names.NamedContinuum Prop lam) :
    Cardinal.continuum.{0} = lam := by
  obtain ⟨_,R,hr,hs,ho⟩ := h
  have card : #(RealName Prop) = Cardinal.continuum.{0} := by
    change #(Set ℕ) = _
    rw [mk_set, mk_nat, two_power_aleph0]
  apply le_antisymm
  · obtain ⟨e,he,hcov⟩ := IU1632.Raw.enumerate (bot_lt_top : (⊥ : Prop) < ⊤) hs.ge
    have surj : Function.Surjective (fun i => stream (e i)) := by
      intro t
      have h := hcov (real t)
      rw [top_inf_eq, hr, show sub (real t) (check (roster NatKey)) = ⊤ from
        subset_typed (fun n : NatKey.{0} => t n.down), iSup_Prop_eq] at h
      obtain ⟨i,hi⟩ := h trivial
      have h₁ : (⊤ : Prop) ≤ beq (real t) (e i) := fun _ => hi
      have h₂ : (⊤ : Prop) ≤ beq (e i) (real (stream (e i))) :=
        normalize_real ((he i).trans_eq (hr _))
      have ht : Agree (⊤ : Prop) t (stream (e i)) :=
        real_eq.mp ((le_inf h₁ h₂).trans (beq_trans _ _ _))
      refine ⟨i, funext fun n => ?_⟩
      simpa only [top_inf_eq] using (ht n).symm
    exact card.symm.trans_le ((mk_le_of_surjective surj).trans_eq (mk_ord_toType lam))
  · obtain ⟨f,hf⟩ := lower_of_onto hr ho
    have hinj : Function.Injective f := by
      intro i j h
      by_contra hn
      exact top_ne_bot (hf i j hn ⊤ (by rw [h]; exact fun n => rfl))
    exact (mk_ord_toType lam).symm.trans_le ((mk_le_of_injective hinj).trans_eq card)

end IU.Model1636
