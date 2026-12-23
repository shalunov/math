module
public import HolyCountableProbeOrderExact

@[expose] public section
open scoped Classical Cardinal
open Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem holyCount_q_has_tag {I : Type u} [LT I] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) (q : HolyOmega.{u}) (x : HolyCountVertex I)
    (h : (holyCountGraph e s).Adj (holyCountQ q) x) : ∃ t : HolyEarlier I, e t.val = q := by
  change holyCountArc e s (holyCountQ q) x ∨ holyCountArc e s x (holyCountQ q) at h
  rcases h with (⟨t,h⟩|⟨t,h⟩)
  · rcases h with (⟨h,_⟩|⟨h,_,_⟩|⟨h,_,_⟩)
    · exact ⟨t,(holyCountQ_inj h).symm⟩
    · cases h
    · exact ⟨t,(holyCountQ_inj h).symm⟩
  · rcases h with (⟨_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩) <;> cases h

theorem holyCount_p_has_tag {I : Type u} [LT I] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) (i : I) (p : HolyOmega.{u}) (x : HolyCountVertex I)
    (h : (holyCountGraph e s).Adj (holyCountP i p) x) : ∃ t : HolyEarlier I, t.val.1 = i ∧ e t.val = p := by
  change holyCountArc e s (holyCountP i p) x ∨ holyCountArc e s x (holyCountP i p) at h
  rcases h with (⟨t,h⟩|⟨t,h⟩)
  · rcases h with (⟨h,_⟩|⟨h,_,_⟩|⟨h,_,_⟩)
    · cases h
    · exact ⟨t,(holyCountP_inj h).1.symm,(holyCountP_inj h).2.symm⟩
    · cases h
  · rcases h with (⟨_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩)
    · exact ⟨t,(holyCountP_inj h).1.symm,(holyCountP_inj h).2.symm⟩
    · exact False.elim (by have hh : (2 : ℕ) = 1 := congrArg holyCountRole h; cases hh)
    · exact False.elim (by have hh : (2 : ℕ) = 1 := congrArg holyCountRole h; cases hh)

theorem holyCount_graph_splitting {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (hI : Cardinal.mk I ≤ ℵ₀)
    (e : (I × I) ↪ HolyOmega.{u}) (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) :
    HolyOrdinalSplitting ℵ₀ (holyCountGraph e s) := by
  constructor
  · change Cardinal.mk (HolyOmega.{u} ⊕ (I × (HolyOmega.{u} ⊕ HolyOmega.{u}))) = ℵ₀
    simp only [Cardinal.mk_prod,Cardinal.mk_sum,Cardinal.lift_id,holy_omega_card,
      Cardinal.add_eq_self (show (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ from le_rfl)]
    exact le_antisymm ((add_le_add le_rfl (mul_le_mul' hI le_rfl)).trans_eq
      (by rw [Cardinal.mul_eq_self le_rfl,Cardinal.add_eq_self le_rfl])) le_self_add
  · rw [Cardinal.ord_aleph0]
    rintro (q|⟨i,(n|p)⟩)
    · by_cases h : ∃ t : HolyEarlier I, e t.val = q
      · obtain ⟨t,rfl⟩ := h
        exact (holyCount_q_full_type e s t).le
      · have hEmpty : (holyCountGraph e s).neighborSet (holyCountQ q) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          exact fun x hx => h (holyCount_q_has_tag e s q x hx)
        exact (holy_type_set_congr hEmpty).trans_le (by simp)
    · obtain ⟨q,h⟩ := holyCount_principal_neighbors e s i n
      exact (holy_subset_type_le h).trans_eq
        ((holy_bottom_insert_type _ _ (by rintro _ ⟨p,rfl⟩; exact holyCountQ_lt_P _ _ _)).trans
          (by rw [holyCount_p_range_type,Ordinal.one_add_omega0]))
    · by_cases h : ∃ t : HolyEarlier I, t.val.1 = i ∧ e t.val = p
      · obtain ⟨t,hi,hp⟩ := h
        have he : (holyRight (toLex (i,holyRight p)) : HolyCountVertex I) =
            holyCountP t.val.1 (e t.val) := congrArg₂ holyCountP hi.symm hp.symm
        exact (holy_type_set_congr (congrArg (holyCountGraph e s).neighborSet he)).trans_le
          (holyCount_p_full_type e s t).le
      · have hEmpty : (holyCountGraph e s).neighborSet (holyCountP i p) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          exact fun x hx => h (holyCount_p_has_tag e s i p x hx)
        exact (holy_type_set_congr hEmpty).trans_le (by simp)

#print axioms holyCount_graph_splitting
end
end IU.Root.Ch17.JointGroups
