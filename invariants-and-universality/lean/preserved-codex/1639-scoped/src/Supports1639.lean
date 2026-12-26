module
public import JointGroupsOliveClubExact
public import SmallCovers

/-! Initial segments of κ⁺ and the exact support covering number in §16.3.9. -/

@[expose] public section
open Cardinal IU.Root IU.Root.Ch17.JointGroups
universe u
namespace IU1639

variable {κ : Cardinal.{u}}

/-- Any family of at most κ coordinates lies in a single bounded stage. -/
theorem bounded (hk : ℵ₀ ≤ κ) {X : Type u} (hx : #X ≤ κ)
    (f : X → (Order.succ κ).ord.ToType) :
    ∃ b, ∀ x, f x < b := by
  have hr := isRegular_succ hk
  let := noMaxOrder hr.1
  obtain ⟨a, ha⟩ := cardinalOrder_bounded_image hr (hx.trans_lt (Order.lt_succ κ)) f
  obtain ⟨b, hb⟩ := exists_gt a
  exact ⟨b, fun x => (ha ⟨x, rfl⟩).trans_lt hb⟩

theorem initial_size (b : (Order.succ κ).ord.ToType) :
    #(Set.Iio b) ≤ κ :=
  Order.le_of_lt_succ (cardinalOrder_Iio_lt b)

/-- The predicate for size at most q is equivalent to the sharp lower
bound on q. The upper witnesses are the actual bounded stages. -/
theorem support_cover (hk : ℵ₀ ≤ κ) (q : Cardinal.{u}) :
    HasSmallCover (Order.succ κ).ord.ToType κ q ↔ Order.succ κ ≤ q := by
  rw [hasSmallCover_iff_family]
  constructor
  · rintro ⟨J, A, hJ, hA⟩
    have he : (⋃ j, (A j).val) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨j, hj⟩ := hA ⟨{x}, (mk_singleton x).trans_le (one_le_aleph0.trans hk)⟩
      exact Set.mem_iUnion.mpr ⟨j, hj (Set.mem_singleton x)⟩
    apply Order.succ_le_iff.mpr
    by_contra! hq
    have hsize : #(⋃ j, (A j).val) ≤ κ :=
      (mk_iUnion_le _).trans ((mul_le_mul' (hJ.trans hq)
        (ciSup_le' (fun j => (A j).property))).trans_eq (mul_eq_self hk))
    rw [he, mk_univ, mk_ord_toType] at hsize
    exact (Order.lt_succ κ).not_ge hsize
  · intro hq
    refine ⟨(Order.succ κ).ord.ToType, fun b => ⟨Set.Iio b, initial_size b⟩,
      (mk_ord_toType _).trans_le hq, ?_⟩
    intro s
    obtain ⟨b, hb⟩ := bounded hk s.property (fun x => x.val)
    exact ⟨b, fun x hx => hb ⟨x, hx⟩⟩

end IU1639
