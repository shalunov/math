module
public import BinaryOmissionRankExact

@[expose] public section
universe u

namespace InvariantsUniversality.OmittedGraph

open Cardinal Ordinal Set Order

theorem exists_omitted_square_table {K : Cardinal.{u}} (hK : ℵ₀ ≤ K)
    (hmu : ℵ₀ ≤ K.ord.cof) (F : K.ord.ToType → K.ord.ToType → K.ord.ToType) :
    ∃ A : (Order.succ K.ord.cof).ord.ToType → (Order.succ K.ord.cof).ord.ToType → K.ord.ToType,
      ¬ ∃ a b : (Order.succ K.ord.cof).ord.ToType → K.ord.ToType,
        ∀ x y, F (a x) (b y) = A x y := by
  classical
  let B := K.ord.ToType
  let M := K.ord.cof.ord.ToType
  let _ : NoMaxOrder B := Cardinal.noMaxOrder hK
  have hB : #B = K := mk_ord_toType _
  obtain ⟨s, hs, hs'⟩ := Ordinal.exists_ord_cof_eq B
  have ht : typeLT M = typeLT s := by
    rw [hs', Ordinal.cof_toType]
    exact type_toType _
  let e : ((· < ·) : M → M → Prop) ≃r ((· < ·) : s → s → Prop) := (Ordinal.type_eq.mp ht).some
  let scale (i : M) : B := (e i).val
  have hmono : Monotone scale := by
    intro i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact (e.map_rel_iff.mpr hlt : (e i : s) < e j).le
    · rfl
  have cove (x : B) : ∃ i, x ≤ scale i := by
    obtain ⟨y, hy, hxy⟩ := hs x
    exact ⟨e.symm ⟨y, hy⟩, by simpa [scale] using hxy⟩
  let rank (x : B) : M := (cove x).choose
  have le_rank (x : B) : x ≤ scale (rank x) := (cove x).choose_spec
  have hk (i : M) : #(Iic (scale i)) < K := by
    obtain ⟨j, hj⟩ := exists_gt (scale i)
    refine (Cardinal.mk_le_mk_of_subset (s := Iic (scale i)) (t := Iio j) ?_).trans_lt ?_
    · exact fun x hx => (show x ≤ scale i from hx).trans_lt hj
    · have hk' := Cardinal.mk_Iio_lt j (by rw [hB]; exact (type_toType _).symm)
      exact hk'.trans_le hB.le
  let restricted (i : M) (p : Iic (scale i) × Iic (scale i)) : B := F p.1.val p.2.val
  have hd (i : M) : ∃ d : B, ∀ p, restricted i p ≠ d := by
    by_contra! no
    have hr := Cardinal.mk_le_of_surjective (f := restricted i) no
    have hbnd : #(Iic (scale i) × Iic (scale i)) < K := by
      rw [Cardinal.mk_prod, Cardinal.lift_id]
      exact mul_lt_of_lt hK (hk i) (hk i)
    exact (hr.trans_lt hbnd).not_ge hB.symm.le
  let color (i : M) : B := (hd i).choose
  obtain ⟨w, hw⟩ := exists_unbounded_singular_square_rank hmu
  refine ⟨fun x y => color (w x y), ?_⟩
  rintro ⟨a, b, hab⟩
  obtain ⟨x, y, hxy⟩ := hw (fun x => rank (a x)) (fun y => rank (b y))
  have h₁ : rank (a x) ≤ w x y := (le_max_left _ _).trans hxy.le
  have h₂ : rank (b y) ≤ w x y := (le_max_right _ _).trans hxy.le
  exact (hd (w x y)).choose_spec
    (⟨a x, (le_rank _).trans (hmono h₁)⟩, ⟨b y, (le_rank _).trans (hmono h₂)⟩) (hab x y)

end InvariantsUniversality.OmittedGraph

#print axioms InvariantsUniversality.OmittedGraph.exists_omitted_square_table
