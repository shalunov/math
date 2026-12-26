import KoebeWork.SepWinding

/-! Finding an incident sector by a finite slope extremum. Coordinates
are translated by the point at which a covering face is sought. -/
noncomputable section
namespace PlanarHost.PackingData.Sep
open SimpleGraph Finset
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {a b c : V}
variable {P : PackingData G a b c} {x y : V → ℝ}

private def slope (x y : V → ℝ) (i j : V) :=
  (y i-y j) * y i / side x y i j

private theorem slope_increases {i j k : V} (hy : y i ≠ 0) (hp : 0 < area x y i j k)
    (hs : (0 < side x y i j ∧ 0 < side x y i k) ∨
          (side x y i j < 0 ∧ side x y i k < 0)) :
    slope x y i j < slope x y i k := by
  have h : (y i-y j) * y i * side x y i k < (y i-y k) * y i * side x y i j := by
    apply sub_pos.mp
    have he : (y i-y k) * y i * side x y i j - (y i-y j) * y i * side x y i k =
        (y i)^2 * area x y i j k := by unfold area side; ring
    rw [he]
    exact mul_pos (sq_pos_iff.mpr hy) hp
  unfold slope
  rcases hs with ⟨u,v⟩|⟨u,v⟩
  · exact (div_lt_div_iff₀ u v).mpr h
  · rw [← neg_div_neg_eq, ← neg_div_neg_eq ((y i-y k) * y i)]
    apply (div_lt_div_iff₀ (neg_pos.mpr u) (neg_pos.mpr v)).mpr
    simpa only [neg_mul_neg] using h

/-- Strictly positive area rotations strictly increase the slope until
they turn across the observation direction. The exceptional outer face
can only turn in the opposite direction. -/
theorem sector [Finite V] (ho : Oriented P x y) (hg : Generic G x y)
    (i : V) (hout : ¬ P.Boundary i ∨ Inside a b c x y) :
    ∃ j k, P.t i j k ∧ 0 < area x y i j k ∧ 0 < side x y i j ∧ 0 < side x y k i := by
  let := Fintype.ofFinite V
  have hs (j k : V) (he : P.Outer i j k) : side x y i j < 0 ∧ 0 < side x y i k := by
    rw [reverse x y k i, neg_pos]
    rcases he with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩ <;> subst i j k
    · exact hout.elim (fun h => False.elim (h (.inl rfl))) (fun h => ⟨h.1,h.2.2⟩)
    · exact hout.elim (fun h => False.elim (h (.inr (.inl rfl)))) (fun h => ⟨h.2.1,h.1⟩)
    · exact hout.elim (fun h => False.elim (h (.inr (.inr rfl)))) (fun h => ⟨h.2.2,h.2.1⟩)
  have ha : ∃ z, G.Adj i z := by
    by_cases e : i = a
    · exact ⟨b,e.symm ▸ P.edge _ _ _ P.outer⟩
    · exact mem_support_of_reachable e (P.connected i a)
  let S := univ.filter (fun j => G.Adj i j ∧ 0 < side x y i j)
  by_cases ne : S.Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image S (slope x y i) ne
    obtain ⟨hij,hp⟩ := (mem_filter.mp hj).2
    obtain ⟨k,ht⟩ := (P.unique i j hij).exists
    have hik := (P.edge _ _ _ (P.cyclic _ _ _ (P.cyclic _ _ _ ht))).symm
    have harea := (ho i j k ht).2 (fun h => hp.not_gt (hs _ _ h).1)
    refine ⟨j,k,ht,harea,hp,?_⟩
    rw [reverse x y i k, neg_pos]
    rcases lt_or_gt_of_ne (hg.2 i k hik) with w|w
    · exact w
    · exact False.elim ((hmax k (mem_filter.mpr ⟨mem_univ _,hik,w⟩)).not_gt
        (slope_increases (hg.1 i) harea (.inl ⟨hp,w⟩)))
  · have neg (j) (h : G.Adj i j) : side x y i j < 0 :=
      lt_of_le_of_ne (le_of_not_gt (fun hp => ne ⟨j,mem_filter.mpr ⟨mem_univ _,h,hp⟩⟩)) (hg.2 _ _ h)
    obtain ⟨z,hz⟩ := ha
    obtain ⟨j,hj,hmax⟩ := exists_max_image (univ.filter (G.Adj i)) (slope x y i)
      ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
    have hij := (mem_filter.mp hj).2
    obtain ⟨k,ht⟩ := (P.unique i j hij).exists
    have hik := (P.edge _ _ _ (P.cyclic _ _ _ (P.cyclic _ _ _ ht))).symm
    have harea := (ho i j k ht).2 (fun h => (neg k hik).not_gt (hs _ _ h).2)
    exact False.elim ((hmax k (mem_filter.mpr ⟨mem_univ _,hik⟩)).not_gt
        (slope_increases (hg.1 i) harea (.inr ⟨neg j hij,neg k hik⟩)))

end PlanarHost.PackingData.Sep
