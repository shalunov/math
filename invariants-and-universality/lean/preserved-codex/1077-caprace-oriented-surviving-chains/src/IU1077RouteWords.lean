import IU1077PageReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- One increasing representative for each original matched pair. -/
abbrev Survivor := {a : D.Address // D.site a < D.site (D.pair a)}

theorem finite_survivors : Finite D.Survivor := by infer_instance

theorem paired_sites_ne (a : D.Address) : D.site a ≠ D.site (D.pair a) :=
  fun e => D.matching.2 a (D.site_injective e.symm)

theorem survivor_order (a : D.Survivor) : D.site a.val < D.site (D.pair a.val) :=
  a.property

theorem survivor_not_reverse (a b : D.Survivor) : a.val ≠ D.pair b.val := by
  intro e
  have h := a.property
  rw [e,D.matching.1 b.val] at h
  exact lt_asymm h b.property

theorem pair_orientation (a : D.Address) :
    ∃! s : D.Survivor, a = s.val ∨ a = D.pair s.val := by
  have cover : ∃ s : D.Survivor, a = s.val ∨ a = D.pair s.val := by
    rcases lt_or_gt_of_ne (D.paired_sites_ne a) with h|h
    · exact ⟨⟨a,h⟩,.inl rfl⟩
    have k : D.site (D.pair a) < D.site (D.pair (D.pair a)) := by
      rw [D.matching.1 a]
      exact h
    exact ⟨⟨D.pair a,k⟩,.inr (D.matching.1 a).symm⟩
  obtain ⟨s,hs⟩ := cover
  refine ⟨s,hs,?_⟩
  intro t ht
  rcases ht with ht|ht <;> rcases hs with hs|hs
  · exact Subtype.ext (ht.symm.trans hs)
  · exact (D.survivor_not_reverse t s (ht.symm.trans hs)).elim
  · exact (D.survivor_not_reverse s t (hs.symm.trans ht)).elim
  exact Subtype.ext (D.matching.1.injective (ht.symm.trans hs))

/-- Retain the unique existing colored history, including every target. -/
def routeWord (s : D.Survivor) := (D.pair_certificate s.val).exists.choose
def routeOcc (s : D.Survivor) := D.site s.val :: (D.routeWord s).map Prod.snd

theorem route_spec (s : D.Survivor) :
    D.Follows (D.site s.val) (D.routeWord s) (D.site (D.pair s.val)) ∧
    (∃ n, (D.routeWord s).map Prod.fst = colours n ∧ (D.routeWord s).length = 2*n+1) ∧
    (D.routeOcc s).Nodup ∧ (D.routeWord s).length < D.ports.length ∧
    (∀ i ∈ (D.routeWord s).map Prod.snd, i ≠ D.site (D.pair s.val) → D.StemOcc i) ∧
    D.reading (D.site (D.pair s.val)) = D.reverseArrow (D.reading (D.site s.val)) :=
  (D.pair_certificate s.val).exists.choose_spec

theorem route_chain (s : D.Survivor) :
    D.Chain (D.site s.val) (D.routeWord s) (D.site (D.pair s.val)) := by
  obtain ⟨n,h,_⟩ := (D.route_spec s).2.1
  exact (D.route_spec s).1.toChain h

theorem route_word_unique (s : D.Survivor) {w : List (Hue × D.Occ)} {n : ℕ}
    (p : D.Follows (D.site s.val) w (D.site (D.pair s.val)))
    (h : w.map Prod.fst = colours n) : w = D.routeWord s :=
  (p.toChain h).history (D.site_free _) (D.route_chain s)

theorem route_length (s : D.Survivor) :
    (D.routeOcc s).length = (D.routeWord s).length + 1 := by
  rw [routeOcc,List.length_cons,List.length_map]

theorem route_bounds (s : D.Survivor) :
    2 ≤ (D.routeOcc s).length ∧ (D.routeOcc s).length ≤ D.ports.length := by
  obtain ⟨n,_,hn⟩ := (D.route_spec s).2.1
  have h := (D.route_spec s).2.2.2.1
  rw [D.route_length]
  omega

theorem route_interior (s : D.Survivor) {i : D.Occ}
    (hi : i ∈ D.routeOcc s) (h₁ : i ≠ D.site s.val) (h₂ : i ≠ D.site (D.pair s.val)) :
    D.StemOcc i := by
  rcases List.mem_cons.mp hi with h|h
  · exact (h₁ h).elim
  exact (D.route_spec s).2.2.2.2.1 i h h₂

theorem route_free (s : D.Survivor) {i : D.Occ}
    (hi : i ∈ D.routeOcc s) (hf : D.FreeOcc i) : i = D.site s.val ∨ i = D.site (D.pair s.val) := by
  by_contra hn
  obtain ⟨h,k⟩ := not_or.mp hn
  obtain ⟨j,e⟩ := (D.bank_domain i).mpr (D.route_interior s hi h k)
  exact hf j e

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
