import IU1077BankWalk
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem coloured_pairing (a b : D.Address) :
    (∃ (w : List (Hue × D.Occ)) (n : ℕ),
      D.Follows (D.site a) w (D.site b) ∧ w.map Prod.fst = colours n) ↔ b = D.pair a := by
  constructor
  · rintro ⟨w,n,p,h⟩
    exact (p.toChain h).identifies
  rintro rfl
  obtain ⟨w,p⟩ := D.pairing_path a
  obtain ⟨n,h,_⟩ := p.colours_read
  exact ⟨w,n,p.follows,h⟩

/-- The entire certificate uses the original side addresses and absolute
destinations. All interior destinations are actual stem occurrences. -/
theorem pair_certificate (a : D.Address) :
    ∃! w : List (Hue × D.Occ),
      D.Follows (D.site a) w (D.site (D.pair a)) ∧
      (∃ n, w.map Prod.fst = colours n ∧ w.length = 2*n+1) ∧
      (D.site a :: w.map Prod.snd).Nodup ∧ w.length < D.ports.length ∧
      (∀ i ∈ w.map Prod.snd, i ≠ D.site (D.pair a) → D.StemOcc i) ∧
      D.reading (D.site (D.pair a)) = D.reverseArrow (D.reading (D.site a)) := by
  obtain ⟨w,p⟩ := D.pairing_path a
  have hi := D.site_free a
  refine ⟨w,⟨p.follows,p.colours_read,p.distinct hi,p.bound hi,
    fun _ h hn => p.interior h hn,p.reverses⟩,?_⟩
  rintro v ⟨q,⟨_,hc,_⟩,_⟩
  exact (q.toChain hc).history hi p

/-- Every unpaired occurrence is reached by the explicit address map,
and the other free endpoint is the site of the frozen partner. -/
theorem from_survivor (i : D.Occ) (hi : D.FreeOcc i) :
    ∃ a : D.Address, i = D.site a ∧ D.FreeOcc (D.site (D.pair a)) ∧
      (∃ w, D.Chain i w (D.site (D.pair a))) ∧
      ∀ j w, D.Chain i w j → D.FreeOcc j → j = D.site (D.pair a) := by
  obtain ⟨a,rfl,_⟩ := (D.free_iff_site i).mp hi
  refine ⟨a,rfl,D.site_free _,D.pairing_path a,?_⟩
  intro j w p hj
  obtain ⟨b,rfl,_⟩ := (D.free_iff_site j).mp hj
  exact congrArg D.site p.identifies

/-- Two ordered noncrossing matchings on the original ports. On the
survivors their alternating walks give precisely the checked side pairing. -/
theorem ordered_pairing :
    (∀ i j k l : Fin D.ports.length, i < j → j < k → k < l →
      ¬ (D.ports[k] = mate D.ports[i] ∧ D.ports[l] = mate D.ports[j]) ∧
      ¬ (D.bankMate i = some k ∧ D.bankMate j = some l)) ∧
    (∀ i, ∃! j, D.Stroke .raw i j) ∧
    (∀ i j, D.bankMate i = some j → i ≠ j ∧ D.bankMate j = some i) ∧
    (∀ i, (∃! j, D.Stroke .bank i j) ↔ D.StemOcc i) ∧
    (∀ i, D.bankMate i = none ↔ ∃! a, i = D.site a) ∧
    (∀ a, D.reading (D.site a) = D.atSide a) ∧
    (∀ a b, (∃ (w : List (Hue × D.Occ)) (n : ℕ),
      D.Follows (D.site a) w (D.site b) ∧ w.map Prod.fst = colours n) ↔ b = D.pair a) ∧
    (∀ a, ∃! w : List (Hue × D.Occ),
      D.Follows (D.site a) w (D.site (D.pair a)) ∧
      (∃ n, w.map Prod.fst = colours n ∧ w.length = 2*n+1) ∧
      (D.site a :: w.map Prod.snd).Nodup ∧ w.length < D.ports.length ∧
      (∀ i ∈ w.map Prod.snd, i ≠ D.site (D.pair a) → D.StemOcc i) ∧
      D.reading (D.site (D.pair a)) = D.reverseArrow (D.reading (D.site a))) := by
  refine ⟨?_,D.raw_total,D.bank_partial,D.bank_degree,D.bank_none,D.site_read,
    D.coloured_pairing,D.pair_certificate⟩
  intro i j k l h₁ h₂ h₃
  refine ⟨D.ports_noncrossing i j k l h₁ h₂ h₃,?_⟩
  rw [D.bank_some,D.bank_some]
  exact D.bank_noncrossing i j k l h₁ h₂ h₃

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
