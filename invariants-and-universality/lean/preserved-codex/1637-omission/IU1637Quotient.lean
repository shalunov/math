import IU1637Interface

/-!
# Interpretation and quotient for a complete suborder

The Boolean value of possibility in the quotient is the left adjoint to
interpretation. The proof uses reductions, without choosing a generic filter.
-/
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU1637
open Cardinal Order Set EastonGround IU1637Cohen
variable {P : Type u} [Preorder P] {Q : Set P}

theorem condition_nonzero (p : P) : condition p ≠ ⊥ :=
  fun h => roSet_bot p ((condition_le_iff _ _).mp h.le)

theorem decide_below (a : PosetRO P) (p : P) :
    ∃ t ≤ p, condition t ≤ a ∨ condition t ≤ aᶜ := by
  by_cases h : ∃ t ≤ p, condition t ≤ a
  · obtain ⟨t, ht, ha⟩ := h
    exact ⟨t, ht, Or.inl ha⟩
  · refine ⟨p, le_rfl, Or.inr ((condition_le_iff _ _).mpr ?_)⟩
    exact (lower_mem_hnot _ _).mpr fun t ht ha =>
      h ⟨t, ht, (condition_le_iff _ _).mpr ha⟩

theorem reduces_self (q : Q) : Reduces Q q q.val :=
  fun r hr => ⟨r.val, le_rfl, hr⟩

theorem interpret_at {a : PosetRO (↥Q)} {q : Q} (h : condition q ≤ a) :
    condition q.val ≤ interpret Q a :=
  le_iSup (fun r : {r : Q // condition r ≤ a} => condition r.val.val) ⟨q, h⟩

theorem interpret_mono {a b : PosetRO (↥Q)} (h : a ≤ b) :
    interpret Q a ≤ interpret Q b :=
  iSup_le fun q => interpret_at (q.property.trans h)

/-- A reduction respects every retained decision, even when the
reduction is not a weakening of its full condition. -/
theorem reduces_interpret (hQ : Complete Q) {q : Q} {p : P} (hr : Reduces Q q p)
    {a : PosetRO (↥Q)} (hp : condition p ≤ interpret Q a) : condition q ≤ a := by
  apply (condition_le_iff _ _).mpr
  apply (regularize_roSet _ _).mp
  intro r hrq
  obtain ⟨t, htr, htp⟩ := hr r hrq
  obtain ⟨u, hut, d, hud⟩ := condition_choose ((condition_mono htp).trans hp)
  have hmem := (condition_le_iff _ _).mp hud
  obtain ⟨v, hvu, hvd⟩ :=
    (lower_mem_double (principalDown P d.val.val) u).mp hmem u le_rfl
  obtain ⟨s, hsr, hsd⟩ := hQ.reflectCompat r d.val
    ⟨v, hvu.trans (hut.trans htr), hvd⟩
  exact ⟨s, hsr, (condition_le_iff _ _).mp ((condition_mono hsd).trans d.property)⟩

theorem interpret_le_iff (hQ : Complete Q) (a b : PosetRO (↥Q)) :
    interpret Q a ≤ interpret Q b ↔ a ≤ b := by
  refine ⟨?_, interpret_mono⟩
  intro h q hq
  exact (condition_le_iff _ _).mp (reduces_interpret hQ (reduces_self q)
    ((interpret_at ((condition_le_iff _ _).mpr hq)).trans h))

theorem interpret_of_reductions (hQ : Complete Q) {b : PosetRO P} {a : PosetRO (↥Q)}
    (h : ∀ p : P, condition p ≤ b → ∀ q : Q, Reduces Q q p → condition q ≤ a) :
    b ≤ interpret Q a := by
  intro p hp
  apply (regularize_roSet _ _).mp
  intro t ht
  obtain ⟨q, hq⟩ := hQ.reduction t
  obtain ⟨s, hsq, hst⟩ := hq q le_rfl
  have ha := h t ((condition_mono ht).trans ((condition_le_iff _ _).mpr hp)) q hq
  exact ⟨s, hst, (condition_le_iff _ _).mp ((condition_mono hsq).trans (interpret_at ha))⟩

/-- This identifies the quotient formula by its universal property. -/
theorem quotient_adjunction (hQ : Complete Q) (b : PosetRO P) (a : PosetRO (↥Q)) :
    quotientPossible Q b ≤ a ↔ b ≤ interpret Q a := by
  constructor
  · intro h
    apply interpret_of_reductions hQ
    intro p hp q hq
    exact (iSup_le_iff.mp (iSup_le_iff.mp h ⟨p, hp⟩) ⟨q, hq⟩)
  · intro h
    exact iSup_le fun p => iSup_le fun q =>
      reduces_interpret hQ q.property (p.property.trans h)

theorem quotient_interpret (hQ : Complete Q) (a : PosetRO (↥Q)) :
    quotientPossible Q (interpret Q a) = a := by
  apply le_antisymm ((quotient_adjunction hQ _ _).mpr le_rfl)
  exact (interpret_le_iff hQ _ _).mp ((quotient_adjunction hQ _ _).mp le_rfl)

theorem interpret_inf (hQ : Complete Q) (a b : PosetRO (↥Q)) :
    interpret Q (a ⊓ b) = interpret Q a ⊓ interpret Q b := by
  apply le_antisymm (le_inf (interpret_mono inf_le_left) (interpret_mono inf_le_right))
  exact interpret_of_reductions hQ fun _ hp _ hr =>
    le_inf (reduces_interpret hQ hr (hp.trans inf_le_left))
      (reduces_interpret hQ hr (hp.trans inf_le_right))

theorem interpret_iSup {I : Type*} (hQ : Complete Q) (F : I → PosetRO (↥Q)) :
    interpret Q (⨆ i, F i) = ⨆ i, interpret Q (F i) := by
  refine le_antisymm ?_ (iSup_le fun i => interpret_mono (le_iSup F i))
  intro p hp
  apply (roSet_iSup_any _ _).mpr
  intro t ht
  obtain ⟨q, hq⟩ := hQ.reduction t
  have hsup := reduces_interpret hQ hq
    ((condition_mono ht).trans ((condition_le_iff _ _).mpr hp))
  obtain ⟨r, hrq, i, hri⟩ := condition_choose hsup
  obtain ⟨s, hsr, hst⟩ := hq r hrq
  exact ⟨s, hst, i, (condition_le_iff _ _).mp ((condition_mono hsr).trans (interpret_at hri))⟩

theorem interpret_bot (Q : Set P) : interpret Q ⊥ = ⊥ :=
  bot_unique (iSup_le fun q => (condition_nonzero q.val (bot_unique q.property)).elim)

theorem interpret_compl (hQ : Complete Q) (a : PosetRO (↥Q)) :
    interpret Q aᶜ = (interpret Q a)ᶜ := by
  apply le_antisymm
  · apply le_compl_iff_disjoint_right.mpr
    rw [disjoint_iff, ← interpret_inf hQ, compl_inf_eq_bot, interpret_bot]
  · apply interpret_of_reductions hQ
    intro p hp q hq
    apply (condition_le_iff _ _).mpr
    apply (lower_mem_hnot _ _).mpr
    intro r hr hra
    obtain ⟨s, hsr, hsp⟩ := hq r hr
    have ha := (condition_mono hsr).trans (interpret_at ((condition_le_iff _ _).mpr hra))
    exact (lower_mem_hnot _ _).mp ((condition_le_iff _ _).mp hp) s hsp
      ((condition_le_iff _ _).mp ha)

/-- Exact quotient membership for a ground condition. -/
theorem quotient_condition (hQ : Complete Q) (q : Q) (p : P) :
    condition q ≤ quotientPossible Q (condition p) ↔ Reduces Q q p := by
  constructor
  · intro h r hr
    by_contra hn
    have hd : condition p ≤ interpret Q (condition r)ᶜ := by
      apply interpret_of_reductions hQ
      intro t ht d hdt
      apply (condition_le_iff _ _).mpr
      apply (lower_mem_hnot _ _).mpr
      intro e he her
      obtain ⟨f, hfe, hfr⟩ := (lower_mem_double (principalDown (↥Q) r) e).mp her e le_rfl
      obtain ⟨u, huf, hut⟩ := hdt f (hfe.trans he)
      obtain ⟨v, hvu, hvp⟩ := (lower_mem_double (principalDown P p) t).mp
        ((condition_le_iff _ _).mp ht) u hut
      exact hn ⟨v, hvu.trans (huf.trans (show f.val ≤ r.val from hfr)), hvp⟩
    have hh := (condition_mono hr).trans (h.trans ((quotient_adjunction hQ _ _).mpr hd))
    exact condition_nonzero r (bot_unique (by
      simpa only [inf_compl_eq_bot] using le_inf (le_refl (condition r)) hh))
  · intro hr
    unfold quotientPossible
    exact le_iSup_of_le ⟨p, le_rfl⟩ (le_iSup_of_le ⟨q, hr⟩ le_rfl)

theorem readable_trace {ρ κ : Cardinal.{u}} {H : Table P κ} {G : Labels P ρ κ}
    (hQ : Complete Q) (hH : ∀ k l, Readable Q (H k l))
    (hG : ∀ r l, Readable Q (G.cell r l)) (k : Carrier κ) (r : Carrier ρ) :
    Readable Q (trace H G k r) := by
  choose A hA using hH k
  choose B hB using hG r
  refine ⟨⨆ l, B l ⊓ A l, ?_⟩
  rw [interpret_iSup hQ]
  simp only [trace, interpret_inf hQ, hA, hB]

end IU1637
