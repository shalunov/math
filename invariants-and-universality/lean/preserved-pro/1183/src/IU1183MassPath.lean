module
public import IU1183Classification
@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal symmDiff
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra
set_option maxHeartbeats 800000
variable {X J : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Order density on the full event algebra. -/
theorem Splittable.denseEvents (ha : Splittable μ) :
    DenselyOrdered (EventMeasureAlgebra μ) := by
  constructor
  intro a b hab
  let d := b \ a
  have hd : ⊥ < d := bot_lt_iff_ne_bot.mpr fun e => hab.not_ge (sdiff_eq_bot_iff.mp e)
  have hp := eventMass_strictMono μ hd
  rw [eventMass_bot, ← event_ofRep d, eventMass_ofSet] at hp
  obtain ⟨C,hC,hsub,hpos,hlt⟩ := ha _ (rep_measurable d) hp
  let w := ofSet μ hC
  have hw : w ≤ d := by
    rw [← event_ofRep d]
    exact Measure.restrict_mono hsub le_rfl
  have hl : w ≤ b ∧ Disjoint w a := le_sdiff.mp hw
  refine ⟨a ⊔ w,lt_of_le_not_ge le_sup_left (fun h => ?_),
    lt_of_le_not_ge (sup_le hab.le hl.1) (fun h => ?_)⟩
  · have he : w = ⊥ := hl.2.eq_bot_of_le (le_sup_right.trans h)
    rw [← eventMass_ofSet μ hC, show ofSet μ hC = ⊥ from he, eventMass_bot] at hpos
    exact lt_irrefl _ hpos
  · rw [← eventMass_ofSet μ hC, ← eventMass_ofSet μ (rep_measurable d), event_ofRep] at hlt
    exact hlt.not_ge ((eventMass_strictMono μ).monotone (sdiff_le_iff.mpr h))

private theorem chain_upper {s : Set (EventMeasureAlgebra μ)}
    (hs : IsChain (· ≤ ·) s) (hn : s.Nonempty) {t : ℝ} (ht : ∀ a ∈ s, eventMass a ≤ t) :
    eventMass (sSup s) ≤ t := by
  by_contra! h
  obtain ⟨F,hF,hδ⟩ := eventMass_approx s _ (sub_pos.mpr h)
  obtain ⟨a,ha,hfa⟩ := Finset.sup_le_of_le_directed s hn hs.directedOn F
    (fun x hx => ⟨x,hF hx,le_rfl⟩)
  linarith [(eventMass_strictMono μ).monotone hfa, ht a ha]

theorem eventMass_complement (a : EventMeasureAlgebra μ) :
    eventMass aᶜ = μ.real univ - eventMass a := by
  have h := eventMass_modular a aᶜ
  rw [sup_compl_eq_top, inf_compl_eq_bot, eventMass_bot, ← ofSet_top μ, eventMass_ofSet] at h
  linarith

private theorem realizes_aux {M : Type*} [CompleteBooleanAlgebra M] [DenselyOrdered M]
    (f : M → ℝ) (T : ℝ) (hf : StrictMono f) (hb : f ⊥ = 0) (htop : f ⊤ = T)
    (hc : ∀ a, f aᶜ = T - f a)
    (hub : ∀ {s : Set M}, IsChain (· ≤ ·) s → s.Nonempty → ∀ {t : ℝ},
      (∀ a ∈ s, f a ≤ t) → f (sSup s) ≤ t)
    {s : Set M} (hs : IsMaxChain (· ≤ ·) s) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T) :
    ∃ a ∈ s, f a = t := by
  let L := {a ∈ s | f a ≤ t}
  let R := {a ∈ s | t ≤ f a}
  let U := {a : M | aᶜ ∈ R}
  have hl : IsChain (· ≤ ·) L := hs.1.mono (fun _ h => h.1)
  have hu : IsChain (· ≤ ·) U := by
    intro a ha' b hb' _
    exact (hs.1.total hb'.1 ha'.1).imp compl_le_compl_iff_le.mp compl_le_compl_iff_le.mp
  have hn : (⊥ : M) ∈ L := ⟨hs.bot_mem, (hb).trans_le ht⟩
  have hm : (⊥ : M) ∈ U := by
    change (⊥ : M)ᶜ ∈ R
    rw [compl_bot]
    exact ⟨hs.top_mem, by rw [htop]; exact ht'⟩
  have hL := hub hl ⟨_,hn⟩ (t := t) (fun _ h => h.2)
  have hU := hub hu ⟨_,hm⟩ (t := T - t) (by
    intro a h
    have e : t ≤ f aᶜ := h.2
    rw [hc] at e
    linarith only [e])
  have hR (x) (hx : x ∈ R) : (sSup U)ᶜ ≤ x :=
    compl_le_compl_iff_le.mp (by rw [compl_compl]; exact le_sSup (show xᶜ ∈ U from by
      change xᶜᶜ ∈ R; rwa [compl_compl]))
  have hle : sSup L ≤ (sSup U)ᶜ := by
    refine sSup_le fun a ha' => le_compl_comm.mp (sSup_le fun b hb' => ?_)
    rw [le_compl_comm]
    rcases hs.1.total ha'.1 hb'.1 with h | h
    · exact h
    · exact le_of_eq (h.eq_or_lt.resolve_right fun h' =>
        (hf h').not_ge (ha'.2.trans hb'.2)).symm
  have hmem (a) (lo : sSup L ≤ a) (hi : a ≤ (sSup U)ᶜ) : a ∈ s := by
    have eq := hs.2 (hs.1.insert (a := a) (by
      intro b hb _
      rcases le_total (f b) t with h|h
      · exact Or.inr ((le_sSup (show b ∈ L from ⟨hb,h⟩)).trans lo)
      · exact Or.inl (hi.trans (hR b ⟨hb,h⟩)))) (subset_insert _ _)
    exact eq.symm ▸ mem_insert _ _
  have eq : sSup L = (sSup U)ᶜ := by
    refine hle.eq_or_lt.resolve_right fun h => ?_
    obtain ⟨a,h1,h2⟩ := exists_between h
    have ha' := hmem a h1.le h2.le
    rcases le_total (f a) t with h'|h'
    · exact h1.not_ge (le_sSup (show a ∈ L from ⟨ha',h'⟩))
    · exact h2.not_ge (hR a ⟨ha',h'⟩)
  refine ⟨_,hmem _ le_rfl hle,le_antisymm hL ?_⟩
  rw [eq,hc]
  linarith only [hU]

/-- An order-complete maximal chain in the measure algebra has no gaps in mass. -/
theorem chain_realizes (ha : Splittable μ) {s : Set (EventMeasureAlgebra μ)}
    (hs : IsMaxChain (· ≤ ·) s) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ μ.real univ) :
    ∃ a ∈ s, eventMass a = t := by
  let := ha.denseEvents
  exact realizes_aux eventMass (μ.real univ) (eventMass_strictMono μ) (eventMass_bot μ)
    (by rw [← ofSet_top μ, eventMass_ofSet]) eventMass_complement
    (fun h hn _ ht => chain_upper h hn ht) hs ht ht'

theorem Splittable.half (h : Splittable μ) {D : Set X} (mD : MeasurableSet D) :
    ∃ C : Set X, MeasurableSet C ∧ C ⊆ D ∧ μ.real C = μ.real D / 2 := by
  have hn : 0 ≤ μ.real D := measureReal_nonneg
  obtain ⟨a,_,he⟩ := chain_realizes (h.restrict mD) maxChain_spec (t := μ.real D / 2)
    (by linarith) (by rw [measureReal_restrict_apply_univ]; linarith)
  obtain ⟨C,hC,rfl⟩ := event_ofSet_exists a
  rw [eventMass_ofSet,measureReal_restrict_apply hC] at he
  exact ⟨_,hC.inter mD,inter_subset_right,he⟩

#print axioms Splittable.denseEvents
#print axioms chain_realizes
#print axioms Splittable.half
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
