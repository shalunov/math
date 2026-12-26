import Names1638

/-! §16.3.8. Boolean truth of the least size for both palettes.
A list is one W-name. Its length can itself be an ordinal name. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU.Root.Packing
universe u
variable {B J K : Type u} [CompleteBooleanAlgebra B]
    {a b d μ θ : Cardinal.{u}} {r : ℕ} {p : B} {L M : Name B}

/-- The index and label graph from the smaller list still work on the
same Boolean piece if the larger list agrees at the reindexed entries. -/
theorem Wcovers_reindex (e : J → K) (h : p ≤ Wcovers J r a b d L)
    (ht : p ≤ typed (K × (Fin r → Slot b)) d M)
    (he : ∀ (j : J) (t : Fin r → Slot b),
      p ≤ beq (Raw.read L (j,t)) (Raw.read M (e j,t))) :
    p ≤ Wcovers K r a b d M := by
  refine le_inf ht (le_iInf fun D => le_himp_iff.mpr ?_)
  have hc := le_himp_iff.mp ((h.trans inf_le_right).trans (iInf_le _ D))
  refine (le_inf inf_le_left hc).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j => le_iSup_of_le (e j) ?_
  rw [inf_iSup_eq]
  refine iSup_mono fun F => le_inf (inf_le_right.trans inf_le_left)
    (le_iInf fun x => le_iInf fun t => le_himp_iff.mpr ?_)
  have hw : p ⊓ Wwitness r a b L D j F ≤ Wwitness r a b L D j F := inf_le_right
  have hy := le_himp_iff.mp (((hw.trans inf_le_right).trans (iInf_le _ x)).trans (iInf_le _ t))
  exact (le_inf hy (inf_le_left.trans (inf_le_left.trans (he j t)))).trans (beq_trans _ _ _)

/-- The cover predicate is extensional even on proper Boolean pieces. -/
theorem Wcovers_congr (J : Type u) (r : ℕ) (a b d : Cardinal.{u}) (L M : Name B) :
    beq L M ⊓ Wcovers J r a b d L ≤ Wcovers J r a b d M := by
  let q := beq L M ⊓ Wcovers J r a b d L
  have h : q ≤ Wcovers J r a b d L := inf_le_right
  have eq : q ≤ beq L M := inf_le_left
  have hr := (h.trans inf_le_left).trans inf_le_left
  have he := read_congr eq hr
  refine Wcovers_reindex id h (le_inf (reads_congr eq hr) (le_iInf fun k => ?_))
    (fun j t => he (j,t))
  exact (le_inf (he k) (((h.trans inf_le_left).trans inf_le_right).trans (iInf_le _ k))).trans
    (mem_congr_item _ _ _)

/-- Pad a locally typed list to any larger index set. All new entries
are constant and already have the required type on the whole algebra. -/
theorem Wcovers_pad (d₀ : Slot d) (e : J ↪ K) (h : p ≤ Wcovers J r a b d L) :
    ∃ M : Name B, p ≤ Wcovers K r a b d M := by
  let H (j : J) : Named B r b (Slot d) :=
    fun t => array d₀ (h.trans inf_le_left) (j,t)
  let G : K → Named B r b (Slot d) := Function.extend e H (fun _ _ => pureColor B d₀)
  let v (k : K × (Fin r → Slot b)) := denote (G k.1 k.2)
  refine ⟨graph v,Wcovers_reindex e h
    (le_top.trans (graph_typed v (fun k => denote_mem (G k.1 k.2))).ge) ?_⟩
  intro j t
  have hv : v (e j,t) = denote (H j t) := by
    change denote (Function.extend e H _ (e j) t) = _
    rw [e.injective.extend_apply]
  have hread := graph_read v (e j,t)
  rw [hv,beq_symm] at hread
  exact (le_inf (array_at d₀ (h.trans inf_le_left) (j,t)) (le_top.trans hread.ge)).trans
    (beq_trans _ _ _)

/-- Literal existential over all W-name lists on an ordinal roster. -/
def WlistTruth (B : Type u) [CompleteBooleanAlgebra B] (r : ℕ) (a b d : Cardinal.{u})
    (τ : Ordinal.{u}) : B :=
  ⨆ L : Name B, Wcovers τ.ToType r a b d L

theorem budget_iff_WlistTruth (b₀ : Slot b) (d₀ : Slot d) (τ : Ordinal.{u}) :
    Budget p r a b (Slot d) τ.card ↔ p ≤ WlistTruth B r a b d τ := by
  rw [budget_iff_WBudget b₀ d₀]
  constructor
  · rintro ⟨J,hJ,L,hL⟩
    obtain ⟨e⟩ := (Cardinal.le_def J τ.ToType).mp (hJ.trans_eq (mk_toType τ).symm)
    obtain ⟨M,hM⟩ := Wcovers_pad d₀ e hL
    exact le_iSup_of_le M hM
  · intro h
    obtain ⟨L,hL⟩ := Raw.maximum (Wcovers (B := B) τ.ToType r a b d) (Wcovers_congr _ _ _ _ _)
    exact ⟨τ.ToType,(mk_toType τ).le,L,h.trans_eq hL.symm⟩

/-- Vary the length on Boolean pieces, with the specified palettes and
the original checked labels on both sides. -/
def WatLength (r : ℕ) (a b d : Cardinal.{u}) (D : Name B) : B :=
  ⨆ τ : Ordinal.{u}, beq D (check (ordPreset τ)) ⊓ WlistTruth B r a b d τ

theorem WatLength_congr (r : ℕ) (a b d : Cardinal.{u}) (D E : Name B) :
    beq D E ⊓ WatLength r a b d D ≤ WatLength r a b d E := by
  unfold WatLength
  rw [inf_iSup_eq,beq_symm D E]
  exact iSup_mono fun τ => le_inf
    ((inf_le_inf_left _ inf_le_left).trans (beq_trans _ _ _))
    (inf_le_right.trans inf_le_right)

theorem WatLength_checked (r : ℕ) (a b d : Cardinal.{u}) (τ : Ordinal.{u}) :
    WatLength r a b d (check (ordPreset τ) : Name B) = WlistTruth B r a b d τ := by
  classical
  apply le_antisymm
  · apply iSup_le
    intro ν
    rcases eq_or_ne τ ν with rfl | h
    · exact inf_le_right
    rw [check_beq, ite_eq_right (fun e => h (ordPreset_inj e)), bot_inf_eq]
    exact bot_le
  · exact le_iSup_of_le τ (by rw [beq_refl,top_inf_eq])

/-- The cardinal survives, a list of its length exists, and no strictly
shorter ordinal name admits a covering list. -/
def WleastTruth (B : Type u) [CompleteBooleanAlgebra B] (r : ℕ)
    (a b d μ : Cardinal.{u}) : B :=
  (cardinalCollapseTruth μ)ᶜ ⊓
    WatLength r a b d (check (ordPreset μ.ord)) ⊓
    (allNameSome (check (ordPreset μ.ord)) (WatLength r a b d))ᶜ

theorem WleastTruth_top (b₀ : Slot b) (d₀ : Slot d)
    (hcard : (cardinalCollapseTruth μ : B) = ⊥)
    (h : ∀ p : B, ⊥ < p → ∀ τ, Budget p r a b (Slot d) τ ↔ μ ≤ τ) :
    WleastTruth B r a b d μ = ⊤ := by
  by_cases ht : (⊥ : B) < ⊤
  · have hu : WlistTruth B r a b d μ.ord = ⊤ :=
      top_unique ((budget_iff_WlistTruth b₀ d₀ μ.ord).mp ((h _ ht _).mpr (card_ord μ).ge))
    have hn : allNameSome (check (ordPreset μ.ord) : Name B) (WatLength r a b d) = ⊥ := by
      rw [allNameSome_checkOrdinal _ _ (WatLength_congr r a b d)]
      refine iSup_eq_bot.mpr fun i => ?_
      rw [ordLabel,WatLength_checked]
      by_contra ne
      have hp := bot_lt_iff_ne_bot.mpr ne
      exact (lt_ord.mp i.toOrd.property).not_ge
        ((h _ hp _).mp ((budget_iff_WlistTruth b₀ d₀ i.toOrd.val).mpr le_rfl))
    unfold WleastTruth
    rw [hcard,WatLength_checked,hu,hn,compl_bot,inf_idem,inf_idem]
  · exact top_unique ((not_ne_iff.mp (mt bot_lt_iff_ne_bot.mpr ht)).le.trans bot_le)

/-- Both equalities from a spectrum on all positive pieces, including
the actual-name existential and the exclusion of shorter named lengths. -/
theorem WleastTruth_of_spectrum (b₀ : Slot b)
    (hcard : (cardinalCollapseTruth (price θ b a) : B) = ⊥)
    (h : ∀ p : B, ⊥ < p → Spectrum p r a b θ) :
    WleastTruth B r a b 2 (price θ b a) = ⊤ ∧
    WleastTruth B r a b b (price θ b a) = ⊤ :=
  ⟨WleastTruth_top b₀ (bitSlotEquiv ⟨false⟩) hcard
     (fun p hp τ => budget_bits_iff.symm.trans ((h p hp).binary_iff τ)),
   WleastTruth_top b₀ b₀ hcard (fun p hp => (h p hp).full_iff)⟩

end IU1638
end

#print axioms IU1638.Wcovers_reindex
#print axioms IU1638.Wcovers_congr
#print axioms IU1638.Wcovers_pad
#print axioms IU1638.budget_iff_WlistTruth
#print axioms IU1638.WatLength_congr
#print axioms IU1638.WatLength_checked
#print axioms IU1638.WleastTruth_top
#print axioms IU1638.WleastTruth_of_spectrum
