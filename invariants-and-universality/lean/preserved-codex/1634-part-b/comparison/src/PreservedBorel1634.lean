import ProductProbe1634

/-! §16.3.4(b). The full product obstruction under mere preservation
of κ in the left factor. The choices of the particular right sections
of the probe names can vary with the left generic. Absence of a named
surjection ensures one row can still avoid all of their supports. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal Order Set IU1631 IU1632 EastonGround EastonBV EastonBV.Name IU1637Cohen
universe u
variable {P : Type u} [Preorder P] {κ : Cardinal.{u}}

/-- The target is the right lift of the very same Cohen rectangle. -/
theorem no_preserved_read (hk : succ ℵ₀ < κ)
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hh : (cardinalCollapseTruth κ : PosetRO P) = ⊥)
    (e : (Color κ × Probe.{u}) ↪ Coord κ)
    (c : Code (ProductRO P κ)) (v : Values (ProductRO P κ)) (T : Test (ProductRO P κ))
    (f : Color κ → RealName (ProductRO P κ)) (g : Probe.{u} → RealName (ProductRO P κ)) :
    c.reads v T ⊓ (⨅ i, ⨅ j, same (T (f i) (g j)) (rightLift P (target e i j))) = ⊥ := by
  apply bot_unique
  rintro ⟨base,q⟩ hbase
  have : Nonempty P := ⟨base⟩
  obtain ⟨p,hp,d,hd⟩ := section_tree hP (add_ccc κ) c base
  obtain ⟨A,hA,ha⟩ := support_code d
  obtain ⟨D,hD,hdq⟩ := support_bit (condition q)
  choose z hz using fun j => probe_list hP hk e (A ∪ D) (hA.union hD) (g j)
  obtain ⟨p',hp',i,hi⟩ := omit_row hk hh z p
  obtain ⟨t,ht,x,hx⟩ := local_section hP (add_ccc κ) (f i) p'
  obtain ⟨U,hU,hu⟩ := support_family x
  obtain ⟨j,hj⟩ := fresh_probe e i (U ∪ dom q)
    (hU.union (le_aleph0_iff_set_countable.mp q.small.le))
  obtain ⟨r,hr,y,S,hy,hy',had,hs'⟩ := hz j t i (fun n => (condition_mono ht).trans (hi j n))
  obtain ⟨b,hb,w,hw⟩ := local_section hP (add_ccc κ) (v (f i) (g j)) r
  have hbt := hb.trans hr
  have hbp := (hbt.trans ht).trans hp'
  have hbc : condition (b,q) ≤ condition (base,q) := condition_mono ⟨hbp.trans hp,le_rfl⟩
  have h := hbc.trans ((condition_le_iff _ _).mpr hbase)
  have hc := hd.of_le hbp
  have wf := hc.down_wf ((h.trans inf_le_left).trans inf_le_left)
  have hv := ((((h.trans inf_le_left).trans inf_le_right).trans (iInf_le _ (f i))).trans
    (iInf_le _ (g j)))
  have hstep (k : ℕ) : condition q ≤ same (w k) (d.step x y w k) :=
    hc.down_step (fun n => (hx n).of_le hbt) (fun n => (hy n).of_le hb) hw k
      ((hv.trans inf_le_right).trans (iInf_le _ k))
  have hkeep : Kept (S ∪ U) d := ha.mono (fun _ h' => Or.inl (had (Or.inl h')))
  have hq : Supported (S ∪ U) (condition q) :=
    hdq.mono (fun _ h' => Or.inl (had (Or.inr h')))
  have hs := read_one hkeep (fun n => (hu n).mono subset_union_right)
    (fun n => (hy' n).mono subset_union_left)
    hq wf hstep
  have hcell := ((h.trans inf_le_right).trans (iInf_le _ i)).trans (iInf_le _ j)
  have heq := ((hw 0).equiv (Section.lifted b (target e i j))).down
    (same_trans (hv.trans inf_le_left) hcell)
  have hbit : condition q ≤ same (condition q ⊓ w 0) (target e i j) := by
    refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
    · exact inf_le_right.trans (le_himp_iff.mp (heq.trans inf_le_left))
    · exact le_inf inf_le_left (le_himp_iff.mp (heq.trans inf_le_right))
  exact (no_local_read hs q (e (i,j))
    (fun h' => h'.elim (hs' j) (fun hu' => hj (Or.inl hu')))
    (fun h' => hj (Or.inr h')) hbit).elim

theorem noPreservedProductBorelRectangle (hk : succ ℵ₀ < κ)
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hh : (cardinalCollapseTruth κ : PosetRO P) = ⊥)
    (e : (Color κ × Probe.{u}) ↪ Coord κ) (T : Test (ProductRO P κ)) :
    bitTest T ⊓ productRectangle e T = ⊥ := by
  apply bot_unique
  unfold bitTest productRectangle
  rw [iSup_inf_eq]
  refine iSup_le fun c => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun v => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun f => ?_
  rw [inf_iSup_eq]
  exact iSup_le fun g => (no_preserved_read hk hP hh e c v T f g).le

theorem noPreservedProductBinaryBorel (κ : Cardinal.{u}) (hk : succ ℵ₀ < κ)
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hh : (cardinalCollapseTruth κ : PosetRO P) = ⊥) :
    binaryBorelTruth κ (ProductRO P κ) = ⊥ := by
  apply bot_unique
  refine iSup_le fun T => ?_
  exact (inf_le_inf_left _ (binary_to_productRectangle hk (cells κ hk) T)).trans
    (noPreservedProductBorelRectangle hk hP hh _ T).le

theorem noPreservedProductBorel (κ : Cardinal.{u}) (hk : succ ℵ₀ < κ)
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hh : (cardinalCollapseTruth κ : PosetRO P) = ⊥) :
    borelTruth κ (PosetRO (P × Add κ)) = ⊥ := by
  apply bot_unique
  refine le_trans ?_ (noPreservedProductBinaryBorel κ hk hP hh).le
  refine iSup_le fun F => le_iSup_of_le (fun x y => F x y 0) ?_
  exact inf_le_inf (iInf_le _ 0) (inf_le_right.trans (covers_to_binary F 0))

end IU1634.Borel
#print axioms IU1634.Borel.noPreservedProductBorelRectangle
#print axioms IU1634.Borel.noPreservedProductBinaryBorel
#print axioms IU1634.Borel.noPreservedProductBorel
