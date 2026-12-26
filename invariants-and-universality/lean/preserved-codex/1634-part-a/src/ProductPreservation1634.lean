import Product1634
import Cohen1634

/-! Simultaneous cardinal preservation for the complete product in §16.3.4.
The ℵ₂-chain argument uses a common root on the right and the given chain
condition on the left. For ℵ₁ we reduce the countably many queries in a
cofinal map to one section of the right forcing. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1634
open Cardinal Order Set EastonGround EastonBV EastonBV.Name IU1631 IU1632 IU1637Cohen
universe u
variable {P : Type u} [Preorder P]

theorem productCC (κ : Cardinal.{u})
    (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = succ ℵ₀)
    (hCC : DeltaCount.ChainCondition (succ (succ ℵ₀)) (@SparseNames.Compatible P _)) :
    DeltaCount.ChainCondition (succ (succ ℵ₀)) (@SparseNames.Compatible (P × Add κ) _) := by
  classical
  let a : Cardinal.{u} := succ ℵ₀
  let b := succ a
  have ha : ℵ₀ ≤ a := le_succ _
  have hp : a ^< a ≤ a := DeltaCount.successor_small_power le_rfl hCH
  refine DeltaCount.cc_of_stage ?_
  intro f
  obtain ⟨T,hT,R,hR⟩ := DeltaCount.delta_general (isRegular_succ le_rfl) hp
    (fun i => dom (f i).2) (fun i => (f i).2.small.trans_le ha)
  have hr : #R < a := by
    have : Nontrivial (↥T) := Cardinal.one_lt_iff_nontrivial.mp
      ((one_lt_aleph0.trans_le ha).trans ((lt_succ a).trans_eq hT.symm))
    obtain ⟨i,j,hij⟩ := exists_pair_ne (↥T)
    have hs := DeltaCount.root_subset hR i.property j.property (fun h => hij (Subtype.ext h))
    exact (mk_le_mk_of_subset hs).trans_lt ((f i).2.small.trans_le ha)
  let code (i : T) (x : R) : ULift.{u} Bool := ⟨decide ((x.val,true) ∈ (f i).2.graph)⟩
  have hcode : #(R → ULift.{u} Bool) ≤ a :=
    DeltaCount.dependent_codes_card_le hr hp _ (fun _ =>
      (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).le.trans ha)
  obtain ⟨z,hz⟩ := DeltaCount.full_size_fiber (isRegular_succ ha)
    hT.ge (hcode.trans_lt (lt_succ a)) code
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((mk_ord_toType b).trans_le hz)
  let t (i : DeltaCount.Stage b) := (e i).val
  obtain ⟨i,j,hij,p,hi,hj⟩ := DeltaCount.stage_of_cc hCC
    (fun q => ⟨q,le_rfl,le_rfl⟩) (fun i => (f (t i)).1)
  have hne : (t i).val ≠ (t j).val :=
    fun h => hij (e.injective (Subtype.ext (Subtype.ext h)))
  have hd : code (t i) = code (t j) := (e i).property.trans (e j).property.symm
  have read (v : T) (x : R) {c : Bool} (hc : (x.val,c) ∈ (f v).2.graph) :
      (code v x).down = c := by
    cases c
    · exact decide_eq_false fun h => Bool.false_ne_true ((f v).2.functional hc h)
    · exact decide_eq_true hc
  have hright : SparseNames.Compatible (f (t i)).2 (f (t j)).2 := by
    apply compatible_of_agree le_rfl
    intro x d c hd' hc
    have hx : x ∈ R := by
      rw [← hR _ (t i).property _ (t j).property hne]
      exact ⟨mem_dom.mpr ⟨d,hd'⟩, mem_dom.mpr ⟨c,hc⟩⟩
    exact (read (t i) ⟨x,hx⟩ hd').symm.trans
      ((congrArg ULift.down (congrFun hd ⟨x,hx⟩)).trans (read (t j) ⟨x,hx⟩ hc))
  obtain ⟨q,hqi,hqj⟩ := hright
  exact ⟨_,_,hne,(p,q),⟨hi,hqi⟩,⟨hj,hqj⟩⟩

private theorem sectionProtects {Q V : Type u} [Preorder Q] [Nonempty Q] [Preorder V]
    {ρ : Cardinal.{u}} (hρ : ρ < succ ℵ₀)
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hQ : DeltaCount.ChainCondition (succ ℵ₀) (@SparseNames.Compatible Q _))
    (hpr : Protects Q V ρ) : Protects (P × Q) V ρ := by
  intro J hJ F ht hu
  let D (j : J) (p : P) := ∃ a : Index (PosetRO Q) V,
    ∀ i, leftLift Q (condition p) ⊓ rightLift P (a.piece i) ≤ F j i
  have hd (j : J) (p : P) : ∃ r ≤ p, D j r :=
    productLocal hP hQ ⟨F j,ht j,fun _ _ h => hu j _ _ h⟩ p
  have hdown (j : J) {p r : P} (hr : r ≤ p) : D j p → D j r := by
    rintro ⟨a,ha⟩
    exact ⟨a,fun i => (inf_le_inf_right _ (leftLift_mono Q (condition_mono hr))).trans (ha i)⟩
  apply bot_unique
  rintro ⟨base,q⟩ h
  obtain ⟨p,hp,hp'⟩ := meet_small_dense hP (hJ.trans_lt hρ) D hd hdown base
  choose a ha using hp'
  let c := leftLift Q (condition p)
  have hr (j : J) (i : V) : c ⊓ F j i ≤ rightLift P ((a j).piece i) := by
    have htop : (⨆ k, rightLift P ((a j).piece k)) = ⊤ := by
      rw [← rightLift_iSup, (a j).total, rightLift_top]
    rw [← inf_top_eq (c ⊓ F j i), ← htop, inf_iSup_eq]
    refine iSup_le fun k => ?_
    by_cases he : i = k
    · subst k
      exact inf_le_right
    · exact (le_inf (inf_le_left.trans inf_le_right)
        ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (ha j k))).trans
        ((hu j i k he).le_bot.trans bot_le)
  let H (j : J) := (a j).piece
  have hbot := hpr J hJ H (fun j => (a j).total) (fun j _ _ hne => (a j).apart hne)
  have he : c ⊓ CofEvent F ≤ rightLift P (CofEvent H) := by
    unfold CofEvent
    rw [rightLift_iInf]
    refine le_iInf fun b => ?_
    rw [rightLift_iSup]
    apply (inf_le_inf_left c (iInf_le _ b)).trans
    rw [inf_iSup_eq]
    refine iSup_mono fun j => ?_
    rw [rightLift_iSup, inf_iSup_eq]
    exact iSup_mono fun i => hr j i.val
  have hmem : (p,q) ∈ roSet (c ⊓ CofEvent F) :=
    ⟨(condition_le_iff p (condition p)).mp le_rfl, (CofEvent F).val.lower
      (show (p,q) ≤ (base,q) from ⟨hp,le_rfl⟩) h⟩
  rw [hbot, rightLift_bot] at he
  exact (roSet_bot (p,q) (he hmem)).elim

theorem productProtects (κ : Cardinal.{u}) (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = succ ℵ₀)
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hCC : DeltaCount.ChainCondition (succ (succ ℵ₀)) (@SparseNames.Compatible P _))
    {ρ ψ : Cardinal.{u}} (hψ : ψ.IsRegular) (hρψ : ρ < ψ) :
    Protects (P × Add κ) (DeltaCount.Stage ψ) ρ := by
  rcases le_or_gt ψ (succ ℵ₀) with h | h
  · apply sectionProtects (hρψ.trans_le h) hP (add_ccc κ)
    rcases le_or_gt ψ ℵ₀ with h' | h'
    · exact Protects.of_closedBelow hψ hρψ (hρψ.trans_le h') (closedBelow isRegular_aleph0)
    · exact Protects.of_cc hψ hρψ (SparseNames.cc_mono (add_ccc κ) (succ_le_of_lt h'))
  · exact Protects.of_cc hψ hρψ (SparseNames.cc_mono (productCC κ hCH hCC) (succ_le_of_lt h))

theorem productPreserved (κ : Cardinal.{u}) (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = succ ℵ₀)
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hCC : DeltaCount.ChainCondition (succ (succ ℵ₀)) (@SparseNames.Compatible P _))
    (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) :
    (cardinalCollapseTruth μ : PosetRO (P × Add κ)) = ⊥ := by
  let A : Name (PosetRO (P × Add κ)) := check (ordPreset μ.ord)
  refine bot_unique (iSup_le fun J => ?_)
  rw [checkedRoster_mem, iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun G => ?_
  have hn := noInfiniteCardinalCollapse_of_regularCofinalGraph
    (P := P × Add κ) (fun hψ hρψ => productProtects κ hCH hP hCC hψ hρψ) hμ i.toOrd.property G
  exact (le_inf ((inf_le_inf_left _ inf_le_left).trans (functionalGraph_domain_congr A G J _))
    ((inf_le_inf_left _ inf_le_right).trans (coversGraph_domain_congr A G J _))).trans hn.le

end IU1634
end
