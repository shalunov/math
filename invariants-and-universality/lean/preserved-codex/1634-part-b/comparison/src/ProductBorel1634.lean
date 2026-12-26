import TreeSection1634

/-! §16.3.4(b). No Borel square decoder in the full product with
any countably closed ℵ₂-cc preparation. The first coordinate may have
arbitrarily large density. The argument uses a bounded collection of
possible right sections of each probe label, then decides the one row
label and the one test evaluation by refining only the left coordinate. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal Order Set IU1631 IU1632 EastonGround IU1637Cohen
universe u
variable {P : Type u} [Preorder P] {κ : Cardinal.{u}}

abbrev ProductRO (P : Type u) [Preorder P] (κ : Cardinal.{u}) := PosetRO (P × Add κ)

private theorem union_one {X I : Type u} (hI : #I ≤ succ ℵ₀)
    {S : I → Set X} (h : ∀ i, #(S i) ≤ succ ℵ₀) : #(⋃ i, S i) ≤ succ ℵ₀ := by
  apply lt_succ_iff.mp
  exact (card_iUnion_lt_iff_forall_of_isRegular (isRegular_succ (le_succ ℵ₀))
    (lt_succ_iff.mpr hI)).mpr (fun i => lt_succ_iff.mpr (h i))

/-- One probe has only ℵ₁ possible sections on a predense antichain of
left conditions. Each section uses countably many Cohen coordinates. -/
theorem probe_sections [Nonempty P]
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hCC : DeltaCount.ChainCondition (succ (succ ℵ₀)) (@SparseNames.Compatible P _))
    (x : RealName (ProductRO P κ)) :
    ∃ S : Set (Coord κ), #S ≤ succ ℵ₀ ∧ ∀ base : P,
      ∃ p ≤ base, ∃ y : RealName (RO κ), (∀ n, Section p (x n) (y n)) ∧
        ∀ n, Supported S (y n) := by
  let D (p : P) := ∃ y : RealName (RO κ), ∀ n, Section p (x n) (y n)
  have hd : SparseNames.DenseBelow D := local_section hP (add_ccc κ) x
  obtain ⟨A,hA,ha,hit⟩ := SparseNames.exists_deciding_antichain D hd
  choose y hy using (fun t : A => hA t t.property)
  choose S hS hs using fun t => support_family (y t)
  refine ⟨⋃ t, S t,union_one (lt_succ_iff.mp (hCC A ha)) (fun t =>
    (le_aleph0_iff_set_countable.mpr (hS t)).trans (le_succ _)), ?_⟩
  intro base
  obtain ⟨t,ht,r,hrb,hrt⟩ := hit base
  exact ⟨r,hrb,y ⟨t,ht⟩,fun n => (hy ⟨t,ht⟩ n).of_le hrt,
    fun n => (hs ⟨t,ht⟩ n).mono (subset_iUnion S ⟨t,ht⟩)⟩

/-- The target is the right lift of the very same Cohen rectangle. -/
theorem no_product_read (hk : succ ℵ₀ < κ)
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hCC : DeltaCount.ChainCondition (succ (succ ℵ₀)) (@SparseNames.Compatible P _))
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
  choose E hE he using (fun j => probe_sections hP hCC (g j))
  let S := (A ∪ D) ∪ ⋃ j, E j
  have hS : #S ≤ succ ℵ₀ := by
    refine (mk_union_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_eq_self (le_succ ℵ₀)))
    · exact (le_aleph0_iff_set_countable.mpr (hA.union hD)).trans (le_succ _)
    · exact union_one (mk_ord_toType _).le hE
  obtain ⟨i,hi⟩ := fresh_row hk e S hS
  obtain ⟨t,ht,x,hx⟩ := local_section hP (add_ccc κ) (f i) p
  obtain ⟨U,hU,hu⟩ := support_family x
  obtain ⟨j,hj⟩ := fresh_probe e i (U ∪ dom q)
    (hU.union (le_aleph0_iff_set_countable.mp q.small.le))
  obtain ⟨r,hr,y,hy,hy'⟩ := he j t
  obtain ⟨b,hb,w,hw⟩ := local_section hP (add_ccc κ) (v (f i) (g j)) r
  have hbt := hb.trans hr
  have hbp := hbt.trans ht
  have hbc : condition (b,q) ≤ condition (base,q) := condition_mono ⟨hbp.trans hp,le_rfl⟩
  have h := hbc.trans ((condition_le_iff _ _).mpr hbase)
  have hc := hd.of_le hbp
  have wf := hc.down_wf ((h.trans inf_le_left).trans inf_le_left)
  have hv := ((((h.trans inf_le_left).trans inf_le_right).trans (iInf_le _ (f i))).trans
    (iInf_le _ (g j)))
  have hstep (k : ℕ) : condition q ≤ same (w k) (d.step x y w k) :=
    hc.down_step (fun n => (hx n).of_le hbt) (fun n => (hy n).of_le hb) hw k
      ((hv.trans inf_le_right).trans (iInf_le _ k))
  have hkeep : Kept (S ∪ U) d := ha.mono (fun _ h' => Or.inl (Or.inl (Or.inl h')))
  have hq : Supported (S ∪ U) (condition q) :=
    hdq.mono (fun _ h' => Or.inl (Or.inl (Or.inr h')))
  have hs := read_one hkeep (fun n => (hu n).mono subset_union_right)
    (fun n => (hy' n).mono (fun _ h' => Or.inl (Or.inr (mem_iUnion.mpr ⟨j,h'⟩))))
    hq wf hstep
  have hcell := ((h.trans inf_le_right).trans (iInf_le _ i)).trans (iInf_le _ j)
  have heq := ((hw 0).equiv (Section.lifted b (target e i j))).down
    (same_trans (hv.trans inf_le_left) hcell)
  have hbit : condition q ≤ same (condition q ⊓ w 0) (target e i j) := by
    refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
    · exact inf_le_right.trans (le_himp_iff.mp (heq.trans inf_le_left))
    · exact le_inf inf_le_left (le_himp_iff.mp (heq.trans inf_le_right))
  exact (no_local_read hs q (e (i,j))
    (fun h' => h'.elim (hi j) (fun hu' => hj (Or.inl hu')))
    (fun h' => hj (Or.inr h')) hbit).elim

def productRectangle (e : (Color κ × Probe.{u}) ↪ Coord κ) (T : Test (ProductRO P κ)) :
    ProductRO P κ :=
  ⨆ f : Color κ → RealName (ProductRO P κ), ⨆ g : Probe.{u} → RealName (ProductRO P κ),
    ⨅ i, ⨅ j, same (T (f i) (g j)) (rightLift P (target e i j))

theorem noProductBorelRectangle (hk : succ ℵ₀ < κ)
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hCC : DeltaCount.ChainCondition (succ (succ ℵ₀)) (@SparseNames.Compatible P _))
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
  exact iSup_le fun g => (no_product_read hk hP hCC e c v T f g).le

theorem binary_to_productRectangle (hk : succ ℵ₀ < κ)
    (e : (Color κ × Probe.{u}) ↪ Coord κ) (T : Test (ProductRO P κ)) :
    binaryCovers κ T ≤ productRectangle e T := by
  have hi : #Probe.{u} ≤ #(Color κ) :=
    (mk_ord_toType _).trans_le (hk.le.trans_eq (mk_ord_toType κ).symm)
  obtain ⟨d⟩ := (Cardinal.le_def _ _).mp hi
  have : Nonempty Probe.{u} := colorNonempty (le_succ ℵ₀)
  let a (i k : Color κ) := rightLift P (target e i (Function.invFun d k))
  refine (iInf_le _ a).trans ?_
  refine iSup_le fun f => iSup_le fun g => le_iSup_of_le f
    (le_iSup_of_le (g ∘ d) (le_iInf fun i => le_iInf fun j => ?_))
  simpa only [a, Function.leftInverse_invFun d.injective j, Function.comp_apply] using
    ((iInf_le _ i).trans (iInf_le _ (d j)) :
      (⨅ l, ⨅ k, same (T (f l) (g k)) (a l k)) ≤ same (T (f i) (g (d j))) (a i (d j)))

theorem noProductBinaryBorel (κ : Cardinal.{u}) (hk : succ ℵ₀ < κ)
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hCC : DeltaCount.ChainCondition (succ (succ ℵ₀)) (@SparseNames.Compatible P _)) :
    binaryBorelTruth κ (ProductRO P κ) = ⊥ := by
  apply bot_unique
  refine iSup_le fun T => ?_
  exact (inf_le_inf_left _ (binary_to_productRectangle hk (cells κ hk) T)).trans
    (noProductBorelRectangle hk hP hCC _ T).le

theorem noProductBorel (κ : Cardinal.{u}) (hk : succ ℵ₀ < κ)
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hCC : DeltaCount.ChainCondition (succ (succ ℵ₀)) (@SparseNames.Compatible P _)) :
    borelTruth κ (PosetRO (P × Add κ)) = ⊥ := by
  apply bot_unique
  refine le_trans ?_ (noProductBinaryBorel κ hk hP hCC).le
  refine iSup_le fun F => le_iSup_of_le (fun x y => F x y 0) ?_
  exact inf_le_inf (iInf_le _ 0) (inf_le_right.trans (covers_to_binary F 0))

end IU1634.Borel
#print axioms IU1634.Borel.noProductBorelRectangle
#print axioms IU1634.Borel.noProductBinaryBorel
#print axioms IU1634.Borel.noProductBorel
