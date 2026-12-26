import MixedSupportGateOrigin

/-! Adapted from the user-supplied IU_1772_Checked_Partial/src/WideBank.lean.
Arbitrarily many earlier signed coordinates. Separate the well-order used
for the maximal antichain from the preparation name for each support bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u

namespace MixedSupport.Gate.Bank
open EastonGround Set Cardinal Ordinal Order
variable {P U W : Type u} [Preorder P] [Preorder U] [LinearOrder W]
local notation "B" => PosetRO P

/-- Well-order the alphabet by its own initial ordinal. -/
def wideOrder (U : Type u) : U ↪ DeltaCount.Stage (#U) :=
  Classical.choice ((Cardinal.le_def _ _).1 (mk_ord_toType _).ge)

def wideGreedy (live eligible : U → B) : U → B :=
  greedyActivatedAntichain (wideOrder U) live eligible

theorem wideGreedy_eligible (live eligible : U → B) (g : U) :
    wideGreedy live eligible g ≤ eligible g :=
  greedyActivatedAntichain_eligible (wideOrder U) live eligible g

theorem wideGreedy_guarded_disjoint (live eligible : U → B)
    (g h w : U) (hne : g ≠ h) (hwg : w ≤ g) (hwh : w ≤ h) :
    (wideGreedy live eligible g ⊓ wideGreedy live eligible h) ⊓ live w ≤ ⊥ :=
  greedyActivatedAntichain_guarded_disjoint (wideOrder U) (wideOrder U).injective
    live eligible g h w hne hwg hwh

theorem wideGreedy_covers_eligible (live eligible : U → B)
    (hLive : ∀ g, eligible g ≤ live g) (g : U) :
    eligible g ≤ ⨆ h, wideGreedy live eligible h ⊓ activatedComp live g h :=
  greedyActivatedAntichain_covers_eligible (wideOrder U) live eligible hLive g

/-- A second coordinate with a common lower bound for every pair
does not cost any chain condition. -/
theorem labels {live : U → B} (hCC : ActivatedNamedComparable W U live) :
    ActivatedNamedComparable W (U × W) (fun a => live a.1) := by
  intro A p hA
  let C (i : W) (g : U) := ⨆ z : W, A i (g,z)
  have hC (i : W) : condition p ≤ ⨆ g, C i g ⊓ live g := by
    apply (hA i).trans
    apply iSup_le
    rintro ⟨g,z⟩
    exact le_iSup_of_le g (inf_le_inf (le_iSup (fun z : W => A i (g,z)) z) le_rfl)
  obtain ⟨q,hq,i,j,hij,g,h,w,hwg,hwh,hqA⟩ := hCC C p hC
  obtain ⟨r,hr,x,hx⟩ := condition_choose (D := fun x => A i (g,x))
    (hqA.trans (inf_le_left.trans inf_le_left))
  obtain ⟨s,hs,y,hy⟩ := condition_choose (D := fun y => A j (h,y))
    ((condition_mono hr).trans (hqA.trans (inf_le_left.trans inf_le_right)))
  exact ⟨s,hs.trans (hr.trans hq),i,j,hij,(g,x),(h,y),(w,min x y),
    ⟨hwg,min_le_left _ _⟩,⟨hwh,min_le_right _ _⟩,
    le_inf (le_inf ((condition_mono hs).trans hx) hy)
      ((condition_mono (hs.trans hr)).trans (hqA.trans inf_le_right))⟩

end MixedSupport.Gate.Bank

namespace MixedSupport.Gate.Bank
open LockedRows Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name ShelahActual
variable {Rows U : Type u} {ν : Cardinal.{u}} [Preorder U]
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q" => CoherentRows Rows ν
local notation "B" => PosetRO Q
local notation "N" => Name B
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

omit [Preorder U] in
/-- A mask may record the same ordinal at arbitrarily many different
indices. Membership, in the needed direction, uses the given index. -/
private theorem mask_le (mark : U → V) (A : U → B) (g : U) :
    A g ≤ mem (check (L (mark g))) (earlierMaskName (L ∘ mark) A) := by
  change A g ≤ ⨆ a : U, A a ⊓ beq (check (L (mark g)) : N) (check (L (mark a)))
  exact le_iSup_of_le g (by rw [beq_refl,inf_top_eq])

set_option maxHeartbeats 1200000 in
/-- Compression by a possibly non-injective support bound. -/
theorem activated_bank_bound_by_mark (hν : ν.IsRegular)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (base : V) {H : N} (hH : NamedTransitive H) (J : ActualStation H) (d : V)
    {live : U → B} (hCC : ActivatedNamedComparable V U live)
    (code : U → V) (A : U → B) (hLive : ∀ a, A a ≤ live a)
    (hAnti : ∀ g h w : U, g ≠ h → w ≤ g → w ≤ h → (A g ⊓ A h) ⊓ live w ≤ ⊥)
    (p : Q) (hd : condition p ≤ beq J.top (check (L d)))
    (hJ : condition p ≤ mem (check (ordPreset (succ ν).ord)) J.hull)
    (hA : condition p ≤ mem (earlierMaskName (L ∘ code) A) J.hull) :
    ∃ q ≤ p, ∀ a, d ≤ code a → condition q ≤ (A a)ᶜ := by
  classical
  let W := earlierMaskName (L ∘ code) A
  have hν' := isRegular_succ hν.aleph0_le
  have : Nonempty V := ⟨base⟩
  have : NoMaxOrder V := (noTopOrder_iff_noMaxOrder V).1 (Order.one_lt_cof_iff.1 (by
    rw [DeltaCount.stage_cof hν']
    exact one_lt_aleph0.trans_le hν'.aleph0_le))
  obtain ⟨q,hq,b,hb⟩ := activated_antichain_bounded_by_alphabet
    (coherent_preparation_middle_protection_gch hν hGCH)
    (fun i => Order.lt_succ_iff.1 (DeltaCount.stage_initial_small i)) hCC code A p base hLive
    (fun g h w hne hwg hwh => (inf_le_inf inf_le_right le_rfl).trans (hAnti g h w hne hwg hwh))
  obtain ⟨c,hc⟩ := exists_gt b
  have hSub : condition q ≤ sub W (check (L c)) := by
    apply le_iInf
    intro k
    apply le_himp_iff.2
    change condition q ⊓ A k ≤ mem (check (L (code k)) : N) (check (L c))
    rw [check_ordLabel_mem_exact]
    by_cases hlt : code k < c
    · rw [ite_eq_left hlt]
      exact le_top
    · rw [ite_eq_right hlt]
      exact (le_inf (inf_le_right : condition q ⊓ A k ≤ A k)
        (inf_le_left.trans (hb k (hc.trans_le (le_of_not_gt hlt))))).trans (disjoint_iff_inf_le.1 disjoint_compl_right)
  have hAnt : Antitone (fun j : V => mem (check (L j)) J.hull) := by
    intro x y hxy
    change ordinalTrace L J.hull y ≤ ordinalTrace L J.hull x
    rw [← J.trace x,← J.trace y]
    exact ordinal_name_antitone (succ ν).ord J.top J.ordinal hxy
  have hCap := station_capture_bounded_ordinal_bank J.elementary hH (succ ν).ord W (condition q)
    ((condition_mono hq).trans hA) ((condition_mono hq).trans hJ) hAnt c hSub
  refine ⟨q,hq,fun a ha => ?_⟩
  let e : B := condition q ⊓ A a
  have hWA : e ≤ mem (check (L (code a))) W :=
    inf_le_right.trans (mask_le code A a)
  have hIn : e ≤ mem (check (L (code a))) J.hull := (le_inf inf_le_left hWA).trans (hCap _)
  have heq : e ≤ beq J.top (check (L d)) := inf_le_left.trans ((condition_mono hq).trans hd)
  have hMem := (le_inf le_rfl (hIn.trans (J.trace (code a)).ge)).trans
    (mem_congr_set (z := check (L (code a))) (heq.trans (by rw [beq_iff]; exact inf_le_left)))
  rw [check_ordLabel_mem_exact,ite_eq_right (not_lt_of_ge ha)] at hMem
  exact le_compl_iff_disjoint_right.2 (disjoint_iff_inf_le.2 hMem)


/-- The actual collection of ordinal marks to be present in each relevant hull. -/
def mask (live : U → B) (M : U → V → B) (E : U → B) : N :=
  earlierMaskName (L ∘ Prod.snd : U × V → PSet.{u})
    (fun a => wideGreedy live E a.1 ⊓ leastRead (M a.1) a.2)

set_option maxHeartbeats 1200000 in
theorem bounds (hν : ν.IsRegular)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (base : V) {live : U → B} (hCC : ActivatedNamedComparable V U live)
    (M : U → V → B) (hM : ∀ g, (⨆ v, M g v) = ⊤)
    (E : V × V → U → B) (hE : ∀ t g, E t g ≤ live g)
    {H : N} {J : V → ActualStation H} (hH : NamedTransitive H)
    (hJ : ∀ e, mem (check (ordPreset (succ ν).ord)) (J e).hull = ⊤)
    (hF : ∀ e x y, ordinalTrace L (J e).hull x ⊓ ordinalTrace L (J e).hull y ≤
      mem (mask live M (E (x,y))) (J e).hull) :
    ∀ e d x y p, condition p ≤ printedHeightTest J e d → x < d → y < d →
      ∀ g, condition p ⊓ wideGreedy live (E (x,y)) g ≤ ⨆ v : Iio d, M g v.val := by
  classical
  let A (t : V × V) := wideGreedy live (E t)
  let C (t : V × V) (a : U × V) := A t a.1 ⊓ leastRead (M a.1) a.2
  have hLive (t : V × V) (a : U × V) : C t a ≤ live a.1 :=
    inf_le_left.trans ((wideGreedy_eligible live (E t) a.1).trans (hE t a.1))
  have hAnti (t : V × V) (a b w : U × V) (hne : a ≠ b) (hwa : w ≤ a) (hwb : w ≤ b) :
      (C t a ⊓ C t b) ⊓ live w.1 ≤ ⊥ := by
    by_cases he : a.1 = b.1
    · have hne' : a.2 ≠ b.2 := fun hf => hne (Prod.ext he hf)
      have hd : Disjoint (leastRead (M a.1) a.2) (leastRead (M b.1) b.2) := by
        rw [he]
        exact leastRead_disjoint _ hne'
      exact inf_le_left.trans ((inf_le_inf inf_le_right inf_le_right).trans
        (disjoint_iff_inf_le.1 hd))
    · exact (inf_le_inf (inf_le_inf inf_le_left inf_le_left) le_rfl).trans
        (wideGreedy_guarded_disjoint live (E t) a.1 b.1 w.1 he hwa.1 hwb.1)

  have hBound : ∀ e d x y p, condition p ≤ printedHeightTest J e d → x < d → y < d →
      ∀ a : U × V, d ≤ a.2 → condition p ≤ (C (x,y) a)ᶜ := by
    intro e d x y p hp hx hy g hg
    have hm (v : V) (hv : v < d) : condition p ≤ ordinalTrace L (J e).hull v := by
      have hSub : condition p ≤ sub (check (L d)) (J e).top :=
        hp.trans (by rw [printedHeightTest,beq_iff]; exact inf_le_right)
      have hk := mem_congr_set (z := check (L v)) hSub
      rw [check_ordLabel_mem_exact,ite_eq_left hv,inf_top_eq] at hk
      exact hk.trans ((J e).trace v).le
    have hA := (le_inf (hm x hx) (hm y hy)).trans (hF e x y)
    rw [condition_le_iff]
    apply (regularize_roSet _ _).1
    intro r hr
    obtain ⟨q,hq,hbound⟩ := activated_bank_bound_by_mark hν hGCH base hH (J e) d (labels hCC) Prod.snd
      (C (x,y)) (hLive (x,y)) (hAnti (x,y)) r ((condition_mono hr).trans hp)
      (le_top.trans (hJ e).ge) ((condition_mono hr).trans hA)
    exact ⟨q,hq,(condition_le_iff _ _).1 (hbound g hg)⟩
  intro e d x y p hp hx hy g
  have htotal := (leastRead_cover (M g)).trans (hM g)
  rw [← inf_top_eq (condition p ⊓ wideGreedy live (E (x,y)) g),← htotal,inf_iSup_eq]
  apply iSup_le
  intro v
  by_cases h : v < d
  · exact le_iSup_of_le ⟨v,h⟩ (inf_le_right.trans inf_le_left)
  · have hneg := hBound e d x y p hp hx hy (g,v) (le_of_not_gt h)
    have hzero := disjoint_iff_inf_le.1 (le_compl_iff_disjoint_right.1 hneg)
    rw [inf_assoc]
    exact hzero.trans bot_le

end MixedSupport.Gate.Bank
