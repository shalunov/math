import IUMarkedFreezeTheorem947SpectrumStock

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory TopologicalSpace
open JPCube (Cantor)
open scoped Topology

def support (x : Cantor) : Set ℕ := {i | x i = true}

structure BorelNatIdeal where
  small : Set ℕ → Prop
  finite : ∀ s : Set ℕ, s.Finite → small s
  mono : ∀ a b, a ⊆ b → small b → small a
  union : ∀ a b, small a → small b → small (a ∪ b)
  proper : ¬ small univ
  borel : MeasurableSet {x : Cantor | small (support x)}

theorem idealCode_finite_invariant (I : BorelNatIdeal) {x y : Cantor} (h : CubeTrace.E0 x y) :
    I.small (support x) ↔ I.small (support y) := by
  have go {a b : Cantor} (hd : {j | a j ≠ b j}.Finite) (hA : I.small (support a)) :
      I.small (support b) := by
    apply I.mono _ _ ?_ (I.union _ _ hA (I.finite _ hd))
    intro j hj
    by_cases he : a j = b j
    · exact Or.inl (he.trans hj)
    · exact Or.inr he
  exact ⟨go h,go (h.subset fun _ hn he => hn he.symm)⟩

def bitComplement : Cantor ≃ₜ Cantor where
  toEquiv := ⟨fun x j => !(x j),fun x j => !(x j),
    fun _x => funext fun _j => Bool.not_not _,fun _x => funext fun _j => Bool.not_not _⟩
  continuous_toFun := continuous_pi fun j => (continuous_of_discreteTopology (f := Bool.not)).comp
    (continuous_apply j)
  continuous_invFun := continuous_pi fun j => (continuous_of_discreteTopology (f := Bool.not)).comp
    (continuous_apply j)

theorem support_complement (x : Cantor) : support (bitComplement x) = (support x)ᶜ := by
  ext i
  change (! (x i)) = true ↔ x i ≠ true
  cases h : x i <;> simp

theorem idealCodes_meagre (I : BorelNatIdeal) : IsMeagre {x : Cantor | I.small (support x)} := by
  let A := {x : Cantor | I.small (support x)}
  have h := AnchorLookup.e0_zero_one_on_residual
    (univ_mem : (univ : Set Cantor) ∈ residual Cantor) I.borel
      (fun _ _ _ _ h => idealCode_finite_invariant I h)
  rcases h with hm | hr
  · exact hm
  · have hr' := residual_preimage_open bitComplement.continuous bitComplement.isOpenMap hr
    let : Nonempty Cantor := ⟨fun _ => false⟩
    obtain ⟨a,ha,hac⟩ := (dense_of_mem_residual (inter_mem hr hr')).nonempty
    have hBoth := I.union _ _ ha hac
    rw [support_complement,union_compl_self] at hBoth
    exact (I.proper hBoth).elim

def tackOn (a : Cantor) (n : ℕ) (w : Cantor) : Cantor :=
  fun j => if j < n then a j else w (j-n)

theorem tackOn_properties (a : Cantor) (n : ℕ) :
    Continuous (tackOn a n) ∧ IsOpenMap (tackOn a n) := by
  let e := headTail Bool n
  let g : Cantor → (Fin n → Bool) × Cantor := fun w => (fun i => a i.val,w)
  have hc : Continuous g := continuous_const.prodMk continuous_id
  have ho : IsOpenMap g := by
    intro W hW
    have hEq : g '' W = {(fun i : Fin n => a i.val)} ×ˢ W := by
      ext ⟨p,v⟩
      simp [g,eq_comm,and_comm]
    rw [hEq]
    exact (isOpen_discrete _).prod hW
  exact ⟨e.symm.continuous.comp hc,e.symm.isOpenMap.comp ho⟩

theorem finite_common_block (U : Set Cantor) (hU : IsOpen U) (hUd : Dense U) (n : ℕ) :
    ∃ w : Cantor, ∃ l : ℕ, 0 < l ∧
      ∀ x : Cantor, (∀ k < l, x (n+k) = w k) → x ∈ U := by
  let E : (Fin n → Bool) → Cantor := fun a k => if h : k < n then a ⟨k,h⟩ else false
  let V := ⋂ a : Fin n → Bool, tackOn (E a) n ⁻¹' U
  have hV : IsOpen V := isOpen_iInter_of_finite fun a => hU.preimage (tackOn_properties (E a) n).1
  have hVd : Dense V := dense_iInter_of_isOpen
    (fun a => hU.preimage (tackOn_properties (E a) n).1)
    (fun a => hUd.preimage (tackOn_properties (E a) n).2)
  let : Nonempty Cantor := ⟨fun _ => false⟩
  obtain ⟨w,hw⟩ := hVd.nonempty
  obtain ⟨l,hl,hs⟩ := JPCube.exists_prefix hV hw 1
  refine ⟨w,l,hl,fun x hx => ?_⟩
  let tail (j : ℕ) := x (n+j)
  have hmem : tail ∈ PiNat.cylinder w l := PiNat.mem_cylinder_iff.mpr hx
  have H := mem_iInter.mp (hs hmem) (fun i => x i.val)
  have hEq : tackOn (E (fun i => x i.val)) n tail = x := by
    funext j
    by_cases hj : j < n
    · simp [tackOn,E,hj]
    · simp [tackOn,tail,hj,Nat.add_sub_of_le (Nat.le_of_not_gt hj)]
  exact hEq ▸ H

structure IdealBlocks (I : BorelNatIdeal) where
  cut : ℕ → ℕ
  cut_zero : cut 0 = 0
  strict_cut : StrictMono cut
  finite_whole : ∀ s : Set ℕ, I.small s → {i | Ico (cut i) (cut (i+1)) ⊆ s}.Finite

theorem exists_idealBlocks (I : BorelNatIdeal) : Nonempty (IdealBlocks I) := by
  classical
  let A := {x : Cantor | I.small (support x)}
  have hM : IsMeagre A := idealCodes_meagre I
  obtain ⟨C,hC,hCG,hCd⟩ := mem_residual.mp hM
  obtain ⟨U,hU,hUC⟩ := hCG.eq_iInter_nat
  have hUd (i : ℕ) : Dense (U i) := hCd.mono (hUC ▸ iInter_subset U i)
  let V (i : ℕ) := ⋂ j ∈ (Finset.range (i+1) : Set ℕ), U j
  have hV (i : ℕ) : IsOpen (V i) :=
    (Finset.range (i+1)).finite_toSet.isOpen_biInter (fun j _ => hU j)
  have hVd (i : ℕ) : Dense (V i) :=
    dense_biInter_of_isOpen (fun j _ => hU j)
      (Finset.range (i+1)).finite_toSet.countable (fun j _ => hUd j)
  choose w l hl hW using fun i n => finite_common_block (V i) (hV i) (hVd i) n
  let cut : ℕ → ℕ := Nat.rec 0 fun i n => n + l i n
  have ht (i : ℕ) : cut (i+1) = cut i + l i (cut i) := rfl
  have hs : StrictMono cut := strictMono_nat_of_lt_succ fun i => by rw [ht]; exact Nat.lt_add_of_pos_right (hl i _)
  refine ⟨⟨cut,rfl,hs,?_⟩⟩
  intro s hsI
  let B := {i | Ico (cut i) (cut (i+1)) ⊆ s}
  by_contra hi
  let g : Cantor := fun j => @decide (∃ i ∈ B,
    j ∈ Ico (cut i) (cut (i+1)) ∧ w i (cut i) (j - cut i) = true) (Classical.propDecidable _)
  have hgs : support g ⊆ s := by
    intro j hj
    simp only [support,mem_ofPred_eq,g,decide_eq_true_eq] at hj
    obtain ⟨i,hi,hj',_⟩ := hj
    exact hi hj'
  have hgI : I.small (support g) := I.mono _ _ hgs hsI
  have hgV (i : ℕ) (hiB : i ∈ B) : g ∈ V i := by
    apply hW i (cut i) g
    intro k hk
    have hin : cut i + k ∈ Ico (cut i) (cut (i+1)) := ⟨by omega,by rw [ht]; omega⟩
    cases hval : w i (cut i) k
    · simp only [g,decide_eq_false_iff_not]
      rintro ⟨j,hj,hj',hw⟩
      have he : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have h' := hs.monotone (Nat.succ_le_of_lt h)
          exact (not_lt_of_ge (h'.trans hj'.1)) hin.2
        · have h' := hs.monotone (Nat.succ_le_of_lt h)
          exact (not_lt_of_ge (h'.trans hin.1)) hj'.2
      subst j
      simp only [Nat.add_sub_cancel_left,hval,Bool.false_eq_true] at hw
    · simp only [g,decide_eq_true_eq]
      exact ⟨i,hiB,hin,by simpa only [Nat.add_sub_cancel_left] using hval⟩
  have hCg : g ∈ C := by
    rw [hUC]
    apply mem_iInter.mpr
    intro j
    obtain ⟨i,hiB,hji⟩ := (show B.Infinite from hi).exists_notMem_finset (Finset.range j)
    exact mem_iInter.mp (mem_iInter.mp (hgV i hiB) j) (Finset.mem_range.mpr (by
      have hje : j ≤ i := Nat.le_of_not_gt fun h => hji (Finset.mem_range.mpr h)
      omega))
  exact (hC hCg) hgI

#print axioms idealCodes_meagre
#print axioms exists_idealBlocks
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory
open MarkedRoster (Base Row R T HeadT sameBase)
open EPiToken (EPiDomain epi)
open JPCube (Cantor)
open scoped Topology

def headDifferences (a b : Base) : Set ℕ := {i | (a i).val 0 ≠ (b i).val 0}

def IdealHead (I : BorelNatIdeal) (a b : Base) : Prop :=
    sameBase a b ∧ I.small (headDifferences a b)

theorem idealHead_eqv (I : BorelNatIdeal) : Equivalence (IdealHead I) := by
  constructor
  · intro a
    exact ⟨MarkedRoster.sameBase_equivalence.refl a,I.finite _ (by simp [headDifferences])⟩
  · intro a b h
    exact ⟨MarkedRoster.sameBase_equivalence.symm h.1,
      I.mono (headDifferences b a) (headDifferences a b)
        (fun _ hi he => hi he.symm) h.2⟩
  · intro a b c h1 h2
    refine ⟨MarkedRoster.sameBase_equivalence.trans h1.1 h2.1,I.mono _ _
      ?_ (I.union _ _ h1.2 h2.2)⟩
    intro i hi
    change ((a i).val 0 ≠ (b i).val 0) ∨ ((b i).val 0 ≠ (c i).val 0)
    by_contra! h
    exact hi (h.1.trans h.2)

noncomputable def idealBits (p : Base × Base) : Cantor := by
  classical
  exact fun i => if (p.1 i).val 0 ≠ (p.2 i).val 0 then true else false

theorem measurable_idealBits : Measurable idealBits := by
  classical
  apply measurable_pi_iff.mpr
  intro i
  let h (a : Base) := (a i).val 0
  have hh : Measurable h := (measurable_pi_apply 0).comp
    (measurable_subtype_coe.comp (measurable_pi_apply i))
  have hM := (measurableSet_eq_fun (hh.comp measurable_fst) (hh.comp measurable_snd)).compl
  exact measurable_const.ite hM measurable_const

theorem support_idealBits (p : Base × Base) : support (idealBits p) = headDifferences p.1 p.2 := by
  ext i
  simp [support,idealBits,headDifferences]

theorem idealHead_borel (I : BorelNatIdeal) : MeasurableSet {p : Base × Base | IdealHead I p.1 p.2} := by
  have h := MarkedRoster.measurableSet_sameBase.inter (I.borel.preimage measurable_idealBits)
  rw [show {p : Base × Base | IdealHead I p.1 p.2} =
      {ab | sameBase ab.1 ab.2} ∩ idealBits ⁻¹' {x | I.small (support x)} by
    ext q
    simp only [IdealHead,mem_ofPred_eq,mem_inter_iff,mem_preimage,support_idealBits]]
  exact h

theorem headT_finite (a b : Base) :
    HeadT a b ↔ sameBase a b ∧ (headDifferences a b).Finite := by
  change (sameBase a b ∧ MarkedRoster.eventuallyEqual
    (fun i => (a i).val 0) (fun i => (b i).val 0)) ↔ _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨n,hn⟩
    exact (Set.finite_lt_nat n).subset (fun i hi => lt_of_not_ge fun h => hi (hn i h))
  · intro h
    obtain ⟨n,hn⟩ := h.bddAbove
    refine ⟨n+1,fun i hi => ?_⟩
    by_contra h'
    have := hn (show i ∈ headDifferences a b from h')
    omega

theorem IdealBlocks.cut_ge {I : BorelNatIdeal} (P : IdealBlocks I) (n : ℕ) : n ≤ P.cut n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n hn => exact hn.trans_lt (P.strict_cut (Nat.lt_succ_self n))

theorem IdealBlocks.exists_cross {I : BorelNatIdeal} (P : IdealBlocks I) (n : ℕ) :
    ∃ r, n < P.cut (r+1) := ⟨n,(Nat.lt_succ_self n).trans_le (P.cut_ge (n+1))⟩

noncomputable def IdealBlocks.blockOf {I : BorelNatIdeal} (P : IdealBlocks I) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (P.exists_cross n)

theorem IdealBlocks.blockOf_mem {I : BorelNatIdeal} (P : IdealBlocks I) (n : ℕ) :
    n ∈ Ico (P.cut (P.blockOf n)) (P.cut (P.blockOf n + 1)) := by
  classical
  have hLt : n < P.cut (P.blockOf n + 1) := Nat.find_spec (P.exists_cross n)
  refine ⟨?_,hLt⟩
  cases he : P.blockOf n with
  | zero => simp only [P.cut_zero,Nat.zero_le]
  | succ r =>
      have hr : r < Nat.find (P.exists_cross n) := by
        change r < P.blockOf n
        omega
      exact Nat.le_of_not_gt (Nat.find_min (P.exists_cross n) hr)

theorem IdealBlocks.blockOf_eq {I : BorelNatIdeal} (P : IdealBlocks I) {n r : ℕ}
    (h : n ∈ Ico (P.cut r) (P.cut (r+1))) : P.blockOf n = r := by
  have hx := P.blockOf_mem n
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact (not_lt_of_ge ((P.strict_cut.monotone (Nat.succ_le_of_lt hlt)).trans h.1)) hx.2
  · exact (not_lt_of_ge ((P.strict_cut.monotone (Nat.succ_le_of_lt hgt)).trans hx.1)) h.2

theorem IdealBlocks.blockOf_surj {I : BorelNatIdeal} (P : IdealBlocks I) :
    Surjective P.blockOf := fun r => ⟨P.cut r,P.blockOf_eq ⟨le_rfl,P.strict_cut (Nat.lt_succ_self _)⟩⟩

theorem IdealBlocks.lift_fin {I : BorelNatIdeal} (P : IdealBlocks I) (S : Set ℕ) :
    I.small (P.blockOf ⁻¹' S) ↔ S.Finite := by
  constructor
  · intro h
    exact (P.finite_whole _ h).subset (fun r hr n hn => by
      change P.blockOf n ∈ S
      rwa [P.blockOf_eq hn])
  · intro h
    apply I.finite
    apply (h.biUnion fun r _ => Set.finite_Ico (P.cut r) (P.cut (r+1))).subset
    intro n hn
    exact mem_biUnion hn (P.blockOf_mem n)

noncomputable def blockDuplicate {I : BorelNatIdeal} (P : IdealBlocks I) (a : Base) : Base :=
  fun n => a (P.blockOf n)

theorem blockDuplicate_measurable {I : BorelNatIdeal} (P : IdealBlocks I) :
    Measurable (blockDuplicate P) := measurable_pi_iff.mpr (fun j => measurable_pi_apply (P.blockOf j))

theorem blockDuplicate_reduces {I : BorelNatIdeal} (P : IdealBlocks I) (x y : Base) :
    HeadT x y ↔ IdealHead I (blockDuplicate P x) (blockDuplicate P y) := by
  rw [headT_finite]
  exact and_congr (P.blockOf_surj.forall) (P.lift_fin (headDifferences x y)).symm

theorem headT_to_idealHead (I : BorelNatIdeal) : BorelRed HeadT.r (IdealHead I) := by
  obtain ⟨P⟩ := exists_idealBlocks I
  exact ⟨blockDuplicate P,blockDuplicate_measurable P,blockDuplicate_reduces P⟩

#print axioms blockDuplicate_reduces
#print axioms headT_to_idealHead
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory TopologicalSpace
open MarkedRoster (Base Row R HeadT sameBase Marked T)
open EPiToken (EPiDomain epi)
open JPCube (Cantor)
open scoped Topology

/- This is the same product carrier as the finite-ideal spectrum proof, with
its two coordinate profiles retained rather than folded into HeadT. -/
theorem copy_head_profile (A : Set Base) (hAB : MeasurableSet A) (hAn : ¬ IsMeagre A) :
    ∃ e : Base → Base, Measurable e ∧ range e ⊆ A ∧
      (∀ x y, sameBase x y ↔ sameBase (e x) (e y)) ∧
      (∀ x y, headDifferences x y = headDifferences (e x) (e y)) := by
  let : PolishSpace Row := polishRoster
  let : SecondCountableTopology Row := secondCountableRow
  let : BorelSpace Row := inferInstance
  let : BorelSpace Base := (inferInstance : BorelSpace (ℕ → Row))
  obtain ⟨V,hV,hAV⟩ := hAB.residualEq_isOpen
  have hVn : V.Nonempty := by
    by_contra h
    apply hAn
    change ∀ᶠ x in residual _, x ∉ A
    filter_upwards [eventuallyEqSet_iff.mp hAV] with x hx
    exact fun h' => h ⟨x,hx.mp h'⟩
  let D : Set V := Subtype.val ⁻¹' A
  have hD : D ∈ residual V := by
    have h := residual_preimage_open
      (continuous_subtype_val : Continuous (Subtype.val : V → Base))
      hV.isOpenEmbedding_subtypeVal.isOpenMap
      (eventuallyEqSet_iff.mp hAV)
    filter_upwards [h] with v hv
    exact hv.mpr v.property
  obtain ⟨K,⟨L,hL,hKL⟩,hKD⟩ := CompactProduct.local_fusion_of_any_profiles
    (fun _ : ℕ => RowProfile) (fun _ => rowProfile_cofinal) hV hVn hD
  choose p hp hP_R hP_H using hL
  let e (a : Base) (i : ℕ) : Row := (p i (a i)).val
  refine ⟨e,measurable_pi_iff.mpr (fun i =>
    (measurable_subtype_coe.comp (hp i)).comp (measurable_pi_apply i)),?_ ,?_ ,?_⟩
  · rintro _ ⟨a,rfl⟩
    have hK : e a ∈ (CompactProduct.ambientCandidate K).val := by
      rw [hKL]
      exact fun i _ => (p i (a i)).property
    obtain ⟨z,hz,hze⟩ := hK
    exact hze ▸ hKD hz
  · exact fun x y => forall_congr' fun i => (hP_R i (x i) (y i)).symm
  · intro x y
    ext i
    exact not_congr (hP_H i (x i) (y i)).symm

theorem copy_idealHead_nonmeagre (I : BorelNatIdeal) (A : Set Base) (hAB : MeasurableSet A)
    (hAn : ¬ IsMeagre A) :
    ∃ e : Base → Base, Measurable e ∧ range e ⊆ A ∧
      ∀ x y, IdealHead I x y ↔ IdealHead I (e x) (e y) := by
  obtain ⟨e,he,hA,hR,hD⟩ := copy_head_profile A hAB hAn
  refine ⟨e,he,hA,fun x y => and_congr (hR x y) ?_⟩
  rw [hD x y]

/-- The second clause of marked-roster classification, including actual
Borel ideal, literal Fin lower bound, and every nonmeagre Borel restriction.
This is one clause only, not credit for the five-clause numbered theorem. -/
theorem idealHead_t_and_no_epi_nonmeagre (I : BorelNatIdeal) :
    BorelRed T.r (IdealHead I) ∧
      ∀ (A : Set Base), MeasurableSet A → ¬ IsMeagre A →
        ¬ ∃ f : A → EPiDomain Cantor, Measurable f ∧
          ∀ x y, IdealHead I x.val y.val ↔ epi (f x) (f y) := by
  obtain ⟨d,hd,hdR⟩ := t_has_meager_spectrum_presentation.2.1
  obtain ⟨b,hb,hbR⟩ := headT_to_idealHead I
  have h : BorelRed T.r (IdealHead I) :=
    ⟨b ∘ d,hb.comp hd,fun x y => (hdR x y).trans (hbR _ _)⟩
  refine ⟨h,?_⟩
  intro A hA hAn
  rintro ⟨f,hf,hF⟩
  obtain ⟨c,hc,hcR⟩ := h
  obtain ⟨e,he,heA,heR⟩ := copy_idealHead_nonmeagre I A hA hAn
  let u (x : Marked) : A := ⟨e (c x),heA (mem_range_self _)⟩
  refine FreshMarked.marked_not_epi ⟨f ∘ u,hf.comp (he.comp hc).subtype_mk,?_⟩
  exact fun x y => (hcR x y).trans ((heR _ _).trans (hF (u x) (u y)))

#print axioms copy_head_profile
#print axioms idealHead_t_and_no_epi_nonmeagre
end InvariantsUniversality.MarkedFreeze
