import Preservation
import ActualSecondSignedDTwo

/-!
# Preservation on actual checked ordinals

The graph and all quantified variables are arbitrary Boolean-valued W-names.
The membership bounds are part of each formula. Reduction to a Boolean matrix
uses equality transport for Kuratowski pairs and the entries of a checked
ordinal. For finite domains we refine a positive condition finitely many
times, so the results include countable targets and countable cofinalities.
-/

noncomputable section

namespace FixedCardinal

open Cardinal EastonBV EastonBV.Name

universe u

variable {B I J : Type u} [CompleteBooleanAlgebra B]

section Refinement

private theorem refine_rows (R : I → J → B) {b : B} (hb : b ≠ ⊥)
    (hf : b ≤ functionalValue R) (s : Finset I) :
    ∃ c : B, c ≠ ⊥ ∧ c ≤ b ∧ ∀ i ∈ s, (possibleRow c R i).Subsingleton := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨b, hb, le_rfl, by simp⟩
  | insert i s _ ih =>
    obtain ⟨c, hc, hcb, hs⟩ := ih
    rcases (possibleRow c R i).eq_empty_or_nonempty with he | ⟨j, hj⟩
    · refine ⟨c, hc, hcb, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [he]
        exact Set.subsingleton_empty
      exact hs k hk
    have only_j {k : J} (hk : k ∈ possibleRow (c ⊓ R i j) R i) : k = j := by
      by_contra hkj
      have hdis : c ≤ (R i j ⊓ R i k)ᶜ :=
        le_iInf_iff.mp (le_iInf_iff.mp (le_iInf_iff.mp (le_iInf_iff.mp
          (hcb.trans hf) i) j) k) (Ne.symm hkj)
      apply hk
      rw [inf_assoc]
      exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp hdis)
    refine ⟨c ⊓ R i j, hj, inf_le_left.trans hcb, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact fun _ hp _ hq => (only_j hp).trans (only_j hq).symm
    have hsub : possibleRow (c ⊓ R i j) R k ⊆ possibleRow c R k := by
      intro y hy he
      apply hy
      exact bot_unique ((inf_le_inf_right _ inf_le_left).trans he.le)
    exact fun _ hp _ hq => hs k hk (hsub hp) (hsub hq)

private theorem meet_join_witness {b : B} (hb : b ≠ ⊥)
    {f : I → B} (hle : b ≤ ⨆ i, f i) : ∃ i, b ⊓ f i ≠ ⊥ := by
  by_contra hn
  have hd : Disjoint b (⨆ i, f i) :=
    disjoint_iSup_iff.mpr fun i => disjoint_iff.mpr <| Classical.byContradiction
      fun hi => hn ⟨i, hi⟩
  exact hb (hd.eq_bot_of_le hle)

variable (hccc : ∀ (A : Type u) (f : A → B), (∀ a, f a ≠ ⊥) →
  (∀ a c, a ≠ c → Disjoint (f a) (f c)) → Countable A)

include hccc

/-- A positive condition forcing single-valuedness has a positive refinement
on which the possible range is no larger than the domain. -/
theorem ccc_refine_range (R : I → J → B) {b : B} (hb : b ≠ ⊥)
    (hf : b ≤ functionalValue R) :
    ∃ c : B, c ≠ ⊥ ∧ c ≤ b ∧ #(⋃ i, possibleRow c R i) ≤ #I := by
  cases fintypeOrInfinite I with
  | inl h =>
    obtain ⟨c, hc, hcb, hs⟩ := refine_rows R hb hf Finset.univ
    have h1 (i : I) : #(possibleRow c R i) ≤ 1 :=
      (hs i (Finset.mem_univ i)).cardinalMk_le_one
    exact ⟨c, hc, hcb, (mk_iUnion_le _).trans
      ((mul_le_mul_right (ciSup_le' h1) _).trans_eq (mul_one _))⟩
  | inr h =>
    exact ⟨b, hb, le_rfl, (ccc_range_bound hccc R hf).trans_eq
      (Cardinal.mul_aleph0_eq (aleph0_le_mk I))⟩

theorem ccc_no_collapse_all (hIJ : #I < #J) (R : I → J → B) :
    functionalValue R ⊓ surjectiveValue R = ⊥ := by
  by_contra hb
  obtain ⟨c, hc, hcb, hsmall⟩ := ccc_refine_range hccc R hb inf_le_left
  have hs : c ≤ surjectiveValue R := hcb.trans inf_le_right
  have hu : (⋃ i, possibleRow c R i) = Set.univ := by
    refine Set.eq_univ_of_forall fun j => ?_
    obtain ⟨i, hi⟩ := meet_join_witness hc (le_iInf_iff.mp hs j)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  rw [hu, mk_univ] at hsmall
  exact hIJ.not_ge hsmall

theorem ccc_no_cofinal_all [Preorder J] (hIJ : #I < Order.cof J) (R : I → J → B) :
    functionalValue R ⊓ cofinalValue R = ⊥ := by
  by_contra hb
  obtain ⟨c, hc, hcb, hsmall⟩ := ccc_refine_range hccc R hb inf_le_left
  have hs : c ≤ cofinalValue R := hcb.trans inf_le_right
  have hr : IsCofinal (⋃ i, possibleRow c R i) := by
    intro j
    obtain ⟨⟨i, k⟩, hi⟩ := meet_join_witness hc (le_iInf_iff.mp hs j)
    exact ⟨k.val, Set.mem_iUnion.mpr ⟨i, hi⟩, k.property⟩
  exact hIJ.not_ge ((Order.cof_le hr).trans hsmall)

end Refinement

/-- Boolean value of uniqueness of an output in Y at each input in X.
The formula quantifies over all W-names, including names with mixed values. -/
def wFunctional (F X Y : Name B) : B :=
  ⨅ x : Name B, ⨅ y : Name B, ⨅ z : Name B,
    (mem x X ⊓ mem y Y ⊓ mem z Y ⊓
      (mem (namedPair x y) F ⊓ mem (namedPair x z) F)) ⇨ beq y z

/-- Every member of Y is paired in F with some member of X. -/
def wSurjective (F X Y : Name B) : B :=
  ⨅ y : Name B, mem y Y ⇨ ⨆ x : Name B, mem x X ⊓ mem (namedPair x y) F

/-- The graph meets the final segment above each member of Y. The
non-strict order on von Neumann ordinals is membership or equality. -/
def wCofinal (F X Y : Name B) : B :=
  ⨅ t : Name B, mem t Y ⇨ ⨆ x : Name B, ⨆ y : Name B,
    mem x X ⊓ (mem y Y ⊓ (mem (namedPair x y) F ⊓ (mem t y ⊔ beq t y)))

/-- Read the given graph at the checked elements of the two ordinals. -/
def checkedGraph (F : Name B) (a b : Ordinal.{u}) (i : a.ToType) (j : b.ToType) : B :=
  mem (namedPair (check (ordLabel a i)) (check (ordLabel b j))) F

private theorem mem_checked_ord (w : Name B) (a : Ordinal.{u}) :
    mem w (check (ordPreset a)) = ⨆ i : a.ToType, beq w (check (ordLabel a i)) := by
  rw [check_ordPreset]
  simp only [mem, weight, idx, item, top_inf_eq]

private theorem label_mem (a : Ordinal.{u}) (i : a.ToType) :
    mem (check (ordLabel a i) : Name B) (check (ordPreset a)) = ⊤ := by
  rw [mem_checked_ord]
  exact top_unique (le_iSup_of_le i (beq_refl _).ge)

private theorem label_separate {a : Ordinal.{u}} {i j : a.ToType} (h : i ≠ j) :
    beq (check (ordLabel a i) : Name B) (check (ordLabel a j)) = ⊥ := by
  classical
  rw [check_beq, ite_eq_right (fun he => h (ordLabel_inj a i j he))]

private theorem label_order_bot {a : Ordinal.{u}} {i j : a.ToType} (h : ¬ i ≤ j) :
    (mem (check (ordLabel a i) : Name B) (check (ordLabel a j)) ⊔
      beq (check (ordLabel a i)) (check (ordLabel a j))) = ⊥ := by
  classical
  rw [label_separate (fun e => h e.le), sup_bot_eq]
  unfold ordLabel
  rw [mem_checked_ord]
  apply bot_unique
  refine iSup_le fun k => ?_
  have hn : ¬ PSet.Equiv (ordPreset i.toOrd.val) (ordLabel _ k) := by
    intro he
    apply h
    apply Ordinal.ToType.mk.symm.le_iff_le.mp
    change i.toOrd.val ≤ j.toOrd.val
    rw [ordPreset_inj he]
    exact k.toOrd.property.le
  rw [check_beq, ite_eq_right hn]

private theorem checked_order_transport (t y z : Name B) :
    beq y z ⊓ (mem t y ⊔ beq t y) ≤ mem t z ⊔ beq t z := by
  rw [inf_sup_left]
  apply sup_le
  · have h : beq y z ≤ sub y z := by rw [beq_iff]; exact inf_le_left
    exact (mem_congr_set h).trans le_sup_left
  · rw [inf_comm]
    exact (beq_trans _ _ _).trans le_sup_right

theorem wFunctional_le (F : Name B) (a b : Ordinal.{u}) :
    wFunctional F (check (ordPreset a)) (check (ordPreset b)) ≤
      functionalValue (checkedGraph F a b) := by
  refine le_iInf fun i => le_iInf fun j => le_iInf fun k => le_iInf fun hjk => ?_
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  let x : Name B := check (ordLabel a i)
  let y : Name B := check (ordLabel b j)
  let z : Name B := check (ordLabel b k)
  have h := le_iInf_iff.mp (le_iInf_iff.mp (le_iInf_iff.mp
    (le_refl (wFunctional F (check (ordPreset a)) (check (ordPreset b)))) x) y) z
  simp only [x, y, z, label_mem, top_inf_eq, label_separate hjk] at h
  exact le_himp_iff.mp h

theorem wSurjective_le (F : Name B) (a b : Ordinal.{u}) :
    wSurjective F (check (ordPreset a)) (check (ordPreset b)) ≤
      surjectiveValue (checkedGraph F a b) := by
  refine le_iInf fun j => ?_
  unfold wSurjective
  refine (iInf_le _ (check (ordLabel b j))).trans ?_
  rw [label_mem, top_himp]
  apply iSup_le
  intro x
  rw [mem_checked_ord, iSup_inf_eq]
  refine iSup_le fun i => le_iSup_of_le i ?_
  refine (inf_le_inf_right _ ?_).trans (mem_congr_item _ _ F)
  rw [EastonBV.Name.pair_eq, beq_refl, inf_top_eq]

theorem wCofinal_le (F : Name B) (a b : Ordinal.{u}) :
    wCofinal F (check (ordPreset a)) (check (ordPreset b)) ≤
      cofinalValue (checkedGraph F a b) := by
  refine le_iInf fun j => ?_
  unfold wCofinal
  refine (iInf_le _ (check (ordLabel b j))).trans ?_
  rw [label_mem, top_himp]
  refine iSup_le fun x => iSup_le fun y => ?_
  rw [mem_checked_ord, mem_checked_ord, iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [iSup_inf_eq, inf_iSup_eq]
  refine iSup_le fun k => ?_
  by_cases h : j ≤ k
  · refine le_iSup_of_le (i, ⟨k, h⟩) ?_
    unfold checkedGraph
    refine (le_inf ?_ (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans
      (mem_congr_item _ _ F)
    rw [EastonBV.Name.pair_eq]
    exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
  · have hle := checked_order_transport (check (ordLabel b j) : Name B) y
      (check (ordLabel b k))
    rw [label_order_bot h] at hle
    exact (inf_le_right.trans (le_inf inf_le_left
      (inf_le_right.trans inf_le_right))).trans (hle.trans bot_le)

/-- A counterexample would have a domain in K and take values in Y.
The graph, like the domain, ranges over every W-name. -/
def smallerMap (P : Name B → Name B → Name B → B) (K Y : Name B) : B :=
  ⨆ X : Name B, mem X K ⊓ ⨆ F : Name B, wFunctional F X Y ⊓ P F X Y

private theorem move_mem {D : B} {X Z t : Name B}
    (h : D ≤ beq X Z) (ht : D ≤ mem t X) : D ≤ mem t Z := by
  rw [beq_iff] at h
  exact (le_inf le_rfl ht).trans (mem_congr_set (h.trans inf_le_left))

private theorem move_functional (F X Z Y : Name B) :
    beq X Z ⊓ wFunctional F X Y ≤ wFunctional F Z Y := by
  refine le_iInf fun x => le_iInf fun y => le_iInf fun z => le_himp_iff.mpr ?_
  have h := le_himp_iff.mp (le_iInf_iff.mp (le_iInf_iff.mp (le_iInf_iff.mp
    (le_refl (wFunctional F X Y)) x) y) z)
  refine (le_inf (inf_le_left.trans inf_le_right) ?_).trans h
  refine le_inf (le_inf (le_inf ?_ (inf_le_right.trans (inf_le_left.trans
    (inf_le_left.trans inf_le_right)))) (inf_le_right.trans
      (inf_le_left.trans inf_le_right))) (inf_le_right.trans inf_le_right)
  exact move_mem ((inf_le_left.trans inf_le_left).trans (beq_symm X Z).le)
    (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))

private theorem move_surjective (F X Z Y : Name B) :
    beq X Z ⊓ wSurjective F X Y ≤ wSurjective F Z Y := by
  refine le_iInf fun y => le_himp_iff.mpr ?_
  have h := le_himp_iff.mp (le_iInf_iff.mp (le_refl (wSurjective F X Y)) y)
  rw [inf_assoc]
  refine (inf_le_inf_left _ h).trans ?_
  rw [inf_iSup_eq]
  exact iSup_mono fun x => le_inf (move_mem inf_le_left (inf_le_right.trans inf_le_left))
    (inf_le_right.trans inf_le_right)

private theorem move_cofinal (F X Z Y : Name B) :
    beq X Z ⊓ wCofinal F X Y ≤ wCofinal F Z Y := by
  refine le_iInf fun t => le_himp_iff.mpr ?_
  have h := le_himp_iff.mp (le_iInf_iff.mp (le_refl (wCofinal F X Y)) t)
  rw [inf_assoc]
  refine (inf_le_inf_left _ h).trans ?_
  rw [inf_iSup_eq]
  refine iSup_mono fun x => ?_
  rw [inf_iSup_eq]
  exact iSup_mono fun y => le_inf (move_mem inf_le_left (inf_le_right.trans inf_le_left))
    (inf_le_right.trans inf_le_right)

private theorem smallerMap_bot (a : Ordinal.{u}) (Y : Name B)
    (P : Name B → Name B → Name B → B)
    (move : ∀ F X Z Y, beq X Z ⊓ P F X Y ≤ P F Z Y)
    (h : ∀ d < a, ∀ F : Name B,
      wFunctional F (check (ordPreset d)) Y ⊓ P F (check (ordPreset d)) Y = ⊥) :
    smallerMap P (check (ordPreset a)) Y = ⊥ := by
  apply bot_unique
  refine iSup_le fun X => ?_
  rw [mem_checked_ord, iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun F => ?_
  rw [inf_inf_distrib_left]
  exact (inf_le_inf (move_functional F X _ Y) (move F X _ Y)).trans
    (h i.toOrd.val i.toOrd.property F).le

variable (hccc : ∀ (A : Type u) (f : A → B), (∀ a, f a ≠ ⊥) →
  (∀ a c, a ≠ c → Disjoint (f a) (f c)) → Countable A)

include hccc

/-- No W-name witnesses a collapse between these two checked ordinals. -/
theorem ccc_w_no_collapse {a b : Ordinal.{u}} (hab : a.card < b.card) (F : Name B) :
    wFunctional F (check (ordPreset a)) (check (ordPreset b)) ⊓
      wSurjective F (check (ordPreset a)) (check (ordPreset b)) = ⊥ := by
  apply bot_unique
  refine (inf_le_inf (wFunctional_le F a b) (wSurjective_le F a b)).trans ?_
  exact (ccc_no_collapse_all hccc (by rwa [mk_toType, mk_toType]) (checkedGraph F a b)).le

/-- No W-name makes a smaller checked ordinal cofinal in the target. -/
theorem ccc_w_no_cofinal {a b : Ordinal.{u}} (hab : a.card < b.cof) (F : Name B) :
    wFunctional F (check (ordPreset a)) (check (ordPreset b)) ⊓
      wCofinal F (check (ordPreset a)) (check (ordPreset b)) = ⊥ := by
  apply bot_unique
  refine (inf_le_inf (wFunctional_le F a b) (wCofinal_le F a b)).trans ?_
  exact (ccc_no_cofinal_all hccc (by rwa [mk_toType, Ordinal.cof_toType])
    (checkedGraph F a b)).le

/-- For every ground cardinal, including ℵ₀, the Boolean value of a
surjection from any smaller ordinal is bottom. Both existential
quantifiers, over the smaller ordinal and over the graph, are unrestricted. -/
theorem ccc_w_cardinal (κ : Cardinal.{u}) :
    smallerMap (B := B) wSurjective (check (ordPreset κ.ord)) (check (ordPreset κ.ord)) =
      ⊥ := by
  refine smallerMap_bot κ.ord _ _ move_surjective fun d hd F => ccc_w_no_collapse hccc ?_ F
  rw [card_ord]
  exact Cardinal.lt_ord.mp hd

/-- No ordinal below the checked ground cofinality can map cofinally
into the checked ordinal, even if the domain ordinal is a mixed name. -/
theorem ccc_w_cofinality (o : Ordinal.{u}) :
    smallerMap (B := B) wCofinal (check (ordPreset o.cof.ord)) (check (ordPreset o)) = ⊥ := by
  refine smallerMap_bot o.cof.ord _ _ move_cofinal fun d hd F => ccc_w_no_cofinal hccc ?_ F
  exact Cardinal.lt_ord.mp hd

end FixedCardinal
