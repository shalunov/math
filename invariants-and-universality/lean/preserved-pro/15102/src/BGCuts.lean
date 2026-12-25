import BGBase

/-! Each letter is a pair (block, slot). A cut acts on all slots at once. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

variable (T : Set Law) (μ : Cardinal.{u}) {Y : Type u}

abbrev F (Y : Type u) := RelativelyFree T (Y × Slot μ)

def mask (A : Set Y) : F T μ Y →* F T μ Y :=
  liftMarking T (relativelyFree_models T _) (fun j => if j.1 ∈ A then markedGenerator T _ j else 1)

theorem mask_gen (A : Set Y) (j : Y × Slot μ) :
    mask T μ A (markedGenerator T _ j) = if j.1 ∈ A then markedGenerator T _ j else 1 :=
  liftMarking_gen _ _ _ _

theorem mask_mask (A B : Set Y) (x : F T μ Y) :
    mask T μ A (mask T μ B x) = mask T μ (A ∩ B) x := by
  have h : (mask T μ A).comp (mask T μ B) = mask T μ (A ∩ B) := by
    apply relativelyFree_ext
    intro j
    by_cases h : j.1 ∈ A <;> by_cases k : j.1 ∈ B <;> simp [mask_gen,h,k]
  exact DFunLike.congr_fun h x

theorem free_restrict (t : Finset (Y × Slot μ)) (j : Y × Slot μ) :
    (freeDeletable T _).restrict t (markedGenerator T _ j) =
      if j ∈ t then markedGenerator T _ j else 1 :=
  (freeDeletable T _).restrict_gen _ _

def cuts (Y : Type u) : FiniteCuts Y (F T μ Y) where
  cut s := mask T μ (s : Set Y)
  cutInter s t x := by rw [mask_mask, Finset.coe_inter]
  cutEmpty x := by
    have h : mask T μ ((∅ : Finset Y) : Set Y) = 1 := by
      apply relativelyFree_ext
      intro j
      simp [mask_gen]
    rw [h]
    rfl
  boundedSupport x := by
    let D := freeDeletable T (Y × Slot μ)
    obtain ⟨s,hs⟩ := D.restrict_finite_support x
    refine ⟨s.image Prod.fst,?_⟩
    have h : (mask T μ (↑(s.image Prod.fst) : Set Y)).comp (D.restrict s) = D.restrict s := by
      apply relativelyFree_ext
      intro j
      by_cases hj : j ∈ s
      · simp only [MonoidHom.comp_apply,Finset.mem_coe,ite_true, D,free_restrict,hj,mask_gen,Finset.mem_image_of_mem Prod.fst hj]
      · simp [D,free_restrict,hj]
    exact (congrArg (mask T μ _) hs.symm).trans ((DFunLike.congr_fun h x).trans hs)

theorem brunnian_bound {c : ℕ} (hc : centralLayer (F T μ Y) c = ⊥)
    (S : Finset Y) (hS : c < S.card) : (cuts T μ Y).brunnian S = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨hfix,herase⟩ := ((cuts T μ Y).brunnian_read S x).mp hx
  let D := freeDeletable T (Y × Slot μ)
  have h (t : Finset (Y × Slot μ)) : D.restrict t x = 1 := by
    induction t using Finset.strongInductionOn
    rename_i t ih
    by_cases ht : c < t.card
    · have hb : D.restrict t x ∈ D.finiteCuts.brunnian t := by
        rw [D.finiteCuts.brunnian_read]
        refine ⟨D.finiteCuts.cut_of_subset (Finset.Subset.refl _) x, ?_⟩
        intro j hj
        rw [show D.restrict t x = D.finiteCuts.cut t x from rfl, D.finiteCuts.cutInter,
          Finset.inter_eq_left.mpr (Finset.erase_subset _ _)]
        exact ih _ (Finset.erase_ssubset hj)
      rw [D.brunnian_above_nilpotencyClass c hc t ht] at hb
      exact Subgroup.mem_bot.mp hb
    · have hmiss : ¬ S ⊆ t.image Prod.fst := by
        intro hsub
        exact ht (hS.trans_le ((Finset.card_le_card hsub).trans Finset.card_image_le))
      obtain ⟨i,hi,hout⟩ := Finset.not_subset.mp hmiss
      have eqn : (D.restrict t).comp (mask T μ (S : Set Y)) =
          (D.restrict t).comp (mask T μ (↑(S.erase i) : Set Y)) := by
        apply relativelyFree_ext
        intro j
        by_cases hj : j.1 = i
        · have ne : j ∉ t := fun p => hout (hj ▸ Finset.mem_image_of_mem Prod.fst p)
          simp [D,mask_gen,free_restrict,hj,hi,ne]
        · simp [D,mask_gen,hj]
      change mask T μ (S : Set Y) x = x at hfix
      have hh : mask T μ (↑(S.erase i) : Set Y) x = 1 := herase i hi
      have e := DFunLike.congr_fun eqn x
      simpa only [MonoidHom.comp_apply, hfix, hh, map_one] using e
  obtain ⟨t,ht⟩ := D.restrict_finite_support x
  exact Subgroup.mem_bot.mpr (ht.symm.trans (h t))

theorem local_generation {c : ℕ} (hc : centralLayer (F T μ Y) c = ⊥)
    (K : Subgroup (F T μ Y)) (hK : (cuts T μ Y).Invariant K) :
    K ≤ Subgroup.closure ((cuts T μ Y).localGenerators K c) :=
  (cuts T μ Y).kernel_le_closure_local K c hK (brunnian_bound T μ hc)

theorem mask_brunnian {S : Finset Y} {x : F T μ Y} (hx : x ∈ (cuts T μ Y).brunnian S)
    (A : Set Y) : mask T μ A x = if (S : Set Y) ⊆ A then x else 1 := by
  obtain ⟨hf,he⟩ := ((cuts T μ Y).brunnian_read S x).mp hx
  change mask T μ (S : Set Y) x = x at hf
  have hm := (congrArg (mask T μ A) hf.symm).trans (mask_mask T μ A _ x)
  split
  · next h => rwa [Set.inter_eq_self_of_subset_right h,hf] at hm
  · next h =>
      obtain ⟨i,hi,ho⟩ := Set.not_subset.mp h
      have hsub : A ∩ (S : Set Y) ⊆ ↑(S.erase i) := by
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun p => ho (p ▸ hj.1),hj.2⟩
      have hh : mask T μ (↑(S.erase i) : Set Y) x = 1 := he i hi
      rw [hm,←Set.inter_eq_self_of_subset_left hsub,←mask_mask,hh,map_one]

#print axioms cuts
#print axioms brunnian_bound
#print axioms local_generation
#print axioms mask_brunnian
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

