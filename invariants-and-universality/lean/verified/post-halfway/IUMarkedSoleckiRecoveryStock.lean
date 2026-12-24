import IUMarkedSoleckiBankStock

namespace InvariantsUniversality.MarkedFreeze.Solecki
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

def embeddedIdeal (I : BorelNatIdeal) (e : ℕ↪ℕ) (h : ¬I.small (range e)) : BorelNatIdeal where
  small s := I.small (e '' s)
  finite s hs := I.finite _ (hs.image e)
  mono s t hst ht := I.mono _ _ (image_mono hst) ht
  union s t hs ht := by rw [image_union]; exact I.union _ _ hs ht
  proper := by simpa only [image_univ] using h
  borel := by
    let fill := slotPaste (fun _=>false) e
    have eH (x : Cantor) : support (fill x)=e '' support x := by
      ext i
      by_cases h : ∃ j,e j=i
      · obtain ⟨j,rfl⟩ := h
        simp only [support,mem_ofPred_eq,fill,slotPaste,e.injective.extend_apply,mem_image]
        exact ⟨fun h=>⟨j,h,rfl⟩,fun ⟨k,hk,hEq⟩=>e.injective hEq ▸ hk⟩
      · have hf : fill x i=false := Function.extend_apply' _ _ _ h
        simp only [support,mem_ofPred_eq,hf,Bool.false_eq_true,false_iff,mem_image]
        rintro ⟨j,_,hj⟩
        exact h ⟨j,hj⟩
    convert (continuous_slotPaste (fun _=>false) e).measurable I.borel using 1
    ext x
    simp only [mem_preimage,mem_ofPred_eq]
    rw [eH]

def blockAvoid (e : ℕ↪ℕ) {I : BorelNatIdeal} (P : IdealBlocks I) : Set Cantor :=
  {x | ∀ n : ℕ,¬ Ico (P.cut n) (P.cut (n+1)) ⊆ e ⁻¹' support x}

theorem blockAvoid_closed (e : ℕ↪ℕ) {I : BorelNatIdeal} (P : IdealBlocks I) :
    IsClosed (blockAvoid e P) := by
  let U (n : ℕ) : Set Cantor := (Ico (P.cut n) (P.cut (n+1))).pi
    (fun j=>{true}) 
  have eU : blockAvoid e P = ⋂ n : ℕ,((fun x : Cantor=>x ∘ e) ⁻¹' U n)ᶜ := by
    ext x
    simp only [blockAvoid,mem_ofPred_eq,mem_iInter,mem_compl_iff,mem_preimage]
    rfl
  rw [eU]
  apply isClosed_iInter
  intro n
  apply IsOpen.isClosed_compl
  have hu : IsOpen (U n) := isOpen_set_pi (Set.finite_Ico _ _) fun _ _=>isOpen_discrete _
  exact hu.preimage (continuous_pi (fun j=>continuous_apply (e j)))

theorem blockAvoid_absorbs (I : BorelNatIdeal) (e : ℕ↪ℕ) (hr : ¬I.small (range e))
    (P : IdealBlocks (embeddedIdeal I e hr)) : Absorbs I (blockAvoid e P) := by
  intro S hS
  have h : (embeddedIdeal I e hr).small (e ⁻¹' S) :=
    I.mono _ _ (image_preimage_subset _ _) hS
  let B := {n | Ico (P.cut n) (P.cut (n+1)) ⊆ e ⁻¹' S}
  have hB : B.Finite := P.finite_whole (e ⁻¹' S) h
  let F := ⋃ n∈B,e '' Ico (P.cut n) (P.cut (n+1))
  have hF : F.Finite := hB.biUnion fun _ _=>(Set.finite_Ico _ _).image _
  obtain ⟨m,hm⟩ := hF.bddAbove
  refine ⟨m+1,fun n hn=>?_⟩
  rw [support_encodeSet] at hn
  have hnB : n∈B := hn.trans (preimage_mono inter_subset_left)
  have hcell : P.cut n∈Ico (P.cut n) (P.cut (n+1)) := ⟨le_rfl,P.strict_cut (Nat.lt_succ_self _)⟩
  have hmem : e (P.cut n)∈F := mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hnB,mem_image_of_mem _ hcell⟩⟩
  exact Nat.not_succ_le_self m ((hn hcell).2.trans (hm hmem))

theorem blockAvoid_hereditary (e : ℕ↪ℕ) {I : BorelNatIdeal} (P : IdealBlocks I) :
    Hereditary (blockAvoid e P) :=
  by intro x y h hy n hn; exact hy n (hn.trans (preimage_mono h))

theorem blockAvoid_rejects_range (e : ℕ↪ℕ) {I : BorelNatIdeal} (P : IdealBlocks I) :
    ∀ m : ℕ, encodeSet (range e∩Ici m)∉blockAvoid e P := by
  intro m h
  have hf : (e ⁻¹' Iio m).Finite := (Set.finite_Iio m).preimage e.injective.injOn
  obtain ⟨b,hb⟩ := hf.bddAbove
  apply h (b+1)
  rw [support_encodeSet]
  intro j hj
  have hle : b+1≤j := (P.strict_cut.id_le (b+1)).trans hj.1
  refine ⟨mem_range_self _,?_⟩
  change m ≤ e j
  exact not_lt.mp (fun hlt=>Nat.not_succ_le_self b (hle.trans (hb hlt)))

theorem ideal_iff_all_big_tails (I : BorelNatIdeal) (S : Set ℕ) :
    I.small S ↔ ∀ K : Set Cantor,BigCompact I K→∃ n,encodeSet (S∩Ici n)∈K := by
  constructor
  · intro h K hK
    exact hK.2.2 S h
  · intro hS
    by_contra hn
    have hInf : S.Infinite := fun hF=>hn (I.finite _ hF)
    let : Infinite S := hInf.to_subtype
    let : Denumerable S := (nonempty_denumerable_iff.mpr ⟨inferInstance,inferInstance⟩).some
    let e : ℕ↪ℕ := (Denumerable.eqv S).symm.toEmbedding.trans (Function.Embedding.subtype S)
    have he : range e=S := by
      ext i
      constructor
      · rintro ⟨j,rfl⟩
        exact ((Denumerable.eqv S).symm j).property
      · intro hi
        exact ⟨Denumerable.eqv S ⟨i,hi⟩,congrArg Subtype.val ((Denumerable.eqv S).symm_apply_apply _)⟩
    let J := embeddedIdeal I e (he.symm ▸ hn)
    obtain ⟨P⟩ := exists_idealBlocks J
    have hK : BigCompact I (blockAvoid e P) := ⟨(blockAvoid_closed e P).isCompact,
      blockAvoid_hereditary e P,blockAvoid_absorbs I e _ P⟩
    obtain ⟨n,hnK⟩ := hS _ hK
    exact blockAvoid_rejects_range e P n (he.symm ▸ hnK)

end
end InvariantsUniversality.MarkedFreeze.Solecki

#print axioms InvariantsUniversality.MarkedFreeze.Solecki.ideal_iff_all_big_tails
