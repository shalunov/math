import ProductHigher1634
import ProductNoCollapse1634

/-! §16.3.4. Both higher powers and the continuum in a full product
whose first factor may have only the ℵ₃-chain condition. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}
  {P Q : Type u} [Preorder P] [Preorder Q]

/-- A named list enumerating a set containing κ pairwise distinct names
would give a short partial surjection onto κ. The non-collapse hypothesis
suffices even for a large antichain bound. -/
theorem noShortEnumeration (hh : (cardinalCollapseTruth κ : B) = ⊥)
    (E : Name B) (f : Color κ → Name B)
    (hf : ∀ i, mem (f i) E = ⊤)
    (hne : ∀ i j, i ≠ j → beq (f i) (f j) = ⊥)
    (μ : Cardinal.{u}) (hμ : μ < κ) : Raw.smallValue E μ = ⊥ := by
  by_contra hn
  have hp : ⊥ < Raw.smallValue E μ := bot_lt_iff_ne_bot.mpr hn
  obtain ⟨g,_,hc⟩ := Raw.enumerate hp le_rfl
  let T (j : Color μ) (i : Color κ) := beq (f i) (g j)
  have hu (j : Color μ) (i k : Color κ) (hik : i ≠ k) : Disjoint (T j i) (T j k) := by
    apply disjoint_iff_inf_le.mpr
    unfold T
    rw [beq_symm (f k) (g j)]
    exact (beq_trans _ _ _).trans_eq (hne i k hik)
  have hz := noShortMatrix hh ((mk_ord_toType μ).trans_lt hμ) T hu
  refine hp.not_ge ((le_iInf fun i => ?_).trans hz.le)
  have hi := hc (f i)
  rw [hf,inf_top_eq] at hi
  exact hi

/-- The upper bound requires a covering list of names on Boolean pieces,
not a ground enumeration of the product algebra. -/
theorem powerFromList (hκ : ℵ₀ ≤ κ)
    (hh : (cardinalCollapseTruth κ : B) = ⊥)
    (f : Color κ → Color a → B)
    (hne : ∀ i j, i ≠ j → beq (bitsName (f i)) (bitsName (f j)) = ⊥)
    (D : Color κ → Color a → B)
    (hD : ∀ v : Color a → B, (⨆ j, beq (bitsName v) (bitsName (D j))) = ⊤) :
    Power B a κ := by
  let e (i : Color κ) := bitsName (D i)
  let E := namedFamilyValues e
  have hE (x : Name B) : mem x E = sub x (check (ordPreset a.ord)) := by
    unfold E
    rw [range_mem]
    refine le_antisymm (iSup_le fun i => ?_) ?_
    · have hs : beq x (e i) ≤ sub x (e i) := by rw [beq_iff]; exact inf_le_left
      refine le_iInf fun j => le_himp_iff.mpr ((sub_apply hs j).trans ?_)
      have hu : (⊤ : B) ≤ sub (e i) (check (ordPreset a.ord)) := (bitsName_sub _).ge
      exact (le_inf le_top le_rfl).trans (mem_congr_set (z := x.item j) hu)
    · let v (j : Color a) := mem (check (ordLabel a.ord j)) x
      have hs : sub x (check (ordPreset a.ord)) ≤ beq x (bitsName v) := by
        have h := normalize_check_subset (ordPreset a.ord)
          (le_refl (sub x (check (ordPreset a.ord))))
        rw [check_ordPreset] at h ⊢
        exact h
      apply hs.trans
      rw [← inf_top_eq (beq x (bitsName v)), ← hD v, inf_iSup_eq]
      exact iSup_mono fun j => beq_trans _ _ _
  have hm (i : Color κ) : mem (bitsName (f i)) E = ⊤ := (hE _).trans (bitsName_sub _)
  exact ⟨E,hE,range_small e (zeroColor hκ),noShortEnumeration hh E _ hm hne⟩

/-- Lift the right-factor membership coefficients unchanged. -/
theorem rightLift_bitsName (P : Type u) [Preorder P]
    (f g : Color a → PosetRO Q) :
    beq (bitsName (rightLift P ∘ f)) (bitsName (rightLift P ∘ g)) =
      rightLift P (beq (bitsName f) (bitsName g)) := by
  have himp (x y : PosetRO Q) : rightLift P (x ⇨ y) = (rightLift P x ⇨ rightLift P y) := by
    rw [himp_eq,himp_eq,← compl_compl (y ⊔ xᶜ),compl_sup,
      rightLift_compl,rightLift_inf,rightLift_compl,rightLift_compl,rightLift_compl,
      compl_inf,compl_compl,compl_compl]
  simp only [bitsName_eq,rightLift_iInf,rightLift_inf,himp,Function.comp_apply]

/-- The closed order need preserve only the cardinal of the Cohen
columns. The product need not have the κ-chain condition. -/
theorem productContinuumPreserved [Nonempty P]
    (hP : SparseSpectrum.ClosedBelow K1 P)
    (hh : (cardinalCollapseTruth κ : PosetRO P) = ⊥)
    (hκ : ℵ₀ < κ) (hp : κ ^ ℵ₀ = κ) :
    Power (PosetRO (P × Add κ)) ℵ₀ κ := by
  let N := Color (ℵ₀ : Cardinal.{u})
  have hcount : #(N → PosetRO (Add κ)) ≤ #(Color κ) := by
    rw [mk_arrow,lift_id,lift_id,show #N = ℵ₀ from mk_ord_toType _,mk_ord_toType]
    exact (power_le_power_right (add_transfer hκ.le hp).size).trans_eq hp
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcount
  let r (i : Color κ) (n : N) := IU1637Cohen.bit ℵ₀ (i,n)
  let D (i : Color κ) := rightLift P ∘ Function.invFun e i
  refine powerFromList hκ.le (productPreservedUncountable hP (add_ccc κ) hκ hh)
    (fun i => rightLift P ∘ r i) ?_ D ?_
  · intro i j hij
    rw [rightLift_bitsName,bitsName_eq]
    exact (congrArg (rightLift P) (add_distinct i j hij)).trans (rightLift_bot P)
  · intro v
    refine eq_top_of_all_roSet _ fun ⟨base,q⟩ => ?_
    refine (roSet_iSup _ _).mpr fun t _ => ?_
    obtain ⟨p,hp,g,hg⟩ := productRealLocal hP (add_ccc κ) v t.1
    refine ⟨(p,t.2),⟨hp,le_rfl⟩,e g,?_⟩
    unfold D
    rw [Function.leftInverse_invFun e.injective g]
    exact hg (a := (p,t.2)) ((condition_le_iff p _).mp le_rfl)

/-- Both comparison endings can be read over the original ground.
Only the first factor's ℵ₃-chain condition, its dense set, closure,
cardinal preservation and the old family of ℵ₁-subsets are used. -/
theorem productArithmeticPreserved [Nonempty P]
    (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (hG : (2 : Cardinal.{u}) ^ K2 = K3)
    (hP : SparseSpectrum.ClosedBelow K1 P)
    (hh : ∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → (cardinalCollapseTruth μ : PosetRO P) = ⊥)
    (hCC : DeltaCount.ChainCondition K3 (@SparseNames.Compatible P _))
    (hd : ∃ D : Set P, #D ≤ K3 ∧ SparseNames.DenseBelow (fun p => p ∈ D))
    (f : Color K3.{u} → Color K1.{u} → PosetRO P)
    (hf : ∀ i j, i ≠ j → beq (bitsName (f i)) (bitsName (f j)) = ⊥) :
    (∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → (cardinalCollapseTruth μ : PosetRO (P × Add K2.{u})) = ⊥) ∧
    Power (PosetRO (P × Add K2.{u})) ℵ₀ K2 ∧
    Power (PosetRO (P × Add K2.{u})) K1 K3 ∧
    Power (PosetRO (P × Add K2.{u})) K2 K3 :=
  ⟨productAddPreserved K2 hP hh,
    productContinuumPreserved hP (hh K2 inf2) (inf1.trans_lt (lt_succ _)) (lowPowers hCH).2.1,
    productHigherBoth hCC hd hG f hf⟩

end IU1634
end
