import LowCard1634
import ProductPower1634

/-! §16.3.4(b). Name counting in the full product with Add(ω,ω₂).
The old subsets may be genuine names depending on the entire first factor.
Only a dense part of that order is counted. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV EastonBV.Name IU1631
universe u
variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- The product of the given dense set and the actual finite conditions
has size at most ℵ₃. Its image is dense among positive Boolean values. -/
theorem productDensity
    (hd : ∃ D : Set P, #D ≤ K3 ∧ SparseNames.DenseBelow (fun p => p ∈ D)) :
    DensityLE (PosetRO (P × Add K2.{u})) K3 := by
  obtain ⟨D,hD,hd⟩ := hd
  let g (t : D × Add K2.{u}) := condition (t.1.val,t.2)
  have hsize : #(D × Add K2.{u}) ≤ K3 := by
    rw [mk_prod,lift_id,lift_id,add_size inf2]
    exact (mul_le_mul' hD (le_succ K2)).trans_eq (mul_eq_self inf3)
  refine ⟨Set.range g,mk_range_le.trans hsize,fun b hb => ?_⟩
  have hn : ∃ t, t ∈ roSet b := by
    by_contra! hn
    exact hb (bot_unique (fun t ht => (hn t ht).elim))
  obtain ⟨⟨p,q⟩,ht⟩ := hn
  obtain ⟨r,hr,hrD⟩ := hd p
  refine ⟨g (⟨r,hrD⟩,q),Set.mem_range_self _,?_,?_⟩
  · exact fun e => roSet_bot (r,q) ((condition_le_iff _ _).mp e.le)
  · exact (condition_mono (show (r,q) ≤ (p,q) from ⟨hr,le_rfl⟩)).trans
      ((condition_le_iff _ _).mpr ht)

/-- The antichain version of §16.3.1 gives the bound on the entire
regular-open algebra, even with more than ℵ₃ conditions in the order. -/
theorem productBound [Nonempty P] {ρ : Cardinal.{u}}
    (hd : ∃ D : Set P, #D ≤ K3 ∧ SparseNames.DenseBelow (fun p => p ∈ D))
    (hcc : DeltaCount.ChainCondition (succ ρ) (@SparseNames.Compatible (P × Add K2.{u}) _))
    (hpow : K3 ^ ρ = K3) : #(PosetRO (P × Add K2.{u})) ≤ K3 := by
  let B := PosetRO (P × Add K2.{u})
  let t := Classical.arbitrary (P × Add K2.{u})
  have ht : condition t ≠ ⊥ := fun e => roSet_bot t ((condition_le_iff _ _).mp e.le)
  let : Nontrivial B := ⟨⟨condition t,⊥,ht⟩⟩
  apply Result.size
  apply (((exactTransfer K3 inf3).1 B).2.2 (productDensity hd)).1
  intro A hA hne
  have hsmall : #A ≤ ρ := lt_succ_iff.mp (ro_cc hcc A hA.1 hA.2)
  exact le_antisymm
    ((power_le_power_left (aleph0_pos.trans_le inf3).ne' hsmall).trans_eq hpow)
    (self_le_power _ (Cardinal.one_le_iff_ne_zero.mpr (mk_set_ne_zero_iff.mpr hne)))

private theorem left_imp (Q : Type u) [Preorder Q] (x y : PosetRO P) :
    leftLift Q (x ⇨ y) = (leftLift Q x ⇨ leftLift Q y) := by
  rw [himp_eq,himp_eq,← compl_compl (y ⊔ xᶜ),compl_sup,
    leftLift_compl,leftLift_inf,leftLift_compl,leftLift_compl,leftLift_compl,
    compl_inf,compl_compl,compl_compl]

/-- Equality of the lifted subsets has exactly the lifted Boolean value
of the original equality, including for infinite sets of coordinates. -/
theorem leftLift_bitsName (Q : Type u) [Preorder Q] {a : Cardinal.{u}}
    (f g : Color a → PosetRO P) :
    beq (bitsName (leftLift Q ∘ f)) (bitsName (leftLift Q ∘ g)) =
      leftLift Q (beq (bitsName f) (bitsName g)) := by
  simp only [bitsName_eq,leftLift_iInf,leftLift_inf,left_imp,Function.comp_apply]

/-- Extend the old K₁-subsets to the requested set of coordinates and
lift them to the product. The extension agrees at every old coordinate. -/
theorem productHigherPower [Nonempty P] {ρ a : Cardinal.{u}}
    (hd : ∃ D : Set P, #D ≤ K3 ∧ SparseNames.DenseBelow (fun p => p ∈ D))
    (hcc : DeltaCount.ChainCondition (succ ρ) (@SparseNames.Compatible (P × Add K2.{u}) _))
    (hρ : ℵ₀ ≤ ρ) (hρ3 : ρ < K3) (hpow : K3 ^ ρ = K3)
    (ha : K1 ≤ a) (hp : K3 ^ a = K3)
    (f : Color K3.{u} → Color K1.{u} → PosetRO P)
    (hf : ∀ i j, i ≠ j → beq (bitsName (f i)) (bitsName (f j)) = ⊥) :
    Power (PosetRO (P × Add K2.{u})) a K3 := by
  have hcount : #(PosetRO (P × Add K2.{u})) ^ a ≤ K3 :=
    (power_le_power_right (productBound hd hcc hpow)).trans_eq hp
  obtain ⟨E,hE,he⟩ := power_upper inf3 hcount
  obtain ⟨e⟩ := toSmall ((mk_ord_toType _).trans_le ha)
  let g (i : Color K3.{u}) := Function.extend e (f i) (fun _ => ⊥)
  have hg (i : Color K3.{u}) (j : Color K1.{u}) : g i (e j) = f i j :=
    e.injective.extend_apply _ _ _
  have width (A : Set (PosetRO (P × Add K2.{u}))) (hA : IsAntichainBV A) : #A ≤ ρ :=
    lt_succ_iff.mp (ro_cc hcc A hA.1 hA.2)
  refine ⟨E,hE,he,power_lower width hρ hρ3 (fun i => leftLift (Add K2.{u}) ∘ g i)
    (mk_ord_toType _) ?_ E hE⟩
  intro i j hij
  rw [leftLift_bitsName]
  have hz : beq (bitsName (g i)) (bitsName (g j)) = ⊥ := by
    refine bot_unique (le_trans ?_ (hf i j hij).le)
    rw [bitsName_eq,bitsName_eq]
    refine le_iInf fun k => (iInf_le _ (e k)).trans ?_
    rw [hg,hg]
  rw [hz,leftLift_bot]

/-- The sharper chain bound suffices for the displayed higher power
under ℵ₃^ℵ₁ = ℵ₃ alone. No closure is needed for this equality. -/
theorem productHigher [Nonempty P]
    (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (hCC : DeltaCount.ChainCondition K2 (@SparseNames.Compatible P _))
    (hd : ∃ D : Set P, #D ≤ K3 ∧ SparseNames.DenseBelow (fun p => p ∈ D))
    (hp : K3.{u} ^ K1 = K3)
    (f : Color K3.{u} → Color K1.{u} → PosetRO P)
    (hf : ∀ i j, i ≠ j → beq (bitsName (f i)) (bitsName (f j)) = ⊥) :
    Power (PosetRO (P × Add K2.{u})) K1 K3 :=
  productHigherPower hd (productCC K2 hCH hCC) inf1
    ((lt_succ K1).trans (lt_succ K2)) hp le_rfl hp f hf

/-- Coordinate exchange lets us use the public small-factor theorem
if the combined preparation has only the ℵ₃-chain condition. -/
theorem productCCThree
    (hCC : DeltaCount.ChainCondition K3 (@SparseNames.Compatible P _)) :
    DeltaCount.ChainCondition K3 (@SparseNames.Compatible (P × Add K2.{u}) _) := by
  have hc := DeltaCount.small_factor_product_cc (isRegular_succ inf2)
    ((add_size inf2).trans_lt (lt_succ K2)) hCC
  refine DeltaCount.cc_of_stage fun f => ?_
  obtain ⟨i,j,hij,t,hi,hj⟩ :=
    DeltaCount.stage_of_cc hc (fun p => ⟨p,le_rfl,le_rfl⟩) (fun i => (f i).swap)
  exact ⟨i,j,hij,t.swap,⟨hi.2,hi.1⟩,⟨hj.2,hj.1⟩⟩

/-- If 2^ℵ₂ = ℵ₃ in the ground, the weaker chain bound already gives
both higher powers in the Cohen ending. -/
theorem productHigherBoth [Nonempty P]
    (hCC : DeltaCount.ChainCondition K3 (@SparseNames.Compatible P _))
    (hd : ∃ D : Set P, #D ≤ K3 ∧ SparseNames.DenseBelow (fun p => p ∈ D))
    (hG : (2 : Cardinal.{u}) ^ K2 = K3)
    (f : Color K3.{u} → Color K1.{u} → PosetRO P)
    (hf : ∀ i j, i ≠ j → beq (bitsName (f i)) (bitsName (f j)) = ⊥) :
    Power (PosetRO (P × Add K2.{u})) K1 K3 ∧
    Power (PosetRO (P × Add K2.{u})) K2 K3 := by
  have hp1 : K3.{u} ^ K1 = K3 :=
    SparseSpectrum.successor_power_of_gch inf2 hG (le_succ K1) (aleph0_pos.trans_le inf1).ne'
  have hp2 : K3.{u} ^ K2 = K3 :=
    SparseSpectrum.successor_power_of_gch inf2 hG le_rfl (aleph0_pos.trans_le inf2).ne'
  have h := productCCThree hCC
  exact ⟨productHigherPower hd h inf2 (lt_succ K2) hp2 le_rfl hp1 f hf,
    productHigherPower hd h inf2 (lt_succ K2) hp2 (le_succ K1) hp2 f hf⟩

/-- The displayed arithmetic and cardinal preservation in one and
the same full extension of the original ground. -/
theorem productArithmetic [Nonempty P]
    (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (hP : SparseSpectrum.ClosedBelow K1 P)
    (hCC : DeltaCount.ChainCondition K2 (@SparseNames.Compatible P _))
    (hd : ∃ D : Set P, #D ≤ K3 ∧ SparseNames.DenseBelow (fun p => p ∈ D))
    (hp : K3.{u} ^ K1 = K3)
    (f : Color K3.{u} → Color K1.{u} → PosetRO P)
    (hf : ∀ i j, i ≠ j → beq (bitsName (f i)) (bitsName (f j)) = ⊥) :
    (∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → (cardinalCollapseTruth μ : PosetRO (P × Add K2.{u})) = ⊥) ∧
    Power (PosetRO (P × Add K2.{u})) ℵ₀ K2 ∧
    Power (PosetRO (P × Add K2.{u})) K1 K3 :=
  ⟨productPreserved K2 hCH hP hCC,
    productContinuum hCH hP hCC (lt_succ K1) (lowPowers hCH).2.1,
    productHigher hCH hCC hd hp f hf⟩

end IU1634
end
