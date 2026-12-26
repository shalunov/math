import ProductPreservation1634
import CohenPower1634

/-! Real names in the complete two-stage product of §16.3.4(a).
No cardinality bound is imposed on the closed factor itself. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV EastonBV.Name IU1631 IU1632 IU1637Cohen
universe u
variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- For each product bit, the two cells are complementary. -/
private def twoCells {B : Type u} [CompleteBooleanAlgebra B] (b : B) :
    Index B (ULift.{u} Bool) where
  piece i := if i.down then b else bᶜ
  total := by
    refine top_unique (le_trans (show ⊤ ≤ b ⊔ bᶜ from sup_compl_eq_top.ge) (sup_le ?_ ?_))
    · exact le_iSup_of_le ⟨true⟩ le_rfl
    · exact le_iSup_of_le ⟨false⟩ le_rfl
  apart := by
    rintro ⟨x⟩ ⟨y⟩ e
    cases x <;> cases y
    · exact (e rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (e rfl).elim

/-- A single refinement of the closed factor fixes every bit of a
product real as a name in the right factor. -/
theorem productRealLocal [Nonempty P] [Nonempty Q]
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hQ : DeltaCount.ChainCondition (succ ℵ₀) (@SparseNames.Compatible Q _))
    (f : Color ℵ₀ → PosetRO (P × Q)) (base : P) :
    ∃ p ≤ base, ∃ g : Color ℵ₀ → PosetRO Q,
      leftLift Q (condition p) ≤ beq (bitsName f) (bitsName (rightLift P ∘ g)) := by
  choose ξ hξ using fun i => splitProduct hP hQ (twoCells (f i))
  obtain ⟨p,hp,a,ha⟩ := ro_decide_short _ hP ((mk_ord_toType _).trans_lt (lt_succ ℵ₀))
    (fun i => (ξ i).piece) base (fun i => le_top.trans (ξ i).total.ge)
  let g (i : Color (ℵ₀ : Cardinal.{u})) := (a i).piece ⟨true⟩
  let c := leftLift Q (condition p)
  refine ⟨p,hp,g,?_⟩
  rw [bitsName_eq]
  refine le_iInf fun i => le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · have ht : (⨆ k, rightLift P ((a i).piece k)) = ⊤ := by
      rw [← rightLift_iSup, (a i).total, rightLift_top]
    rw [← inf_top_eq (c ⊓ f i), ← ht, inf_iSup_eq]
    refine iSup_le fun k => ?_
    rcases k with ⟨_ | _⟩
    · have hneg : c ⊓ rightLift P ((a i).piece ⟨false⟩) ≤ (f i)ᶜ :=
        (inf_le_inf_right _ (leftLift_mono Q (ha i))).trans (hξ i (a i) ⟨false⟩)
      exact (le_inf (inf_le_left.trans inf_le_right)
        ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans hneg)).trans
        (inf_compl_eq_bot.le.trans bot_le)
    · exact inf_le_right
  · exact (inf_le_inf_right _ (leftLift_mono Q (ha i))).trans (hξ i (a i) ⟨true⟩)

private theorem right_imp (P : Type u) [Preorder P] (x y : PosetRO Q) :
    rightLift P (x ⇨ y) = (rightLift P x ⇨ rightLift P y) := by
  rw [himp_eq, himp_eq, ← compl_compl (y ⊔ xᶜ), compl_sup,
    rightLift_compl, rightLift_inf, rightLift_compl, rightLift_compl, rightLift_compl,
    compl_inf, compl_compl, compl_compl]

theorem productContinuum [Nonempty P] {κ : Cardinal.{u}}
    (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = succ ℵ₀)
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hCC : DeltaCount.ChainCondition (succ (succ ℵ₀)) (@SparseNames.Compatible P _))
    (hκ : succ ℵ₀ < κ) (hp : κ ^ ℵ₀ = κ) : Power (PosetRO (P × Add κ)) ℵ₀ κ := by
  let B := PosetRO (P × Add κ)
  let N := Color (ℵ₀ : Cardinal.{u})
  have hω : ℵ₀ ≤ κ := (le_succ _).trans hκ.le
  have hcount : #(N → PosetRO (Add κ)) ≤ #(Color κ) := by
    rw [mk_arrow,lift_id,lift_id,show #N = ℵ₀ from mk_ord_toType _,mk_ord_toType]
    exact (power_le_power_right (add_transfer hω hp).size).trans_eq hp
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcount
  let F (i : Color κ) := bitsName (rightLift P ∘ Function.invFun e i)
  let E := namedFamilyValues F
  have hE (x : Name B) : mem x E = sub x (check (ordPreset (ℵ₀ : Cardinal.{u}).ord)) := by
    unfold E
    rw [range_mem]
    refine le_antisymm (iSup_le fun i => ?_) ?_
    · have hs : beq x (F i) ≤ sub x (F i) := by rw [beq_iff]; exact inf_le_left
      refine le_iInf fun j => le_himp_iff.mpr ((sub_apply hs j).trans ?_)
      have hu : (⊤ : B) ≤ sub (F i) (check (ordPreset (ℵ₀ : Cardinal.{u}).ord)) :=
        (bitsName_sub _).ge
      exact (le_inf le_top le_rfl).trans (mem_congr_set (z := x.item j) hu)
    · let a : Cardinal.{u} := ℵ₀
      let f (j : N) := mem (check (ordLabel a.ord j)) x
      have hnorm : sub x (check (ordPreset a.ord)) ≤ beq x (bitsName f) := by
        have hy := normalize_check_subset (ordPreset a.ord)
          (le_refl (sub x (check (ordPreset a.ord))))
        rw [check_ordPreset] at hy ⊢
        exact hy
      refine hnorm.trans (le_of_positive_dense fun ⟨p,q⟩ h => ?_)
      obtain ⟨r,hr,g,hg⟩ := productRealLocal hP (add_ccc κ) f p
      have hx : (r,q) ∈ roSet (beq x (bitsName f)) :=
        (beq x (bitsName f)).val.lower (show (r,q) ≤ (p,q) from ⟨hr,le_rfl⟩) h
      have hf : (r,q) ∈ roSet (beq (bitsName f) (F (e g))) := by
        unfold F
        rw [Function.leftInverse_invFun e.injective g]
        exact hg (a := (r,q)) ((condition_le_iff r _).mp le_rfl)
      refine ⟨(r,q),⟨hr,le_rfl⟩,(condition_le_iff _ _).mp (le_iSup_of_le (e g) ?_)⟩
      exact (le_inf ((condition_le_iff _ _).mpr hx)
        ((condition_le_iff _ _).mpr hf)).trans (beq_trans _ _ _)
  have width (S : Set B) (hs : IsAntichainBV S) : #S ≤ succ ℵ₀ :=
    lt_succ_iff.mp (ro_cc (productCC κ hCH hCC) S hs.1 hs.2)
  let r (i : Color κ) (n : N) := rightLift P (bit ℵ₀ (i,n))
  refine ⟨E,hE,range_small F (zeroColor hω),
    power_lower width (le_succ _) hκ r (mk_ord_toType κ) ?_ E hE⟩
  intro i j hij
  rw [bitsName_eq]
  have hd := congrArg (rightLift P) (add_distinct i j hij)
  simp only [rightLift_iInf,rightLift_inf,right_imp,rightLift_bot] at hd
  exact hd

end IU1634
end
