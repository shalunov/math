import IUPrintedSmallForcing1771
import Mathlib.Order.Hom.CompleteLattice

noncomputable section
universe u
namespace EastonBV.Bank13B
open EastonGround Cardinal

abbrev Stage := (Ordinal.omega.{u} (1 + 1)).ToType
abbrev Slot := (Ordinal.omega.{u} 1).ToType × ℕ

def label (i : Slot.{u}) : PSet.{u} :=
  groundPair (ordLabel (Ordinal.omega.{u} 1) i.1)
    (ordPreset (i.2 : Ordinal.{u}))

def U : PSet.{u} := PSet.mk Slot.{u} label

def bit {B : Type u} [CompleteBooleanAlgebra B]
    (N : Name B) (i : Slot.{u}) : B :=
  Name.mem (Name.check (label i)) N

def bank {B : Type u} [CompleteBooleanAlgebra B]
    (b : Slot.{u} → B) : Name B :=
  .sup Slot.{u} (fun i => Name.check (label i)) b

variable {P : Type u} {Q : Stage.{u} → Type u}

def supp (c : P ↪ ((ξ : Stage.{u}) → Option (Q ξ)))
    (p : P) : Set Stage.{u} :=
  {ξ | c p ξ ≠ none}

abbrev Cut (c : P ↪ ((ξ : Stage.{u}) → Option (Q ξ)))
    (γ : Stage.{u}) :=
  {p : P // supp c p ⊆ Set.Iio γ}

theorem label_inj (i j : Slot.{u}) (h : PSet.Equiv (label i) (label j)) : i = j := by
  obtain ⟨h₁, h₂⟩ := groundPair_inj h
  exact Prod.ext (ordLabel_inj _ _ _ h₁) (Nat.cast_injective (R := Ordinal.{u}) (ordPreset_inj h₂))

theorem bank_sub {B : Type u} [CompleteBooleanAlgebra B] (b : Slot.{u} → B) :
    Name.sub (bank b) (Name.check U) = ⊤ := by
  apply top_unique
  apply le_iInf
  intro i
  apply le_himp_iff.2
  exact le_top.trans (Name.entry_mem (Name.check U) i)

/-- Decide the original event by refining below its two complementary Boolean values. -/
theorem small_decisions [Preorder P]
    (hcc : DeltaCount.ChainCondition
      (Cardinal.aleph.{u} (1 + 1))
      (@SparseNames.Compatible P _))
    (a : PosetRO P) :
    ∃ D : Set P,
      (∀ p ∈ D, condition p ≤ a ∨ condition p ≤ aᶜ) ∧
      D.Pairwise (fun p q => ¬ SparseNames.Compatible p q) ∧
      (∀ p, ∃ q ∈ D, SparseNames.Compatible p q) ∧
      #D < Cardinal.aleph.{u} (1 + 1) := by
  have hd : SparseNames.DenseBelow (fun p : P => condition p ≤ a ∨ condition p ≤ aᶜ) := by
    intro p
    have h : condition p ≤ ⨆ t : Bool, cond t a aᶜ := by
      rw [← sup_eq_iSup, sup_compl_eq_top]
      exact le_top
    obtain ⟨q, hq, t, ht⟩ := condition_choose h
    refine ⟨q, hq, ?_⟩
    cases t
    · exact Or.inr ht
    · exact Or.inl ht
  obtain ⟨D, hdec, hpair, hmeet⟩ := SparseNames.exists_deciding_antichain _ hd
  exact ⟨D, hdec, hpair, hmeet, hcc D (fun _ hp _ hq => hpair hp hq)⟩

theorem slot_card : #(Slot.{u}) = Cardinal.aleph.{u} 1 := by
  unfold Slot
  rw [mk_prod, Cardinal.lift_uzero, mk_toType, Ordinal.card_omega, mk_nat,
    Cardinal.lift_aleph0, mul_eq_max (aleph0_le_aleph 1) le_rfl,
    max_eq_left (aleph0_le_aleph 1)]

/-- The union ranges over the actual conditions in the chosen antichains. -/
theorem support_union_card_lt
    (c : P ↪ ((ξ : Stage.{u}) → Option (Q ξ)))
    (hcount : ∀ p, (supp c p).Countable)
    (D : Slot.{u} → Set P)
    (hD : ∀ i, #(D i) < Cardinal.aleph.{u} (1 + 1)) :
    #(⋃ i, ⋃ p : D i, supp c p.val) < Cardinal.aleph.{u} (1 + 1) := by
  have hreg := Cardinal.isRegular_aleph_add_one.{u} 1
  have hsmall : Cardinal.aleph.{u} 1 < Cardinal.aleph.{u} (1 + 1) := by
    rw [← succ_aleph]
    exact Order.lt_succ _
  refine (card_iUnion_lt_iff_forall_of_isRegular hreg (slot_card.trans_lt hsmall)).2 fun i =>
    (card_iUnion_lt_iff_forall_of_isRegular hreg (hD i)).2 fun p => ?_
  have hc := mk_le_aleph0_iff.mpr (hcount p.val).to_subtype
  exact (hc.trans (aleph0_le_aleph 1)).trans_lt hsmall

/-- The supremum of the successor ordinals is still a stage and strictly bounds every index. -/
theorem exists_strict_stage {S : Set Stage.{u}}
    (hS : #S < Cardinal.aleph.{u} (1 + 1)) :
    ∃ γ : Stage.{u}, S ⊆ Set.Iio γ := by
  let f : S → Ordinal.{u} := fun ξ => ξ.val.toOrd.val
  have hcof : #S < (Ordinal.omega.{u} (1 + 1)).cof := by
    rwa [Cardinal.cof_omega_add_one]
  have hlt := Ordinal.iSup_add_one_lt_of_lt_cof (f := f) hcof
    (fun ξ => ξ.val.toOrd.property)
  refine ⟨Ordinal.ToType.mk ⟨_, hlt⟩, ?_⟩
  intro ξ hξ
  exact Ordinal.ToType.mk.symm_apply_lt.mp (Ordinal.lt_iSup_add_one f ⟨ξ, hξ⟩)

/-- Positive decisions in the cut recover the original event under the embedding. -/
theorem map_early_join [Preorder P]
    (c : P ↪ ((ξ : Stage.{u}) → Option (Q ξ))) (γ : Stage.{u})
    (e : CompleteLatticeHom (PosetRO (Cut c γ)) (PosetRO P))
    (hprincipal : ∀ q : Cut c γ, e (condition q) = condition q.val)
    (b : PosetRO P) (D : Set P)
    (hdec : ∀ p ∈ D, condition p ≤ b ∨ condition p ≤ bᶜ)
    (hmeet : ∀ p, ∃ q ∈ D, SparseNames.Compatible p q)
    (hcut : ∀ p ∈ D, supp c p ⊆ Set.Iio γ) :
    e (⨆ q : {q : Cut c γ // q.val ∈ D ∧ condition q.val ≤ b},
      condition q.val) = b := by
  simp only [map_iSup, hprincipal]
  refine le_antisymm (iSup_le fun q => q.property.2) ?_
  refine (event_eq_iSup_actual_conditions b).le.trans (iSup_le fun p => ?_)
  rw [condition_le_iff]
  apply (roSet_iSup _ _).2
  intro q hqp
  obtain ⟨s, hs, r, hrq, hrs⟩ := hmeet q
  have hpos : condition s ≤ b := by
    apply (hdec s hs).resolve_right
    intro hneg
    have hr := (condition_mono (hrq.trans hqp)).trans p.property
    exact roSet_bot r ((condition_le_iff _ _).1
      ((le_inf hr ((condition_mono hrs).trans hneg)).trans inf_compl_eq_bot.le))
  exact ⟨r, hrq, ⟨⟨s, hcut s hs⟩, hs, hpos⟩, (condition_le_iff _ _).1 (condition_mono hrs)⟩

theorem bounded_real_bank [Preorder P] [Nonempty P]
    (c : P ↪ ((ξ : Stage.{u}) → Option (Q ξ)))
    (hcount : ∀ p, (supp c p).Countable)
    (hcc : DeltaCount.ChainCondition
      (Cardinal.aleph.{u} (1 + 1))
      (@SparseNames.Compatible P _))
    (e : ∀ γ : Stage.{u},
      CompleteLatticeHom (PosetRO (Cut c γ)) (PosetRO P))
    (hinj : ∀ γ, Function.Injective (e γ))
    (hprincipal : ∀ γ (q : Cut c γ),
      e γ (condition q) = condition q.val)
    (N : Name (PosetRO P))
    (hN : Name.sub N (Name.check U) = ⊤) :
    ∃ (D : Slot.{u} → Set P) (γ : Stage.{u}),
      (∀ i,
        (∀ p ∈ D i, condition p ≤ bit N i ∨
          condition p ≤ (bit N i)ᶜ) ∧
        (D i).Pairwise (fun p q =>
          ¬ SparseNames.Compatible p q) ∧
        (∀ p, ∃ q ∈ D i, SparseNames.Compatible p q) ∧
        #(D i) < Cardinal.aleph.{u} (1 + 1)) ∧
      (⋃ i, ⋃ p : D i, supp c p.val) ⊆ Set.Iio γ ∧
      (let b : Slot.{u} → PosetRO (Cut c γ) := fun i =>
         ⨆ q : {q : Cut c γ //
           q.val ∈ D i ∧ condition q.val ≤ bit N i},
           condition q.val
       let M := bank b
       Name.sub M (Name.check U) = ⊤ ∧
       (∀ i, bit M i = b i) ∧
       (∀ i, e γ (bit M i) = bit N i) ∧
       Name.beq N (bank (fun i => e γ (b i))) = ⊤) := by
  choose D hD using fun i => small_decisions hcc (bit N i)
  obtain ⟨γ, hγ⟩ := exists_strict_stage
    (support_union_card_lt c hcount D (fun i => (hD i).2.2.2))
  refine ⟨D, γ, hD, hγ, ?_⟩
  intro b M
  have he (i : Slot.{u}) : e γ (b i) = bit N i := by
    apply map_early_join c γ (e γ) (hprincipal γ) (bit N i) (D i) (hD i).1 (hD i).2.2.1
    intro p hp ξ hξ
    exact hγ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hξ⟩⟩)
  have hread (i : Slot.{u}) : e γ (bit M i) = bit N i :=
    (congrArg (e γ) (Name.ground_indicator_read label label_inj b i)).trans (he i)
  refine ⟨bank_sub b, fun i => hinj γ ((hread i).trans (he i).symm), hread, ?_⟩
  rw [funext he]
  exact top_unique (Name.normalize_check_subset U hN.ge)

end EastonBV.Bank13B
