import Antichain1631
import Colors1631

/-! §16.3.1. Counting labelled deciding antichains in a dense set. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1631
open Cardinal IU1632
universe u

variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

def CCC (B : Type u) [CompleteBooleanAlgebra B] : Prop :=
  ∀ A : Set B, IsAntichainBV A → A.Countable

def DensityLE (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : Prop :=
  ∃ D : Set B, #D ≤ κ ∧ ∀ b : B, b ≠ ⊥ → ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ b

/-- Group possible codes by size. Only exponents with κ^δ ≤ κ are used,
and Cantor bounds each such δ strictly below κ. -/
private theorem small_codes {X : Type u} (hκ : ℵ₀ ≤ κ) (hx : #X ≤ κ) :
    #{s : Set X // κ ^ #s ≤ κ} ≤ κ := by
  let I := {i : κ.ord.ToType // κ ^ i.toOrd.val.card ≤ κ}
  let T (i : I) : Set (Set X) := {s | #s ≤ i.val.toOrd.val.card}
  have hT (i : I) : #(T i) ≤ κ :=
    (mk_bounded_set_le X _).trans ((power_le_power_right (max_le hx hκ)).trans i.property)
  have hI : #I ≤ κ := (mk_subtype_le _).trans_eq (mk_ord_toType κ)
  have hcover : {s : Set X | κ ^ #s ≤ κ} ⊆ ⋃ i : I, T i := by
    intro s hs
    have hlt : #s < κ := (cantor' #s (one_lt_aleph0.trans_le hκ)).trans_le hs
    let j : κ.ord.ToType := Ordinal.ToType.mk ⟨(#s).ord, ord_lt_ord.2 hlt⟩
    have hj : j.toOrd.val.card = #s := by
      simp only [j, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply, card_ord]
    exact Set.mem_iUnion.2 ⟨⟨j, by rw [hj]; exact hs⟩, hj.ge⟩
  refine (mk_le_mk_of_subset hcover).trans ((mk_iUnion_le T).trans ?_)
  exact (mul_le_max _ _).trans (max_le (max_le hI (ciSup_le' hT)) hκ)

/-- A code is the graph of the decisions. Predensity, even without a
specified enumeration of the antichain, suffices for uniqueness. -/
private def Codes {X : Type u} {D : Set B} (C : Set (D × X)) (P : Index B X) : Prop :=
  (∀ x ∈ C, x.1.val ≤ P.piece x.2) ∧
  ∀ b : B, b ≠ ⊥ → ∃ x ∈ C, ¬Disjoint b x.1.val

private theorem Codes.le {X : Type u} {D : Set B} {C : Set (D × X)} {P Q : Index B X}
    (hP : Codes C P) (hQ : Codes C Q) (i : X) : P.piece i ≤ Q.piece i := by
  apply disjoint_compl_right_iff.1
  apply disjoint_iff.2
  by_contra hne
  obtain ⟨x, hx, hn⟩ := hP.2 _ hne
  apply hn
  by_cases h : i = x.2
  · subst i
    exact disjoint_compl_left.mono inf_le_right (hQ.1 x hx)
  · exact (P.apart h).mono inf_le_left (hP.1 x hx)

variable [Nontrivial B]

private theorem exists_code {D : Set B} (hκ : ℵ₀ ≤ κ)
    (hd : ∀ b : B, b ≠ ⊥ → ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ b)
    (hpow : ∀ A : Set B, IsAntichainBV A → A.Nonempty → κ ^ #A = κ)
    (P : Index B κ.ord.ToType) :
    ∃ C : {s : Set (D × κ.ord.ToType) // κ ^ #s ≤ κ}, Codes C.val P := by
  let Pos := {b : B // b ≠ ⊥}
  let dec (b : Pos) := b.val ∈ D ∧ ∃ i, b.val ≤ P.piece i
  have hdec : SparseNames.DenseBelow dec := by
    intro b
    have hex : ∃ i, b.val ⊓ P.piece i ≠ ⊥ := by
      by_contra! hn
      have he := iSup_eq_bot.2 hn
      rw [← inf_iSup_eq, P.total, inf_top_eq] at he
      exact b.property he
    obtain ⟨i, hi⟩ := hex
    obtain ⟨d, hdD, hd0, hdi⟩ := hd _ hi
    exact ⟨⟨d, hd0⟩, hdi.trans inf_le_left, hdD, i, hdi.trans inf_le_right⟩
  obtain ⟨S, hS, hapart, hmeet⟩ := SparseNames.exists_deciding_antichain dec hdec
  let A : Set B := {a | ∃ ha : a ≠ ⊥, (⟨a, ha⟩ : Pos) ∈ S}
  have hA : IsAntichainBV A := by
    refine ⟨fun ⟨ha, _⟩ => ha rfl, ?_⟩
    rintro a ⟨ha, haS⟩ b ⟨hb, hbS⟩ h
    apply disjoint_iff.2
    by_contra hn
    exact hapart haS hbS (fun e => h (congrArg Subtype.val e))
      ⟨⟨a ⊓ b, hn⟩, inf_le_left, inf_le_right⟩
  have hp (b : B) (hb : b ≠ ⊥) : ∃ a : A, ¬Disjoint b a.val := by
    obtain ⟨a, ha, r, hrb, hra⟩ := hmeet ⟨b, hb⟩
    exact ⟨⟨a.val, a.property, ha⟩, fun h =>
      r.property (bot_unique ((le_inf hrb hra).trans h.le_bot))⟩
  have hne : A.Nonempty := by
    obtain ⟨a, _⟩ := hp ⊤ top_ne_bot
    exact ⟨a.val, a.property⟩
  have ha (a : A) : a.val ∈ D ∧ ∃ i, a.val ≤ P.piece i := by
    obtain ⟨ha0, haS⟩ := a.property
    exact hS ⟨a.val, ha0⟩ haS
  choose f hf using fun a => (ha a).2
  let g (a : A) : D × κ.ord.ToType := (⟨a.val, (ha a).1⟩, f a)
  have hsize : κ ^ #(Set.range g) ≤ κ :=
    (power_le_power_left (aleph0_pos.trans_le hκ).ne' mk_range_le).trans_eq (hpow A hA hne)
  refine ⟨⟨Set.range g, hsize⟩, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hf a
  · intro b hb
    obtain ⟨a, h⟩ := hp b hb
    exact ⟨g a, ⟨a, rfl⟩, h⟩

theorem count_of_density (hκ : ℵ₀ ≤ κ) (hd : DensityLE B κ)
    (hpow : ∀ A : Set B, IsAntichainBV A → A.Nonempty → κ ^ #A = κ) :
    #(Index B κ.ord.ToType) = κ := by
  obtain ⟨D, hD, hd⟩ := hd
  choose C hC using exists_code hκ hd hpow
  have hinj : Function.Injective C := by
    intro P Q e
    have hQ := hC Q
    rw [← e] at hQ
    exact partition_rigid ((hC P).le hQ)
  have hx : #(D × κ.ord.ToType) ≤ κ := by
    simp only [mk_prod, Cardinal.lift_id, mk_ord_toType]
    exact (mul_le_max _ _).trans (max_le (max_le hD le_rfl) hκ)
  exact le_antisymm ((mk_le_of_injective hinj).trans (small_codes hκ hx))
    ((mk_ord_toType κ).symm.trans_le (mk_le_of_injective (pureColor_injective B κ)))

theorem count_of_ccc (hκ : ℵ₀ ≤ κ) (hccc : CCC B) (hd : DensityLE B κ)
    (hp : κ ^ ℵ₀ = κ) : #(Index B κ.ord.ToType) = κ := by
  apply count_of_density hκ hd
  intro A hA hne
  exact le_antisymm
    ((power_le_power_left (aleph0_pos.trans_le hκ).ne' (hccc A hA).le_aleph0).trans_eq hp)
    (self_le_power κ (Cardinal.one_le_iff_ne_zero.2 (mk_set_ne_zero_iff.2 hne)))

section Poset
open EastonGround
variable {P : Type u} [Preorder P] [Nonempty P]

/-- Transfer the literal hypotheses on a forcing order to its completion.
Only a dense set is required to have size ≤ κ. -/
theorem count_of_ccc_poset (hκ : ℵ₀ ≤ κ)
    (hccc : DeltaCount.ChainCondition (Order.succ ℵ₀) (@SparseNames.Compatible P _))
    (hd : ∃ D : Set P, #D ≤ κ ∧ SparseNames.DenseBelow (fun p => p ∈ D))
    (hp : κ ^ ℵ₀ = κ) : #(Index (PosetRO P) κ.ord.ToType) = κ := by
  have hpos (p : P) : condition p ≠ ⊥ :=
    fun e => roSet_bot p ((condition_le_iff _ _).1 e.le)
  let : Nontrivial (PosetRO P) :=
    ⟨⟨condition (Classical.arbitrary P), ⊥, hpos _⟩⟩
  refine count_of_ccc hκ ?_ ?_ hp
  · intro A hA
    exact le_aleph0_iff_set_countable.1
      (Order.lt_succ_iff.1 (ro_cc hccc A hA.1 hA.2))
  · obtain ⟨D, hD, hd⟩ := hd
    refine ⟨condition '' D, mk_image_le.trans hD, ?_⟩
    intro b hb
    have hne : ∃ p, p ∈ roSet b := by
      by_contra! h
      exact hb (bot_unique (fun p hp' => (h p hp').elim))
    obtain ⟨p, hpb⟩ := hne
    obtain ⟨q, hqp, hqD⟩ := hd p
    exact ⟨condition q, ⟨q, hqD, rfl⟩, hpos q,
      (condition_mono hqp).trans ((condition_le_iff _ _).2 hpb)⟩

end Poset
end IU1631
end

#print axioms IU1631.count_of_density
#print axioms IU1631.count_of_ccc
#print axioms IU1631.count_of_ccc_poset
