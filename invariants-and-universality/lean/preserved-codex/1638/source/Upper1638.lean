import IU1637Omitted
import API1638
import Supports1638

/-! §16.3.8. The covering family is a family of ground subsets of θ.
Each member has its own retained order. Every target gets a support
before choosing a member, and the ground list is used at its original
length on each such order. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal EastonGround IU1637Cohen IU1632 IU.Root.Packing
universe u
variable {θ a b : Cardinal.{u}} {r : ℕ} {X : Type u}

/-- Identify the budget and exact-index conventions on the same subsets. -/
theorem C_eq_cover (hab : a ≤ b) (θ : Cardinal.{u}) : C θ b a = IU1637.cover θ b a := by
  obtain ⟨I,hI,hi⟩ := IU1637.cover_attained (θ := θ) hab
  have hi' : CoverBudget θ b a (IU1637.cover θ b a) := ⟨I,hI.le,hi⟩
  refine le_antisymm (csInf_le' hi') (le_csInf ⟨_,hi'⟩ ?_)
  rintro τ ⟨J,hJ,hj⟩
  exact (IU1637.cover_le hj).trans hJ

theorem C_attained (hab : a ≤ b) (θ : Cardinal.{u}) : CoverBudget θ b a (C θ b a) := by
  obtain ⟨I,hI,hi⟩ := IU1637.cover_attained (θ := θ) hab
  exact ⟨I,hI.trans_le (C_eq_cover hab θ).ge,hi⟩

theorem price_gap (h : Radii ℵ₀ a b θ) : price θ b a = 1 ∨ ℵ₀ ≤ price θ b a := by
  have ha := (Order.lt_succ ℵ₀).le.trans h.repeats
  have hb := ha.trans h.guest
  have : Nonempty (Slot b) := slot_nonempty hb
  rw [price, C_eq_cover h.guest]
  rcases IU1637.cover_cases le_rfl h with hc | hc
  · rcases lt_or_ge (ArrayNumber 2 a b (Slot b)) ℵ₀ with ht | ht
    · have h1 := (arrayCover_iff_number ha h.guest 1).1
        (arrayCover_finite_one hb ht (0 : Fin 2) ((arrayCover_iff_number ha h.guest _).2 le_rfl))
      exact Or.inl (by rw [hc, max_eq_right h1])
    · exact Or.inr (ht.trans (le_max_left _ _))
  · exact Or.inr (hc.trans (le_max_right _ _))

/-- Only the number of arguments enters the nice-name support bound.
This applies to targets (a = λ) and hosts (a = κ) separately. -/
theorem named_support (ha : ℵ₀ ≤ a) (A : Named (RO θ) r a X) :
    ∃ W : Set (Word ℵ₀ θ), #W ≤ a ∧ ∀ x i, Supported (coords W) ((A x).piece i) :=
  support_of_cc le_rfl (cohenCC θ) ha (slot_card_power ha r)
    (fun x => (A x).piece) ⟨fun x => (A x).total, fun x _ _ h => (A x).apart h⟩

/-- Convert a θ-cover into a cover of the repeated columns. -/
theorem word_cover (h : Radii ℵ₀ a b θ) :
    ∃ J : Type u, #J ≤ C θ b a ∧ ∃ S : J → Set (Word ℵ₀ θ), (∀ j, #(S j) ≤ b) ∧
      ∀ W : Set (Word ℵ₀ θ), #W ≤ a → ∃ j, W ⊆ S j := by
  obtain ⟨J, hJ, T, hT, cov⟩ := C_attained h.guest θ
  let e := columns le_rfl h
  refine ⟨J, hJ, fun j => e.symm '' T j, fun j => mk_image_le.trans (hT j), ?_⟩
  intro W hW
  obtain ⟨j, hj⟩ := cov (e '' W) (mk_image_le.trans hW)
  exact ⟨j, fun w hw => ⟨e w, hj ⟨w, hw, rfl⟩, e.symm_apply_apply w⟩⟩

/-- Equality for ground labels gives the full forcing statement on
every condition, including all its refinements. -/
theorem reads_ground_labels {B : Type u} [CompleteBooleanAlgebra B]
    {A : Named B r a X} {H : Named B r b X}
    (f : Fin r → Slot a → Slot b) (hf : ∀ x, H (fun i => f i (x i)) = A x)
    (p : B) : Reads p H A (fun i x => IU1631.pureColor B (f i x)) := by
  intro x t z q _ hq ha
  by_cases h : t = fun i => f i (x i)
  · rwa [h, hf]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hx := (IU1631.pureColor B (f i (x i))).apart hi
  have hz := (le_inf (hq i) (le_top.trans (IU1631.pureColor_at B (f i (x i))).ge)).trans hx.le_bot
  exact hz.trans bot_le

theorem upper (h : Radii ℵ₀ a b θ) (hp : b ^ ℵ₀ = b) {r : ℕ} (hr : 2 ≤ r)
    {X : Type u} [Nonempty X] (hX : #X ≤ b) (p : RO θ) :
    Budget p r a b X (price θ b a) := by
  have ha := (Order.lt_succ ℵ₀).le.trans h.repeats
  have hb := ha.trans h.guest
  have : Nonempty (Slot b) := slot_nonempty hb
  have hground : ArrayCover r a b (Slot b) (ArrayNumber 2 a b (Slot b)) :=
    (arity_reduce_largest hr ha hb _).2 ((arrayCover_iff_number ha h.guest _).2 le_rfl)
  obtain ⟨T, hT, ht⟩ := hground
  obtain ⟨J, hJ, S, hS, cov⟩ := word_cover h
  have hcost : #(J × T) ≤ price θ b a := by
    rw [mk_prod, lift_id, lift_id]
    have hmul := mul_le_mul' (hJ.trans (le_max_right (ArrayNumber 2 a b (Slot b)) _))
      (hT.trans (le_max_left _ (C θ b a)))
    refine hmul.trans_eq ?_
    change price θ b a * price θ b a = price θ b a
    rcases price_gap h with he | he
    · rw [he, mul_one]
    · exact mul_eq_self he
  let N (j : J) := {v : Index (RO θ) X // ∀ z, Supported (coords (S j)) (v.piece z)}
  let enc (j : J) : N j ↪ Slot b :=
    IU.Root.Ch17.JointGroups.toOrdinalSlots (names_le_of_mk hb hp (hS j) hX)
  let dec (j : J) : Slot b → N j :=
    let _ : Nonempty (N j) := names_nonempty (S j)
    Function.invFun (enc j)
  have hd (j : J) (v : N j) : dec j (enc j v) = v := by
    let _ : Nonempty (N j) := names_nonempty (S j)
    exact Function.leftInverse_invFun (enc j).injective v
  let H (k : J × T) : Named (RO θ) r b X := fun t => (dec k.1 (k.2.val t)).val
  refine ⟨J × T, hcost, H, ?_⟩
  intro A q hq _
  obtain ⟨W, hW, hw⟩ := named_support ha A
  obtain ⟨j, hj⟩ := cov W hW
  let target (x : Fin r → Slot a) : N j :=
    ⟨A x, fun z => (hw x z).mono (Set.preimage_mono hj)⟩
  obtain ⟨F, hF, f, hf⟩ := ht (fun x => enc j (target x))
  refine ⟨(j, ⟨F, hF⟩), _, q, hq, le_rfl, reads_ground_labels f ?_ q⟩
  intro x
  change (dec j (F (fun i => f i (x i)))).val = A x
  rw [hf, hd]

end IU1638
end

#print axioms IU1638.C_attained
#print axioms IU1638.C_eq_cover
#print axioms IU1638.price_gap
#print axioms IU1638.named_support
#print axioms IU1638.word_cover
#print axioms IU1638.reads_ground_labels
#print axioms IU1638.upper
