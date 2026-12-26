import CohenAPI1645

/-! §16.4.5. The chain condition and size of Add(ω,κ). A single
support lemma also treats names with finite domains. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal Set IU1631 IU1637Cohen EastonGround
universe u
variable {κ : Cardinal.{u}}

theorem addCCC (κ : Cardinal.{u}) :
    DeltaCount.ChainCondition (Order.succ ℵ₀) (@SparseNames.Compatible (Add κ) _) :=
  chainCondition isRegular_aleph0 (powerlt_aleph0 le_rfl).le

theorem addSize (hκ : ℵ₀ ≤ κ) : #(Add κ) = κ := by
  let X := Color κ × Color.{u} ℵ₀
  have hs : #(X × Bool) ≤ κ := by
    simp only [X,Color,mk_prod,Cardinal.lift_id,Cardinal.lift_uzero,mk_ord_toType]
    apply (mul_le_mul' _ _).trans_eq (mul_eq_self hκ)
    · exact (mul_le_mul' le_rfl hκ).trans_eq (mul_eq_self hκ)
    · simpa using (natCast_lt_aleph0 (n := 2)).le.trans hκ
  have hsmall (p : Add κ) : #p.graph < ℵ₀ := by
    let f (x : p.graph) : dom p := ⟨x.val.1, mem_dom.mpr ⟨x.val.2, x.property⟩⟩
    have hinj : Function.Injective f := by
      rintro ⟨⟨x,b⟩, hx⟩ ⟨⟨y,c⟩, hy⟩ h
      have he : x = y := congrArg Subtype.val h
      subst y
      exact Subtype.ext (Prod.ext rfl (p.functional hx hy))
    exact (mk_le_of_injective hinj).trans_lt p.small
  let f (p : Add κ) : {S : Set (X × Bool) // #S < ℵ₀} := ⟨p.graph, hsmall p⟩
  have hf : Function.Injective f := fun _ _ h => graph_ext (congrArg Subtype.val h)
  apply le_antisymm ((mk_le_of_injective hf).trans
    (DeltaCount.small_subsets_card_le hκ hκ hs (powerlt_aleph0 hκ).le))
  let p : Add κ := blank le_rfl
  let x (i : Color κ) := (i,zeroColor.{u} (κ := ℵ₀) le_rfl)
  have hn (i : Color κ) : x i ∉ dom p := by
    rintro ⟨_, h, _⟩
    exact h
  let g (i : Color κ) := put le_rfl p (x i) (hn i) true
  have hg : Function.Injective g := by
    intro i j e
    have h : (x i,true) ∈ (g i).graph := put_bit _ _ _ _ _
    rw [e] at h
    rcases mem_insert_iff.mp h with he|h
    · exact congrArg (fun z : X × Bool => z.1.1) he
    · exact h.elim
  exact (mk_ord_toType κ).symm.trans_le (mk_le_of_injective hg)

/-- §16.3.1 on this forcing order. -/
theorem addTransfer (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) : IU1631.Result (CohenBA κ) κ :=
  (IU1631.exactTransfer κ hκ).2 (Add κ) (addCCC κ)
    ⟨univ, mk_univ.trans_le (addSize hκ).le, fun p => ⟨p, le_rfl, mem_univ _⟩⟩ hp

theorem addCondition {b : CohenBA κ} (hb : b ≠ ⊥) : ∃ p : Add κ, condition p ≤ b := by
  by_contra! h
  exact hb (bot_unique fun p hp => (h p ((condition_le_iff _ _).mpr hp)).elim)

private theorem countableSupport {V : Type u} (f : V → CohenBA κ)
    (hd : ∀ x y, x ≠ y → Disjoint (f x) (f y)) :
    #{x | f x ≠ ⊥} ≤ ℵ₀ := by
  let S := {x | f x ≠ ⊥}
  let g (x : S) := f x.val
  have hi : Function.Injective g := by
    intro x y e
    by_contra hn
    have hh : Disjoint (g x) (g y) := hd _ _ (fun he => hn (Subtype.ext he))
    rw [e] at hh
    exact y.property (disjoint_self.mp hh)
  have hne : ⊥ ∉ range g := fun ⟨x,h⟩ => x.property h
  have hu : ∀ a ∈ range g, ∀ b ∈ range g, a ≠ b → Disjoint a b := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hn
    exact hd _ _ (fun he => hn (congrArg g (Subtype.ext he)))
  exact (mk_range_eq g hi).symm.trans_le (Order.lt_succ_iff.mp (ro_cc (addCCC κ) _ hne hu))

/-- Below a refinement, all possible outputs of a partial function
are contained in a ground set no larger than its domain. Infinite
domains use ccc. Finite domains use simultaneous finite decision. -/
theorem addSupport {I V : Type u} (p : Add κ) (f : I → V → CohenBA κ)
    (hd : ∀ i x y, x ≠ y → Disjoint (f i x) (f i y)) :
    ∃ q ≤ p, ∃ S : Set V, #S ≤ #I ∧
      ∀ r ≤ q, ∀ i x, condition r ≤ f i x → x ∈ S := by
  rcases lt_or_ge #I ℵ₀ with hI|hI
  · by_cases hV : Nonempty V
    · obtain ⟨v⟩ := hV
      choose g ht hg hle using fun i => totalize_partial v (f i) (hd i)
      obtain ⟨q,hq,a,ha⟩ := ro_decide_short ℵ₀ (closedBelow isRegular_aleph0) hI g p
        (fun i => le_top.trans_eq (ht i).symm)
      refine ⟨q,hq,range a,mk_range_le,fun r hr i x hx => ⟨i,?_⟩⟩
      by_contra hn
      exact positive r (disjoint_self.mp ((hg i _ _ hn).mono
        ((condition_mono hr).trans (ha i)) (hx.trans (hle i x))))
    · exact ⟨p,le_rfl,∅,by rw [mk_eq_zero]; exact zero_le,fun _ _ _ x _ => (hV ⟨x⟩).elim⟩
  · let S (i : I) := {x | f i x ≠ ⊥}
    have hs (i : I) : #(S i) ≤ #I := (countableSupport (f i) (hd i)).trans hI
    refine ⟨p,le_rfl,⋃ i, S i,(mk_iUnion_le S).trans ?_,fun r _ i x hx => ?_⟩
    · exact (mul_le_mul' le_rfl (ciSup_le' hs)).trans_eq (mul_eq_self hI)
    · exact mem_iUnion.mpr ⟨i,fun e => positive r (bot_unique (hx.trans_eq e))⟩

end IU1645
end

#print axioms IU1645.addTransfer
#print axioms IU1645.addSupport
