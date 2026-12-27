import RelativeDensity1636

/-! The chain condition concerns the quotient over the first forcing.
Its elements are arbitrary final Boolean values. Positivity below u
means every nonzero first-stage restriction below u remains possible. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633 DeltaCount Order Set
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)

def RelativeCCC (F : Table P) (e : Roster) : Prop :=
  ∀ (u : B), u ≠ ⊥ → ∀ (I : Type) (x : I → PosetRO (Pair F e)),
    (∀ i, ∀ a ≤ u, a ≠ ⊥ → pull F e a ⊓ x i ≠ ⊥) →
    (∀ i j, i ≠ j → Disjoint (pull F e u ⊓ x i) (x j)) → Countable I

theorem relative_ccc (hc : SparseSpectrum.ClosedBelow nu P) (F : Table P) (e : Roster) :
    RelativeCCC F e := by
  intro u hu I x hx hd
  obtain ⟨p,hp⟩ := exists_below hu
  let y : Option I → PosetRO (Pair F e) := fun i => Option.elim i (⨆ i, x i)ᶜ x
  have ht : (⨆ i, y i) = ⊤ := by
    apply top_unique
    refine (show (⨆ i, x i) ⊔ (⨆ i, x i)ᶜ = ⊤ from sup_compl_eq_top).ge.trans ?_
    exact sup_le (iSup_le fun i => le_iSup y (some i)) (le_iSup y none)
  obtain ⟨q,hq,s,hs,hcov⟩ := narrow_union hc p y ht
  have hqu := (condition_mono hq).trans hp
  have mem (i : I) : some i ∈ s := by
    by_contra hn
    have ha : Disjoint (pull F e (condition q) ⊓ x i) (⨆ j : s, y j.val) := by
      refine disjoint_iSup_iff.mpr ?_
      rintro ⟨_|j,hj⟩
      · exact disjoint_compl_right.mono_left (inf_le_right.trans (le_iSup x i))
      · exact (hd i j (fun he => hn (he.symm ▸ hj))).mono_left
          (inf_le_inf_right _ (pull_order.mpr hqu))
    exact hx i (condition q) hqu (positive q)
      (bot_unique (ha le_rfl (inf_le_left.trans hcov)))
  have : Countable s := hs.to_subtype
  exact Function.Injective.countable (f := fun i => (⟨some i,mem i⟩ : s))
    (fun _ _ he => Option.some.inj (congrArg Subtype.val he))

/-- No countably complete truth evaluation of the final algebra.
At a fixed label, the generic bit stream differs from each old stream. -/
theorem new_stream (F : Table P) (e : Roster) (a : Labels) (x : ℕ → Bool) :
    (⨅ j, lit (Pair.real F e a j) (x j)) = ⊥ := by
  classical
  by_contra he
  obtain ⟨r,hr⟩ := exists_below he
  obtain ⟨j,hj⟩ := (r.data.bits.image fun z => z.1.2).exists_notMem
  obtain ⟨t,htr,_,h₂⟩ := r.insertAt a j (fun c h => hj (Finset.mem_image_of_mem _ h)) (!(x j))
  have h₁ := (condition_mono htr).trans (hr.trans (iInf_le _ j))
  apply positive t
  cases h : x j <;> rw [h] at h₁ h₂
  · exact bot_unique ((le_inf h₂ h₁).trans inf_compl_eq_bot.le)
  · exact bot_unique ((le_inf h₁ h₂).trans inf_compl_eq_bot.le)

theorem no_evaluation (F : Table P) (e : Roster) :
    ¬ ∃ v : PosetRO (Pair F e) → Prop, ¬ v ⊥ ∧ (∀ b, v bᶜ ↔ ¬ v b) ∧
      (∀ f : ℕ → PosetRO (Pair F e), (∀ n, v (f n)) → v (⨅ n, f n)) := by
  classical
  rintro ⟨v,hb,hn,hm⟩
  let a := zeroColor uncountable_lam.le
  let x (n : ℕ) : Bool := decide (v (Pair.real F e a n))
  apply hb
  rw [← new_stream F e a x]
  apply hm
  intro n
  by_cases h : v (Pair.real F e a n)
  · simpa only [x,decide_eq_true h,lit,ite_true] using h
  · simpa only [x,decide_eq_false h,lit,Bool.false_eq_true,ite_false] using
      (hn (Pair.real F e a n)).mpr h
end IU.Model1636.Steps
