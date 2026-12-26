import ExtensionPower1794

/-! Local recoding. The real enumeration need only be a bijection in
the chosen extension. Outside its truth value we use ordinal labels to
obtain a global alphabet, then restrict the conclusion back to that value. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}} {p : B}
  {R T : Name B}

def fork (p : B) (a b : Name B) : Name B :=
  mix (fun i : ULift.{u} Bool => if i.down then p else pᶜ)
    (fun i => if i.down then a else b)

theorem fork_parts (p : B) (a b : Name B) :
    p ≤ beq (fork p a b) a ∧ pᶜ ≤ beq (fork p a b) b := by
  have h := mix_at (fun i : ULift.{u} Bool => if i.down then p else pᶜ)
    (fun i => if i.down then a else b) (by
      rintro ⟨i⟩ ⟨j⟩ hn
      cases i <;> cases j
      · exact (hn rfl).elim
      · exact disjoint_compl_left
      · exact disjoint_compl_right
      · exact (hn rfl).elim)
  exact ⟨h ⟨true⟩,h ⟨false⟩⟩

theorem transport_eq {a b x y : Name B} (h : p ≤ beq x a) (k : p ≤ beq y b) :
    p ⊓ beq x y ≤ beq a b := by
  rw [beq_symm x a] at h
  exact (le_inf ((inf_le_inf_right _ h).trans (beq_trans _ _ _))
    (inf_le_left.trans k)).trans (beq_trans _ _ _)

theorem local_alphabet (R : Name B) (f : Color κ → Name B) :
    ∃ T : Name B, Nonempty (Alphabet κ T) ∧ bij R f ≤ beq R T := by
  let p := bij R f
  let g (i : Color κ) := fork p (f i) (checked B i)
  let T := namedFamilyValues g
  have ha (i : Color κ) : p ≤ beq (g i) (f i) := (fork_parts _ _ _).1
  have hb (i : Color κ) : pᶜ ≤ beq (g i) (checked B i) := (fork_parts _ _ _).2
  have ht (i : Color κ) : mem (g i) T = ⊤ :=
    top_unique (le_iSup_of_le i (le_inf le_rfl (beq_refl (g i)).ge))
  have hd {i j : Color κ} (hne : i ≠ j) : beq (g i) (g j) = ⊥ := by
    have h : p ⊓ beq (f i) (f j) ≤ beq (checked B i) (checked B j) :=
      le_himp_iff.mp ((inf_le_right.trans inf_le_left).trans
        ((iInf_le _ i).trans (iInf_le _ j)))
    have h₁ := (le_inf inf_le_left (transport_eq (ha i) (ha j))).trans h
    have h₂ := transport_eq (hb i) (hb j)
    apply bot_unique
    rw [← top_inf_eq (beq (g i) (g j)),← sup_compl_eq_top (x := p),inf_sup_right]
    exact (sup_le h₁ h₂).trans_eq (IU1631.distinct hne)
  have hr (x : Name B) : mem x T ≤ ⨆ i, beq x (g i) :=
    iSup_le fun i => inf_le_right.trans (le_iSup (fun j => beq x (g j)) i)
  refine ⟨T,⟨⟨g,ht,@hd,hr⟩⟩,ext_le ?_ ?_⟩
  · intro x
    have hx : p ⊓ mem x R ≤ ⨆ i, beq x (f i) :=
      le_himp_iff.mp ((inf_le_right.trans inf_le_right).trans (iInf_le _ x))
    apply (le_inf inf_le_left hx).trans
    rw [inf_iSup_eq]
    refine iSup_le fun i => le_iSup_of_le i (le_inf le_top ?_)
    exact (le_inf inf_le_right (inf_le_left.trans ((ha i).trans_eq (beq_symm _ _)))).trans
      (beq_trans _ _ _)
  · intro x
    apply (inf_le_inf_left _ (hr x)).trans
    rw [inf_iSup_eq]
    refine iSup_le fun i => ?_
    have hi : p ≤ mem (f i) R := inf_le_left.trans (iInf_le _ i)
    have he : p ⊓ beq x (g i) ≤ beq x (f i) :=
      (le_inf inf_le_right (inf_le_left.trans (ha i))).trans (beq_trans _ _ _)
    exact (le_inf (he.trans_eq (beq_symm _ _)) (inf_le_left.trans hi)).trans
      (mem_congr_item _ _ _)

theorem change_decoder {I : Type u} {D : Name B} (h : p ≤ sub R T)
    (k : p ≤ outputDecoder I κ R D) : p ≤ outputDecoder I κ T D := by
  refine le_iInf fun t => le_himp_iff.mpr ?_
  have ht := le_himp_iff.mp (k.trans (iInf_le _ t))
  refine le_inf ?_ (ht.trans inf_le_right)
  apply (le_inf inf_le_left (ht.trans inf_le_left)).trans
  rw [inf_iSup_eq]
  exact iSup_le fun y => le_iSup_of_le y (le_inf
    ((inf_le_inf_left _ inf_le_left).trans (mem_congr_set h))
    (inf_le_right.trans inf_le_right))

theorem change_table {I : Type u} {A : Name B} (h : p ≤ sub R T)
    (k : p ≤ outputTable I R A) : p ≤ outputTable I T A := by
  refine le_inf (k.trans inf_le_left) (le_iInf fun i => ?_)
  exact (le_inf le_rfl ((k.trans inf_le_right).trans (iInf_le _ i))).trans (mem_congr_set h)

theorem change_truth (S : IU1631.System.{u}) (κ : Cardinal.{u}) (τ : Ordinal.{u})
    (h : p ≤ beq R T) : p ⊓ outputTruth S κ R τ ≤ outputTruth S κ T τ := by
  rw [beq_iff] at h
  unfold outputTruth
  rw [inf_iSup_eq]
  refine iSup_le fun L => le_iSup_of_le L (le_inf (le_inf
    (inf_le_right.trans (inf_le_left.trans inf_le_left)) (le_iInf fun j => le_iInf fun d => ?_))
    (le_iInf fun A => le_himp_iff.mpr ?_))
  · exact change_decoder (inf_le_left.trans (h.trans inf_le_left))
      (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans
        ((iInf_le _ j).trans (iInf_le _ d)))))
  · have ha := change_table (I := S.Entry) (A := A)
      (p := p ⊓ outputCovers S κ R τ L ⊓ outputTable S.Entry T A)
      (inf_le_left.trans (inf_le_left.trans (h.trans inf_le_right))) inf_le_right
    exact (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right)) ha).trans
      (le_himp_iff.mp (iInf_le _ A))

theorem local_recode (S : IU1631.System.{u}) (hk : ℵ₀ ≤ κ)
    (τ : Ordinal.{u}) (R : Name B) (f : Color κ → Name B) :
    ∀ {M : Hull.{u}} (G : Generic M B), G.holds (bij R f) →
      (G.holds (outputTruth S κ R τ) ↔ G.holds (S.listTruth B κ τ)) := by
  obtain ⟨T,⟨a⟩,ht⟩ := local_alphabet R f
  have eq := a.recode_truth (Alphabet.ordinals B κ) (zeroColor hk) S τ
  intro M G hg
  rw [← ordinal_outputs S κ τ,← eq]
  exact ⟨fun h => G.mono (change_truth S κ τ ht) (G.meet hg h),
    fun h => G.mono (change_truth S κ τ (ht.trans_eq (beq_symm _ _))) (G.meet hg h)⟩

end IU1794.Extension
end
