import FaceExtension1794

/-! A single named table missed by an arbitrary shorter named decoder list.
This is the application interface for the omitted-host argument. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {κ q θ : Cardinal.{u}}
  {S : IU1631.System.{u}} {τ : Ordinal.{u}} {p : B}

def misses (S : IU1631.System.{u}) (κ : Cardinal.{u}) (τ : Ordinal.{u}) (L A : Name B) : B :=
  outputTable S.Entry (Cantor B) A ⊓ (⨆ j : τ.ToType, ⨆ F : Name B, S.witness κ L A j F)ᶜ

theorem misses_congr (S : IU1631.System.{u}) (κ : Cardinal.{u}) (τ : Ordinal.{u})
    (L A C : Name B) : beq A C ⊓ misses S κ τ L A ≤ misses S κ τ L C := by
  let d := beq A C ⊓ misses S κ τ L A
  have h : d ≤ beq A C := inf_le_left
  have ha : d ≤ outputTable S.Entry (Cantor B) A := inf_le_right.trans inf_le_left
  have he (x : S.Entry) := read_congr h (ha.trans inf_le_left) x
  refine le_inf (le_inf (reads_congr h (ha.trans inf_le_left)) (le_iInf fun x =>
    (le_inf (he x) ((ha.trans inf_le_right).trans (iInf_le _ x))).trans
      (mem_congr_item _ _ _))) ?_
  refine le_compl_iff_disjoint_right.mpr (disjoint_iSup_iff.mpr fun j =>
    disjoint_iSup_iff.mpr fun F => disjoint_iff_inf_le.mpr ?_)
  have hn : d ≤ (S.witness κ L A j F)ᶜ :=
    (inf_le_right.trans inf_le_right).trans (compl_le_compl
      (le_iSup_of_le j (le_iSup_of_le F le_rfl)))
  apply (le_inf (inf_le_left.trans hn) (show d ⊓ S.witness κ L C j F ≤
      S.witness κ L A j F from ?_)).trans compl_inf_eq_bot.le
  refine le_inf (inf_le_right.trans inf_le_left) (le_iInf fun x => ?_)
  exact transport (le_top.trans (beq_refl _).ge) (fun _ => le_top.trans (beq_refl _).ge)
    (inf_le_left.trans ((he x).trans_eq (beq_symm _ _)))
    (inf_le_right.trans (inf_le_right.trans (iInf_le _ x)))

theorem ExactReal.omitList (h : ExactReal S B κ q) (hτ : τ < q.ord)
    {L : Name B} (hl : p ≤ outputList S κ (Cantor B) τ L) :
    ∃ A : Name B, p ≤ outputTable S.Entry (Cantor B) A ∧
      ∀ (j : τ.ToType) (F : Name B), p ⊓ S.witness κ L A j F = ⊥ := by
  have hz : outputCovers S κ (Cantor B) τ L ≤ ⊥ :=
    (le_iSup _ L).trans (h.lower τ hτ).le
  let c := ⨅ A, outputTable S.Entry (Cantor B) A ⇨
    ⨆ j : τ.ToType, ⨆ F, S.witness κ L A j F
  have hm : p ≤ cᶜ := le_compl_iff_disjoint_right.mpr
    (disjoint_iff_inf_le.mpr ((inf_le_inf_right _ hl).trans hz))
  obtain ⟨A,hA⟩ := Raw.maximum (misses S κ τ L) (misses_congr S κ τ L)
  have he : cᶜ = misses S κ τ L A := by
    unfold c
    rw [hA,compl_iInf]
    refine iSup_congr fun x => ?_
    rw [compl_himp,sdiff_eq]
    rfl
  rw [he] at hm
  refine ⟨A,hm.trans inf_le_left,fun j F => bot_unique ?_⟩
  exact disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp
    ((hm.trans inf_le_right).trans (compl_le_compl (le_iSup_of_le j (le_iSup_of_le F le_rfl)))))

/-- In particular the inputs are *exactly* the n tagged faces of x.
L is the actual ordinal-indexed list and F is one name on the tagged domain. -/
theorem FaceResult.omitList [Nontrivial I] {X : I → Type u}
    (h : FaceResult B κ θ X) (hτ : τ < (2 ^ κ : Cardinal.{u}).ord)
    {L : Name B} (hl : p ≤ outputList (faceSystem X) κ (Cantor B) τ L) :
    ∃ A : Name B, p ≤ outputTable (faceSystem X).Entry (Cantor B) A ∧
      ∀ (j : τ.ToType) (F : Name B),
        p ⊓ (typed (TaggedFace X) κ F ⊓ ⨅ x : Tuple X,
          atTuple (Raw.read L ((j,PUnit.unit) : τ.ToType × PUnit.{u+1}))
            (fun i => Raw.read F (tag X x i)) (Raw.read A (⟨PUnit.unit,x⟩ : (faceSystem X).Entry))) = ⊥ := by
  obtain ⟨A,ha,hm⟩ := h.reals.omitList hτ hl
  refine ⟨A,ha,fun j F => bot_unique ?_⟩
  apply le_trans _ (hm j F).le
  refine inf_le_inf_left _ (inf_le_inf_left _ (le_iInf ?_))
  rintro ⟨⟨⟩,x⟩
  exact iInf_le _ x

end IU1794
end
#print axioms IU1794.ExactReal.omitList
#print axioms IU1794.FaceResult.omitList
