import GenericForcing1794

/-! Actual sets of decoders and actual functional covering graphs.
Here a one-element indexed system is precisely a single decoder. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ μ θ : Cardinal.{u}} [Nontrivial I] (X : I → Type u)

def Family (G : Generic M B) (κ μ : Cardinal.{u}) : Prop :=
  ∃ D : Name B, Own M D ∧
    (((∃ x : Name B, Own M x ∧ In G x D) ∧ Small G D (ord B μ)) ∧
      ∀ H : Name B, Own M H → In G H D →
        Reads G PUnit.{u+1} H ∧ Decoder G I κ (Raw.read H PUnit.unit.{u+1})) ∧
    ∀ A : Name B, Own M A → RealTable X G A →
      ∃ H : Name B, Own M H ∧ In G H D ∧
        Represents X G κ (Raw.read H PUnit.unit.{u+1}) A

theorem truth_correct (κ : Cardinal.{u}) (H : Name B) :
    Truth (outputCorrect (faceSystem X) κ (Cantor B) H)
      (fun _ G => Reads G PUnit.{u+1} H ∧ Decoder G I κ (Raw.read H PUnit.unit.{u+1})) := by
  have e : (⨅ d : (faceSystem X).decoder, outputDecoder ((faceSystem X).slot d) κ
      (Cantor B) (Raw.read H d)) =
      outputDecoder I κ (Cantor B) (Raw.read H PUnit.unit.{u+1}) := by
    refine le_antisymm (iInf_le _ PUnit.unit) (le_iInf ?_)
    rintro ⟨⟩
    exact le_rfl
  unfold outputCorrect
  rw [e]
  exact (truth_reads _ _).and (truth_decoder _ _ _)

theorem truth_run (κ : Cardinal.{u}) (H A : Name B) :
    Truth (⨆ F, (faceSystem X).run κ (Raw.read H) A F)
      (fun _ G => Represents X G κ (Raw.read H PUnit.unit.{u+1}) A) :=
  Truth.some fun F => (truth_label X κ F).and (truth_entries X fun x =>
    atTuple (Raw.read H x.1) (fun i => Raw.read F ((faceSystem X).key x i)) (Raw.read A x))

theorem truth_family (κ μ : Cardinal.{u}) :
    Truth (outputFamilyTruth (faceSystem X) κ (Cantor B) μ) (fun _ G => Family X G κ μ) :=
  Truth.some fun D =>
    (((Truth.some fun x => Truth.atom (mem x D)).and (truth_small D (ord B μ))).and
      (Truth.all fun H => (Truth.atom (mem H D)).imp (truth_correct X κ H))).and
    (Truth.all fun A => (truth_table X A).imp (Truth.some fun H =>
      (Truth.atom (mem H D)).and (truth_run X κ H A)))

theorem family_iff (κ μ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, Family X G κ μ ↔ Universal X G κ μ.ord := by
  have hf := truth_family (B := B) X κ μ
  have hu := truth_universal (B := B) X κ μ.ord
  let r := Power.bits (B := B) (κ := ℵ₀) (fun _ => ⊥)
  have hr : mem r (Cantor B) = ⊤ := (Power.mem_name _ _).trans (Power.bits_sub _)
  rw [output_family_eq_list _ _ hr] at hf
  unfold Truth at *
  filter_upwards [hf,hu] with M h h' G
  exact (h G).symm.trans (h' G)

def ExactFamily (G : Generic M B) (κ : Cardinal.{u}) :=
  Family X G κ (2 ^ κ) ∧ ∀ μ : Cardinal.{u}, Own M μ → μ < 2 ^ κ → ¬Family X G κ μ

theorem family_number (κ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, FaceNumber G κ θ X → ExactFamily X G κ := by
  let q := (2 ^ κ : Cardinal.{u})
  have hl : ∀ᶠ M in club, ∀ μ : Cardinal.{u}, Own M μ → μ < q →
      (∃ i : Color q, Has M i ∧ i.toOrd.val = μ.ord) ∧
      ∀ G : Generic M B, Family X G κ μ ↔ Universal X G κ μ.ord := by
    apply diagonal
    intro μ
    by_cases h : μ < q
    · let j : Set.Iio q.ord := ⟨μ.ord,ord_lt_ord.mpr h⟩
      let i := Ordinal.ToType.mk j
      filter_upwards [has i,family_iff (B := B) X κ μ] with M hi hf _
      exact ⟨⟨_,hi,congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply j)⟩,hf⟩
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [family_iff (B := B) X κ q,hl] with M hu h G hn
  refine ⟨(hu G).mpr hn.upper,fun μ hm hμ hf => ?_⟩
  obtain ⟨⟨i,hi,e⟩,he⟩ := h μ hm hμ
  apply hn.lower i hi
  rw [e]
  exact (he G).mp hf

end IU1794.Extension
end
