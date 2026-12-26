import FaceOutputs1794

/-! §17.9.4. Named sets of systems with an arbitrary output set.
The size bound is the internal smallness test. The labels, inputs,
and simultaneous witnesses have the original §16.3.1 types. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {κ μ : Cardinal.{u}}
  {S : IU1631.System.{u}} {p : B} {R : Name B}

def outputCorrect (S : IU1631.System.{u}) (κ : Cardinal.{u}) (R H : Name B) : B :=
  Raw.reads S.decoder H ⊓ ⨅ k : S.decoder, outputDecoder (S.slot k) κ R (Raw.read H k)

def outputFamilyCovers (S : IU1631.System.{u}) (κ : Cardinal.{u}) (R : Name B)
    (μ : Cardinal.{u}) (M : Name B) : B :=
  Raw.smallValue M μ ⊓ (⨅ H, mem H M ⇨ outputCorrect S κ R H) ⊓
  ⨅ A, outputTable S.Entry R A ⇨
    ⨆ H, mem H M ⊓ ⨆ F, S.run κ (Raw.read H) A F

def outputFamilyTruth (S : IU1631.System.{u}) (κ : Cardinal.{u}) (R : Name B)
    (μ : Cardinal.{u}) : B := ⨆ M, outputFamilyCovers S κ R μ M

theorem ordinal_output_families :
    outputFamilyTruth S κ (check (ordPreset κ.ord) : Name B) μ =
      S.familyTruth B κ μ := rfl

theorem output_graph_table (f : I → Name B) (hf : ∀ i, mem (f i) R = ⊤) :
    outputTable I R (graph f) = ⊤ := by
  refine top_unique (le_inf (Raw.family_graph f).1.ge (le_iInf fun i => ?_))
  exact (le_inf ((graph_read f i).ge.trans_eq (beq_symm _ _)) (hf i).ge).trans
    (mem_congr_item _ _ _)

theorem output_decoder_congr {X Y : Name B} (h : p ≤ beq X Y)
    (hx : p ≤ outputDecoder I κ R X) : p ≤ outputDecoder I κ R Y := by
  refine le_iInf fun t => le_himp_iff.mpr ?_
  have he := le_himp_iff.mp (hx.trans (iInf_le _ t))
  refine le_inf ?_ ?_
  · have ht := he.trans inf_le_left
    rw [← inf_eq_left.mpr ht, inf_iSup_eq]
    refine iSup_mono fun y => le_inf (inf_le_right.trans inf_le_left) ?_
    exact transport (inf_le_left.trans (inf_le_left.trans h))
      (fun _ => le_top.trans (beq_refl _).ge)
      (le_top.trans (beq_refl _).ge) (inf_le_right.trans inf_le_right)
  · refine le_iInf fun y => le_iInf fun z => le_himp_iff.mpr ?_
    have hu := le_himp_iff.mp (((he.trans inf_le_right).trans (iInf_le _ y)).trans (iInf_le _ z))
    have hb : p ⊓ tupleType κ t ⊓ (atTuple Y t y ⊓ atTuple Y t z) ≤ beq Y X :=
      (inf_le_left.trans (inf_le_left.trans h)).trans_eq (beq_symm _ _)
    refine (le_inf inf_le_left (le_inf ?_ ?_)).trans hu
    · exact transport hb (fun _ => le_top.trans (beq_refl _).ge)
        (le_top.trans (beq_refl _).ge) (inf_le_right.trans inf_le_left)
    · exact transport hb (fun _ => le_top.trans (beq_refl _).ge)
        (le_top.trans (beq_refl _).ge) (inf_le_right.trans inf_le_right)

theorem output_correct_congr {H K : Name B} (h : p ≤ beq H K)
    (hc : p ≤ outputCorrect S κ R H) : p ≤ outputCorrect S κ R K := by
  have hr := hc.trans inf_le_left
  exact le_inf (reads_congr h hr) (le_iInf fun k =>
    output_decoder_congr (read_congr h hr k) ((hc.trans inf_le_right).trans (iInf_le _ k)))

/-- Flatten a μ-enumeration of named systems into one W-name. -/
theorem output_family_to_list {M : Name B} (hp : ⊥ < p) (hm : p ≤ outputFamilyCovers S κ R μ M) :
    p ≤ outputTruth S κ R μ.ord := by
  have hall := (hm.trans inf_le_left).trans inf_le_right
  have hc (H : Name B) : p ⊓ mem H M ≤ outputCorrect S κ R H :=
    le_himp_iff.mp (hall.trans (iInf_le _ H))
  obtain ⟨e,he,hcover⟩ := Raw.enumerate hp ((hm.trans inf_le_left).trans inf_le_left)
  let g (u : μ.ord.ToType × S.decoder) := Raw.read (e u.1) u.2
  let L := graph g
  have eq (j : μ.ord.ToType) (k : S.decoder) :
      (⊤ : B) ≤ beq (Raw.read (e j) k) (Raw.read L (j,k)) :=
    (graph_read g (j,k)).ge.trans_eq (beq_symm _ _)
  refine le_iSup_of_le L (le_inf ?_ (le_iInf fun A => le_himp_iff.mpr ?_))
  · refine le_inf (le_top.trans (Raw.family_graph g).1.ge)
      (le_iInf fun j => le_iInf fun k => ?_)
    have h := (le_inf le_rfl (he j)).trans (hc (e j))
    exact output_decoder_congr (le_top.trans (eq j k)) ((h.trans inf_le_right).trans (iInf_le _ k))
  · have hx := le_himp_iff.mp ((hm.trans inf_le_right).trans (iInf_le _ A))
    apply (le_inf (show p ⊓ outputTable S.Entry R A ≤ p from inf_le_left) hx).trans
    rw [inf_iSup_eq]
    refine iSup_le fun H => ?_
    rw [← inf_assoc, inf_iSup_eq]
    refine iSup_le fun F => ?_
    apply (inf_le_inf_right _ (le_inf le_rfl (hcover H))).trans
    rw [inf_iSup_eq, iSup_inf_eq]
    refine iSup_le fun j => le_iSup_of_le j (le_iSup_of_le F ?_)
    let b := ((p ⊓ mem H M) ⊓ beq H (e j)) ⊓ S.run κ (Raw.read H) A F
    have hr : b ≤ Raw.reads S.decoder H :=
      inf_le_left.trans (inf_le_left.trans ((hc H).trans inf_le_left))
    have hb : b ≤ beq H (e j) := inf_le_left.trans inf_le_right
    exact IU1631.System.run_congr (S := S) (D := Raw.read H) (E := fun k => Raw.read L (j,k))
      (fun k => (le_inf (read_congr hb hr k) (le_top.trans (eq j k))).trans (beq_trans _ _ _))
      inf_le_right

/-- Conversely take the actual range. Repetition requires no quotient of
the index set or decision of which entries coincide. -/
theorem list_to_output_family (r : Name B) (hr : mem r R = ⊤) {L : Name B} (hp : ⊥ < p)
    (hl : p ≤ outputCovers S κ R μ.ord L) : p ≤ outputFamilyTruth S κ R μ := by
  let g (j : μ.ord.ToType) (k : S.decoder) := Raw.read L (j,k)
  let e (j : μ.ord.ToType) := graph (g j)
  let M := namedFamilyValues e
  have eq (j : μ.ord.ToType) (k : S.decoder) :
      (⊤ : B) ≤ beq (g j k) (Raw.read (e j) k) := (graph_read (g j) k).ge.trans_eq (beq_symm _ _)
  have he (j : μ.ord.ToType) : p ≤ outputCorrect S κ R (e j) := by
    refine le_inf (le_top.trans (Raw.family_graph (g j)).1.ge) (le_iInf fun k => ?_)
    exact output_decoder_congr (le_top.trans (eq j k))
      ((((hl.trans inf_le_left).trans inf_le_right).trans (iInf_le _ j)).trans (iInf_le _ k))
  have hc (A : Name B) := le_himp_iff.mp ((hl.trans inf_le_right).trans (iInf_le _ A))
  let a : S.Entry → Name B := fun _ => r
  obtain ⟨j₀,_⟩ := positivePiece hp
    ((le_inf le_rfl (le_top.trans (output_graph_table a (fun _ => hr)).ge)).trans (hc (graph a)))
  refine le_iSup_of_le M (le_inf (le_inf (le_top.trans (range_small e j₀).ge)
    (le_iInf fun H => le_himp_iff.mpr ?_)) (le_iInf fun A => le_himp_iff.mpr ?_))
  · unfold M
    rw [range_mem,inf_iSup_eq]
    refine iSup_le fun j => ?_
    exact output_correct_congr (inf_le_right.trans_eq (beq_symm H (e j))) (inf_le_left.trans (he j))
  · refine (hc A).trans (iSup_le fun j => iSup_le fun F =>
      le_iSup_of_le (e j) (le_inf ?_ (le_iSup_of_le F ?_)))
    · unfold M
      rw [range_mem]
      exact le_iSup_of_le j (le_top.trans (beq_refl _).ge)
    · exact IU1631.System.run_congr (D := g j) (fun k => le_top.trans (eq j k)) le_rfl

theorem output_family_eq_list (R r : Name B) (hr : mem r R = ⊤) :
    outputFamilyTruth S κ R μ = outputTruth S κ R μ.ord := by
  apply le_antisymm
  · refine iSup_le fun M => ?_
    by_cases h : outputFamilyCovers S κ R μ M ≤ ⊥
    · exact h.trans bot_le
    exact output_family_to_list (lt_of_le_not_ge bot_le h) le_rfl
  · refine iSup_le fun L => ?_
    by_cases h : outputCovers S κ R μ.ord L ≤ ⊥
    · exact h.trans bot_le
    exact list_to_output_family r hr (lt_of_le_not_ge bot_le h) le_rfl

end IU1794
end

#print axioms IU1794.output_family_eq_list
