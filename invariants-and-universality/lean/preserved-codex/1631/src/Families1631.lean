import Number1631
import Local1631
import Range1631

/-! Equality with the small-cover definition, using the actual graph
test for cardinality. A family can be an arbitrary W-name for a set of
systems. Its indexing graph may itself vary on Boolean pieces. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1631.System
open Cardinal EastonBV EastonBV.Name IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ μ : Cardinal.{u}}
  {S : System.{u}} {p : B}

def correct (S : System.{u}) (κ : Cardinal.{u}) (H : Name B) : B :=
  Raw.reads S.decoder H ⊓ ⨅ k : S.decoder, decoderTruth (S.slot k) κ (Raw.read H k)

def run (S : System.{u}) (κ : Cardinal.{u}) (D : S.decoder → Name B) (A F : Name B) : B :=
  typed S.Key κ F ⊓ ⨅ x : S.Entry,
    atTuple (D x.1) (fun i => Raw.read F (S.key x i)) (Raw.read A x)

def familyCovers (S : System.{u}) (κ μ : Cardinal.{u}) (M : Name B) : B :=
  Raw.smallValue M μ ⊓ (⨅ H, mem H M ⇨ S.correct κ H) ⊓
  ⨅ A, typed S.Entry κ A ⇨
    ⨆ H, mem H M ⊓ ⨆ F, S.run κ (Raw.read H) A F

def familyTruth (S : System.{u}) (B : Type u) [CompleteBooleanAlgebra B]
    (κ μ : Cardinal.{u}) : B := ⨆ M, S.familyCovers κ μ M

theorem correct_congr {H K : Name B} (h : p ≤ beq H K) (hc : p ≤ S.correct κ H) :
    p ≤ S.correct κ K := by
  have hr := hc.trans inf_le_left
  exact le_inf (reads_congr h hr) (le_iInf fun k =>
    decoder_congr (read_congr h hr k) ((hc.trans inf_le_right).trans (iInf_le _ k)))

theorem run_congr {D E : S.decoder → Name B} {A F : Name B}
    (h : ∀ k, p ≤ beq (D k) (E k)) (hf : p ≤ S.run κ D A F) :
    p ≤ S.run κ E A F := by
  refine le_inf (hf.trans inf_le_left) (le_iInf fun x => ?_)
  exact transport (h x.1) (fun _ => le_top.trans (beq_refl _).ge)
    (le_top.trans (beq_refl _).ge) ((hf.trans inf_le_right).trans (iInf_le _ x))

/-- Flatten a μ-enumeration of named systems into one W-name. -/
theorem family_to_list {M : Name B} (hp : ⊥ < p) (hm : p ≤ S.familyCovers κ μ M) :
    p ≤ S.listTruth B κ μ.ord := by
  have hall := (hm.trans inf_le_left).trans inf_le_right
  have hc (H : Name B) : p ⊓ mem H M ≤ S.correct κ H :=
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
    exact decoder_congr (le_top.trans (eq j k)) ((h.trans inf_le_right).trans (iInf_le _ k))
  · have hx := le_himp_iff.mp ((hm.trans inf_le_right).trans (iInf_le _ A))
    apply (le_inf (show p ⊓ typed S.Entry κ A ≤ p from inf_le_left) hx).trans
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
    exact run_congr (S := S) (D := Raw.read H) (E := fun k => Raw.read L (j,k))
      (fun k => (le_inf (read_congr hb hr k) (le_top.trans (eq j k))).trans (beq_trans _ _ _))
      inf_le_right

/-- Conversely take the actual range. Repetition requires no quotient of
the index set or decision of which entries coincide. -/
theorem list_to_family (hκ : ℵ₀ ≤ κ) {L : Name B} (hp : ⊥ < p)
    (hl : p ≤ S.coversTruth κ μ.ord L) : p ≤ S.familyTruth B κ μ := by
  let g (j : μ.ord.ToType) (k : S.decoder) := Raw.read L (j,k)
  let e (j : μ.ord.ToType) := graph (g j)
  let M := namedFamilyValues e
  have eq (j : μ.ord.ToType) (k : S.decoder) :
      (⊤ : B) ≤ beq (g j k) (Raw.read (e j) k) := (graph_read (g j) k).ge.trans_eq (beq_symm _ _)
  have he (j : μ.ord.ToType) : p ≤ S.correct κ (e j) := by
    refine le_inf (le_top.trans (Raw.family_graph (g j)).1.ge) (le_iInf fun k => ?_)
    exact decoder_congr (le_top.trans (eq j k))
      ((((hl.trans inf_le_left).trans inf_le_right).trans (iInf_le _ j)).trans (iInf_le _ k))
  have hc (A : Name B) := le_himp_iff.mp ((hl.trans inf_le_right).trans (iInf_le _ A))
  let a : S.Target κ := fun _ => zeroColor hκ
  obtain ⟨j₀,_⟩ := positivePiece hp
    ((le_inf le_rfl (le_top.trans (groundArray_typed B a).ge)).trans (hc (groundArray B a)))
  refine le_iSup_of_le M (le_inf (le_inf (le_top.trans (range_small e j₀).ge)
    (le_iInf fun H => le_himp_iff.mpr ?_)) (le_iInf fun A => le_himp_iff.mpr ?_))
  · unfold M
    rw [range_mem,inf_iSup_eq]
    refine iSup_le fun j => ?_
    exact correct_congr (inf_le_right.trans_eq (beq_symm H (e j))) (inf_le_left.trans (he j))
  · refine (hc A).trans (iSup_le fun j => iSup_le fun F =>
      le_iSup_of_le (e j) (le_inf ?_ (le_iSup_of_le F ?_)))
    · unfold M
      rw [range_mem]
      exact le_iSup_of_le j (le_top.trans (beq_refl _).ge)
    · exact run_congr (D := g j) (fun k => le_top.trans (eq j k)) le_rfl

theorem family_eq_list (hκ : ℵ₀ ≤ κ) :
    S.familyTruth B κ μ = S.listTruth B κ μ.ord := by
  apply le_antisymm
  · refine iSup_le fun M => ?_
    by_cases h : S.familyCovers κ μ M ≤ ⊥
    · exact h.trans bot_le
    exact family_to_list (lt_of_le_not_ge bot_le h) le_rfl
  · refine iSup_le fun L => ?_
    by_cases h : S.coversTruth κ μ.ord L ≤ ⊥
    · exact h.trans bot_le
    exact list_to_family hκ (lt_of_le_not_ge bot_le h) le_rfl

end IU1631.System

#print axioms IU1631.System.family_eq_list
