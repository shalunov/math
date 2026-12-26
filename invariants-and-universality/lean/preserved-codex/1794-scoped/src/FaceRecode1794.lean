import FaceFamilies1794
import FaceEnumeration1794

/-! Recoding only outputs. Both the decoder argument and the simultaneous
name for all face labels are left intact. A Boolean name that is a real
only on a proper condition is allowed throughout. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}
  {R T : Name B} {p : B}

structure Alphabet (κ : Cardinal.{u}) (R : Name B) where
  val : Color κ → Name B
  typed : ∀ j, mem (val j) R = ⊤
  apart : ∀ {j k}, j ≠ k → beq (val j) (val k) = ⊥
  covers : ∀ x, mem x R ≤ ⨆ j, beq x (val j)

namespace Alphabet

def ordinals (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) :
    Alphabet κ (check (ordPreset κ.ord) : Name B) where
  val := checked B
  typed := checkedRoster_mem_at _
  apart := IU1631.distinct
  covers := fun x => (checkedRoster_mem _ x).le

def reals (e : Power.Enumeration B ℵ₀ κ) : Alphabet κ (Power.name B ℵ₀) where
  val := e.val
  typed := fun j => (Power.mem_name _ _).trans (e.typed j)
  apart := fun h => e.distinct _ _ h
  covers := fun x => (Power.mem_name _ _).le.trans (e.covers x)

variable (a : Alphabet κ R) (b : Alphabet κ T)

def map (x : Name B) : Name B :=
  mix (fun j => beq x (a.val j)) b.val

theorem map_at (x : Name B) (j : Color κ) :
    beq x (a.val j) ≤ beq (a.map b x) (b.val j) := by
  refine mix_at (fun j => beq x (a.val j)) b.val (fun i k ne => disjoint_iff_inf_le.mpr ?_) j
  rw [beq_symm x (a.val i)]
  exact (beq_trans _ _ _).trans_eq (a.apart ne)

theorem map_typed (x : Name B) : mem x R ≤ mem (a.map b x) T := by
  refine (a.covers x).trans (iSup_le fun j => ?_)
  exact (le_inf ((a.map_at b x j).trans_eq (beq_symm _ _))
    (le_top.trans (b.typed j).ge)).trans (mem_congr_item _ _ _)

def changeTable (I : Type u) (A : Name B) : Name B :=
  graph fun i : I => a.map b (Raw.read A i)

theorem changeTable_typed (A : Name B) :
    outputTable I R A ≤ outputTable I T (a.changeTable b I A) := by
  let f (i : I) := a.map b (Raw.read A i)
  refine le_inf (le_top.trans (Raw.family_graph f).1.ge) (le_iInf fun i => ?_)
  exact (le_inf (le_top.trans ((graph_read f i).ge.trans_eq (beq_symm _ _)))
    (inf_le_right.trans ((iInf_le _ i).trans (a.map_typed b _)))).trans (mem_congr_item _ _ _)

/-- On representatives, replace the codomain of a decoder by the new
alphabet. The pairs are weighted by membership in the original graph. -/
def changeDecoder (I : Type u) (D : Name B) : Name B :=
  .sup ((I → Index B (Color κ)) × Color κ)
    (fun x => pair (graph (fun i => denote (x.1 i))) (b.val x.2))
    (fun x => atTuple D (fun i => denote (x.1 i)) (a.val x.2))

theorem changeDecoder_read (D : Name B) (t : I → Name B) (y : Name B) :
    atTuple (a.changeDecoder b I D) t y =
    ⨆ x : (I → Index B (Color κ)) × Color κ,
      atTuple D (fun i => denote (x.1 i)) (a.val x.2) ⊓
      (beq (graph t) (graph (fun i => denote (x.1 i))) ⊓ beq y (b.val x.2)) := by
  change (⨆ x : (I → Index B (Color κ)) × Color κ,
    atTuple D (fun i => denote (x.1 i)) (a.val x.2) ⊓
      beq (pair (graph t) y) (pair (graph (fun i => denote (x.1 i))) (b.val x.2))) = _
  simp only [canonicalPair_beq_eq]

theorem changeDecoder_le (D : Name B) (t : I → Name B) (y : Name B) :
    atTuple (a.changeDecoder b I D) t y ≤
      ⨆ j, atTuple D t (a.val j) ⊓ beq y (b.val j) := by
  rw [changeDecoder_read]
  refine iSup_le fun x => le_iSup_of_le x.2 (le_inf ?_ (inf_le_right.trans inf_le_right))
  refine transport (t := fun i => denote (x.1 i)) (le_top.trans (beq_refl _).ge)
    (fun i => ?_) (le_top.trans (beq_refl _).ge) inf_le_left
  rw [graph_eq]
  exact inf_le_right.trans (inf_le_left.trans ((iInf_le _ i).trans_eq (beq_symm _ _)))

theorem changeDecoder_at (d : Color κ) {D : Name B} {t : I → Name B}
    {j : Color κ} {y : Name B} (ht : p ≤ tupleType κ t)
    (hd : p ≤ atTuple D t (a.val j)) (hy : p ≤ beq y (b.val j)) :
    p ≤ atTuple (a.changeDecoder b I D) t y := by
  let x (i : I) := complete d p (t i) (ht.trans (iInf_le _ i))
  have h (i : I) : p ≤ beq (t i) (denote (x i)) := complete_at d _ _ _
  rw [changeDecoder_read]
  refine le_iSup_of_le (x,j) (le_inf ?_ (le_inf ?_ hy))
  · exact transport (le_top.trans (beq_refl _).ge) h (le_top.trans (beq_refl _).ge) hd
  · rw [graph_eq]
    exact le_iInf h

theorem changeDecoder_typed (d : Color κ) {D : Name B} (h : p ≤ outputDecoder I κ R D) :
    p ≤ outputDecoder I κ T (a.changeDecoder b I D) := by
  refine le_iInf fun t => le_himp_iff.mpr ?_
  have he := le_himp_iff.mp (h.trans (iInf_le _ t))
  refine le_inf ?_ (le_iInf fun y => le_iInf fun z => le_himp_iff.mpr ?_)
  · apply (le_inf (show p ⊓ tupleType κ t ≤ tupleType κ t from inf_le_right)
      (he.trans inf_le_left)).trans
    rw [inf_iSup_eq]
    refine iSup_le fun y => ?_
    apply (inf_le_inf_left _ (inf_le_inf_right _ (a.covers y))).trans
    rw [iSup_inf_eq,inf_iSup_eq]
    refine iSup_le fun j => le_iSup_of_le (b.val j) (le_inf (le_top.trans (b.typed j).ge)
      (a.changeDecoder_at b d inf_le_left ?_ (le_top.trans (beq_refl _).ge)))
    exact transport (le_top.trans (beq_refl _).ge) (fun _ => le_top.trans (beq_refl _).ge)
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
  · apply (inf_le_inf_left _ (inf_le_inf (a.changeDecoder_le b D t y)
      (a.changeDecoder_le b D t z))).trans
    rw [iSup_inf_eq,inf_iSup_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq,inf_iSup_eq]
    refine iSup_le fun j => ?_
    rcases eq_or_ne i j with rfl|ne
    · exact (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
        (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans_eq
          (beq_symm _ _))))).trans (beq_trans _ _ _)
    · have hu := le_himp_iff.mp (((he.trans inf_le_right).trans (iInf_le _ (a.val i))).trans
        (iInf_le _ (a.val j)))
      exact (inf_le_inf_left _ (inf_le_inf inf_le_left inf_le_left)).trans
        (hu.trans ((a.apart ne).le.trans bot_le))

theorem changeDecoder_target (d : Color κ) {D : Name B} {t : I → Name B}
    {A : Name B} {J : Type u} (j : J) (ht : p ≤ tupleType κ t)
    (ha : p ≤ outputTable J T A)
    (hd : p ≤ atTuple D t (Raw.read (b.changeTable a J A) j)) :
    p ≤ atTuple (a.changeDecoder b I D) t (Raw.read A j) := by
  have hm := ((ha.trans inf_le_right).trans (iInf_le _ j)).trans (b.covers _)
  apply (le_inf le_rfl hm).trans
  rw [inf_iSup_eq]
  refine iSup_le fun i => a.changeDecoder_at b d (inf_le_left.trans ht) ?_ inf_le_right
  let f (k : J) := b.map a (Raw.read A k)
  have he : p ⊓ beq (Raw.read A j) (b.val i) ≤ beq (Raw.read (graph f) j) (a.val i) :=
    (le_inf (le_top.trans (graph_read f j).ge)
      (inf_le_right.trans (b.map_at a _ i))).trans (beq_trans _ _ _)
  exact transport (le_top.trans (beq_refl _).ge) (fun _ => le_top.trans (beq_refl _).ge)
    he (inf_le_left.trans hd)

variable {S : IU1631.System.{u}} {τ : Ordinal.{u}}

def changeList (S : IU1631.System.{u}) (τ : Ordinal.{u}) (L : Name B) : Name B :=
  graph fun k : τ.ToType × S.decoder => a.changeDecoder b (S.slot k.2) (Raw.read L k)

theorem changeList_read (L : Name B) (j : τ.ToType) (s : S.decoder) :
    (⊤ : B) ≤ beq (a.changeDecoder b (S.slot s) (Raw.read L (j,s)))
      (Raw.read (a.changeList b S τ L) (j,s)) :=
  (graph_read (fun k : τ.ToType × S.decoder =>
    a.changeDecoder b (S.slot k.2) (Raw.read L k)) (j,s)).ge.trans_eq (beq_symm _ _)

theorem changeList_covers (d : Color κ) {L : Name B} (h : p ≤ outputCovers S κ R τ L) :
    p ≤ outputCovers S κ T τ (a.changeList b S τ L) := by
  refine le_inf (le_inf ?_ (le_iInf fun j => le_iInf fun s => ?_))
    (le_iInf fun A => le_himp_iff.mpr ?_)
  · exact le_top.trans (Raw.family_graph (fun k : τ.ToType × S.decoder =>
      a.changeDecoder b (S.slot k.2) (Raw.read L k))).1.ge
  · exact output_decoder_congr (le_top.trans (a.changeList_read b L j s))
      (a.changeDecoder_typed b d ((((h.trans inf_le_left).trans inf_le_right).trans
        (iInf_le _ j)).trans (iInf_le _ s)))
  · let C := b.changeTable a S.Entry A
    have hc := le_himp_iff.mp ((h.trans inf_le_right).trans (iInf_le _ C))
    have hu : p ⊓ outputTable S.Entry T A ≤
        ⨆ j : τ.ToType, ⨆ F, S.witness κ L C j F :=
      (inf_le_inf_left _ (b.changeTable_typed a A)).trans hc
    apply (le_inf (show p ⊓ outputTable S.Entry T A ≤ outputTable S.Entry T A from
      inf_le_right) hu).trans
    rw [inf_iSup_eq]
    refine iSup_mono fun j => ?_
    rw [inf_iSup_eq]
    refine iSup_mono fun F => le_inf (inf_le_right.trans inf_le_left) (le_iInf fun x => ?_)
    let t (i : S.slot x.1) := Raw.read F (S.key x i)
    have ht : outputTable S.Entry T A ⊓ S.witness κ L C j F ≤ tupleType κ t :=
      le_iInf fun i => inf_le_right.trans (inf_le_left.trans (inf_le_right.trans
        (iInf_le _ (S.key x i))))
    exact transport (le_top.trans (a.changeList_read b L j x.1))
      (fun _ => le_top.trans (beq_refl _).ge) (le_top.trans (beq_refl _).ge)
      (a.changeDecoder_target b d x ht inf_le_left
        (inf_le_right.trans (inf_le_right.trans (iInf_le _ x))))

include a b in
theorem recode_truth (d : Color κ) (S : IU1631.System.{u}) (τ : Ordinal.{u}) :
    outputTruth S κ R τ = outputTruth S κ T τ :=
  le_antisymm (iSup_le fun L => le_iSup_of_le (a.changeList b S τ L)
    (a.changeList_covers b d le_rfl))
    (iSup_le fun L => le_iSup_of_le (b.changeList a S τ L)
    (b.changeList_covers a d le_rfl))

end Alphabet

theorem real_truth (hκ : ℵ₀ ≤ κ) (hc : Power.Exact B ℵ₀ κ)
    (S : IU1631.System.{u}) (τ : Ordinal.{u}) :
    outputTruth S κ (Power.name B ℵ₀) τ = S.listTruth B κ τ := by
  obtain ⟨e⟩ := hc.enumeration
  exact (Alphabet.reals e).recode_truth (Alphabet.ordinals B κ) (zeroColor hκ) S τ

end IU1794
end
#print axioms IU1794.Alphabet.changeList_covers
#print axioms IU1794.Alphabet.recode_truth
#print axioms IU1794.real_truth
