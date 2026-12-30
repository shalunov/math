import SharpActualEMBoundSearch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Each least failure computed on an earlier assignment belongs to
the earlier level, at every pair of points of the class. -/
def sharpEMReturns (G : SharpEMDecoder V) (A : V.obj) (P : V.obj → Prop) :=
  ∀ i j, P i → P j → V.mem i j → ∀ K W O Q C E S D F T,
    sharpEMCutFrame V A i K O C E S → sharpEMCutFrame V A j W Q D F T →
      sharpEMNegativeClosed G K W Q T

private def emUpperFrame (V : ZFCModel.{0}) (A w j : V.obj) : Prop :=
  sharpEMWordPoint V A w j →
    ∀ i, sharpEMWordPoint V A w i → V.mem i j → ∀ K W O Q C E S D F T,
      sharpEMCutFrame V A i K O C E S → sharpEMCutFrame V A j W Q D F T →
        ∀ c a, V.mem c C → V.mem a E → (V.atPair S c a ↔ V.atPair T c a)

private theorem emUpperFrameFailure (b w j : Nat) :
    sharpEMUniform (fun M s => ¬ emUpperFrame M (s b) (s w) (s j)) := by
  unfold emUpperFrame
  repeat first
    | apply sharp_actual_em_uniform_cut_frame
    | apply sharp_actual_em_uniform_word_point
    | apply sharpEMUniform.neg
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.atPair
    | apply sharpEMUniform.iff
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.every

/-- A single bound suffices for every realized word and every decoder.
The search uses truth comparisons, so the decoder is chosen after the bound. -/
theorem sharp_actual_em_frame_bound (V : ZFCModel.{0}) (A γ : V.obj) :
    ∃ k, V.Ordinal k ∧ ∀ σ τ L R i, let w := sharpEMWordWitness V γ σ τ L R
      sharpEMWordPoint V A w i → ∀ G : SharpEMDecoder V,
        sharpEMReturns G A (sharpEMWordPoint V A w) ↔
          sharpEMReturns G A (fun j => sharpEMWordPoint V A w j ∧ V.mem j k) := by
  obtain ⟨k,ok,search⟩ := sharp_actual_em_word_search V A γ
    (fun M B w j => ¬ emUpperFrame M B w j) emUpperFrameFailure
  refine ⟨k,ok,?_⟩
  intro σ τ L R i w pi G
  constructor
  · exact fun h u v pu pv => h u v pu.1 pv.1
  intro bounded u v pu pv uv K W O Q C E S D F T f g
  apply (sharp_actual_em_negative_closed_iff G f g uv).mpr
  apply Classical.byContradiction
  intro diff
  have ov := (sharp_actual_em_point_above (sharp_actual_em_word_point_left pv)).2.2.1
  have bad : ¬ emUpperFrame V A w v :=
    fun h => diff (h pv u pu uv K W O Q C E S D F T f g)
  obtain ⟨j,jk,fail⟩ := search σ τ L R i pi ⟨v,ov,bad⟩
  apply fail
  intro pj h ph hj X Y P B C' E' S' D' F' T' small big
  exact (sharp_actual_em_negative_closed_iff G small big hj).mp
    (bounded h j ⟨ph,ok.1 _ jk _ hj⟩ ⟨pj,jk⟩ hj X Y P B C' E' S' D' F' T' small big)

end IU13B2.Dyadic.InternalTree.Loom
