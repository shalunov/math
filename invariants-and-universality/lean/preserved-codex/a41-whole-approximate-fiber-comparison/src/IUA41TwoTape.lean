import IUA41Section
import IUA41Threshold

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.JPCube (boolXor)
attribute [local instance] boolXor
namespace IUA41


namespace TapeAction
open Shear

variable {G : Grid Triple Degree} (N : G.Names)
    {e : Addresses} {a : Cantor} (h : Six (inputs e) (param e a) (preservesY a))
    {f : G.Hilb tripleHaar} (hw : Words (inputs e) (param e a) ((G.pull tripleHaar).locks f))

include h hw in
theorem first_read :
    ∀ᵐ v ∂tripleHaar, ∀ i, G.valid v i → f (v,i) ≠ 0 →
      ActualTuringLe (held a v.2) (N.rep v i) := by
  have ht (n : ℕ) := cut_overlap N (Grid.threshold f n) h
    (fun s => Grid.threshold_twin f (child hw s) n)
  have hm (n : ℕ) := Grid.threshold_twin f (change_mask hw) n
  filter_upwards [ae_all_iff.mpr ht, ae_all_iff.mpr hm, Grid.threshold_finite f] with v hv hmv hf
  intro i hi hn
  obtain ⟨n,hn⟩ := Grid.threshold_entry f hi hn
  exact hv n (hf n) (hmv n) i hn

include h hw in
/-- The same degree supplies the held information in both orders.
The third coordinate is spare randomness kept with the held tape. -/
theorem two_tape :
    ∀ᵐ v ∂tripleHaar, ∀ i, G.valid v i → f (v,i) ≠ 0 →
      ActualTuringLe (Y a v) (N.rep v i) := by
  have read := first_read N h hw
  have ok : G.OK tripleHaar swapXY := hw.swap12.1
  filter_upwards [read,swap_haar.quasiMeasurePreserving.ae read,Grid.transport hw.swap12]
    with v read₁ read₂ tr
  intro i hi hn
  obtain ⟨hj,eij⟩ := ok.spec hi
  have hne := mt (fun eq => (tr i hi _ hj eij).trans eq) hn
  have second := read₂ _ hj hne
  have same_rep : actualDegree (N.rep (swapXY v) (ok.idx (v,i))) = actualDegree (N.rep v i) := by
    rw [N.degree _ _ hj,N.degree _ _ hi,eij]
  have other : ActualTuringLe v.1 (held a (swapXY v).2) :=
    (pairL v.1 v.2.2).trans (pairR a (pair v.1 v.2.2))
  exact pairLE (read₁ i hi hn) ((other.trans second).trans (eq_le same_rep))

include h in
/-- In particular, the hypotheses cannot hold if every label at every
point fails to compute the base code there. -/
theorem slice_hit (Q : G.Weights)
    (stable : ∀ v w, actualDegree (Y a v) = actualDegree (Y a w) →
      range (G.label v) = range (G.label w))
    (agree : ∀ v w, actualDegree (Y a v) = actualDegree (Y a w) →
      Tendsto (fun n => variation (Q.q n v) (Q.q n w)) atTop (𝓝 0)) :
    ∃ v i, G.valid v i ∧ ActualTuringLe (Y a v) (N.rep v i) := by
  obtain ⟨w,hw,hne⟩ := nonzero_fixed Q (unit e) h
    (fun _ hf v => stable _ _ (hf v)) (fun _ hf v => agree _ _ (hf v))
  by_contra bad
  apply hne
  apply Grid.zero_of_slots
  filter_upwards [two_tape N h hw] with v hv
  intro i hi
  by_contra ne
  exact bad ⟨v,i,hi,hv i hi ne⟩

end TapeAction
end IUA41
