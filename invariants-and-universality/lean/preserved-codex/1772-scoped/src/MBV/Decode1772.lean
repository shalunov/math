import MBV.Read1772
import MBV.Guest1772

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P I : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ

/-- The coordinate graph is fixed before the tuple G, guest X or map f.
Only a stem image and its slot have to be decided below the root decision. -/
theorem decode_coordinate (b : I → Cardinal.{u}) (i : I)
    (hi : ℵ₀ ≤ b i) (hw : #I ≤ b i) (H : BooleanSimpleGraph B V) (v : V) :
    ∃ D : BooleanSimpleGraph B (DeltaCount.Stage (b i)),
      ∀ (G : ∀ j, BooleanSimpleGraph B (DeltaCount.Stage (b j)))
        (X : BooleanSimpleGraph B V) (R : RootFrame b G X), (∀ j x, R.leaf j x ≠ R.root) →
      ∀ (p : P) (f : V → V → B), ValMapAt (condition p) X H f →
      ∀ q ≤ p, condition q ≤ f R.root v →
      ∃ t ≤ q, ∃ g, MapAt (condition t) (G i) D g := by
  let W := DeltaCount.Stage (b i)
  let K (r : I) := (branchLabels H v r W).traceGraph H
  obtain ⟨D,block⟩ := blocks_on_stage (hi.trans_eq (mk_ord_toType _).symm)
    (hw.trans_eq (mk_ord_toType _).symm) K
  refine ⟨D,?_⟩
  intro G X R off p f hf q hq hv
  have hqp := condition_mono hq
  have bound : condition q ≤ upperDegree (H.bit v) I :=
    (le_inf hqp hv).trans ((hf.2 R.root v).upper R.root_bound)
  obtain ⟨s,hs,z,hz⟩ := condition_choose (D := f (R.stem i))
    (hqp.trans (hf.1.total (R.stem i)))
  have hsq := condition_mono hs
  have hsp := hsq.trans hqp
  have edge : condition s ≤ H.bit v z :=
    (le_inf le_rfl hz).trans ((hf.1.restrict_guest (A := X) hsp (fun _ _ => rfl)).neighbor
      (hsq.trans hv) (R.from_root i) z)
  have list : condition s ≤ ⨆ r, (ports (H.bit v) I).atSlot r z := by
    rw [(ports (H.bit v) I).exactList]
    exact le_inf (hsq.trans bound) edge
  obtain ⟨t,ht,r,hr⟩ := condition_choose list
  have hts := condition_mono ht
  have hu : condition s ≤ upperDegree (H.bit z) W :=
    (le_inf hsp hz).trans ((hf.2 (R.stem i) z).upper
      ((R.stem_bound i).trans_eq (mk_ord_toType _).symm))
  obtain ⟨g,hg⟩ := read_branch R off i r
    (hf.1.restrict_guest (A := X) (hts.trans hsp) (fun _ _ => rfl))
    (hts.trans (hsq.trans hv)) (hts.trans hz) (hts.trans hu) hr
  exact ⟨t,ht.trans hs,block r (G i) _ g hg⟩

#print axioms decode_coordinate
end MixedBV
end
