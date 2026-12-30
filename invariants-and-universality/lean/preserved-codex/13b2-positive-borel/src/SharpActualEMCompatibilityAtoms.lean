import SharpActualEMFrameAtomsTruth
import SharpActualEMSliceTruthFailure
import SharpActualEMBoundedInput

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ : V.obj} {P : V.obj → Prop}

/-- One internal stock of quantifier-free codes works for both clauses
of compatibility and every cut. The auxiliary frame on omega serves
only to obtain this set, even when P is empty. -/
theorem sharp_actual_em_compatibility_atoms (og : V.Ordinal γ) (bg : V.sub B γ)
    (ord : ∀ i, P i → V.Ordinal i ∧ V.mem γ i) (G : SharpEMDecoder V) :
    ∃ D, (∀ c, V.mem c D ↔ sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy c) ∧
      (∀ i j, P i → P j → V.mem i j → ∀ U O C E S W R C' F T,
        sharpEMCutFrame V B i U O C E S → sharpEMCutFrame V B j W R C' F T →
        ∀ c a, V.mem c D → V.mem a E → (V.atPair S c a ↔ V.atPair T c a)) ∧
      (∀ j, P j → ∀ U O C E S, sharpEMCutFrame V B j U O C E S →
        sharpEMFrameGood V B U D S (fun i => P i ∧ V.mem i j)) := by
  obtain ⟨_,_,_,_,_,_,frame,_⟩ := sharp_actual_em_literal_frame_rows G V.omega B
  obtain ⟨_,D,codes,_⟩ := sharp_actual_em_ticket_good_no_quantifier og bg ord G frame
  refine ⟨D,codes,?_,?_⟩
  · intro i j _ _ ij U O C E S W R C' F T small big c a cd ae
    apply sharp_actual_em_slice_no_quantifier (G := G) small.2 big.2
      (sharp_actual_em_cut_sub small big ij) _ ae
    rw [sharp_actual_em_internal_frame_codes G small.2]
    exact (codes _).mp cd
  · intro j _ U O C E S cut
    have below (i : V.obj) (hi : P i ∧ V.mem i j) := ord i hi.1
    obtain ⟨_,D',codes',good⟩ := sharp_actual_em_ticket_good_no_quantifier og bg below G cut.2
    have eq : D = D' := V.laws.ext _ _ fun c => (codes c).trans (codes' c).symm
    rw [eq]
    exact good

end IU13B2.Dyadic.InternalTree.Loom
