import SharpActualEMNegativeStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ w i j b K R U O C E S W Q D F T d g x L : V.obj}

/-- Read a signed row in the original terminal table. The two signs
describe the ordinary and the counterexample selectors. -/
def sharpEMSignedPick (V : ZFCModel.{0}) (U O S d g x : V.obj) (sign : Prop) :=
  V.mem x U ∧ (sharpEMInst V U S d g x ↔ sign) ∧
    ∀ y, V.mem y U → (sharpEMInst V U S d g y ↔ sign) → x = y ∨ V.atPair O x y

/-- A selected value in K is determined by the actual slice and the
canonical order of K alone. The slice need not be a truth table for K. -/
theorem sharp_actual_em_signed_pick_on (G : SharpEMDecoder V)
    (ob : V.Ordinal b) (base : sharpEMCanonicalAt V B b K R)
    (cut : sharpEMCutFrame V B i U O C E S) (bi : V.mem b i)
    (slice : sharpEMCutSlice V B K i L) (dc : V.mem d G.C)
    (gm : V.Map g V.omega K) (xk : V.mem x K) (sign : Prop) :
    sharpEMSignedPick V U O S d g x sign ↔ sharpEMSignedPick V K R L d g x sign := by
  obtain ⟨ku,edge,prior⟩ := sharp_actual_em_canonical_prior ob cut.1.1
    ((V.mem_succ _ _).mpr (.inl bi)) base cut.1.2
  have cc : V.mem d C := (sharp_actual_em_internal_frame_codes G cut.2).symm ▸ dc
  have inst (y : V.obj) (yk : V.mem y K) :
      sharpEMInst V K L d g y ↔ sharpEMInst V U S d g y := by
    obtain ⟨a,am,ga⟩ := sharp_assignment_push_exists yk gm
    have au := sharp_em_map_widen am ku
    have read := (sharp_actual_em_slice_read cut slice).2 d a cc am
    constructor
    · rintro ⟨t,tm,gt,yes⟩
      exact ⟨a,au,ga,read.mp (sharp_assignment_push_unique gm tm am gt ga ▸ yes)⟩
    · rintro ⟨t,tm,gt,yes⟩
      exact ⟨a,am,ga,read.mpr
        (sharp_assignment_push_unique (sharp_em_map_widen gm ku) tm au gt ga ▸ yes)⟩
  constructor
  · rintro ⟨_,yes,least⟩
    exact ⟨xk,(inst _ xk).trans yes,fun y yk hy =>
      (least _ (ku _ yk) ((inst _ yk).symm.trans hy)).imp id (edge _ _ xk yk).mpr⟩
  · rintro ⟨_,yes,least⟩
    refine ⟨ku _ xk,(inst _ xk).symm.trans yes,fun y yu hy => ?_⟩
    by_cases yk : V.mem y K
    · exact (least _ yk ((inst _ yk).trans hy)).imp id (edge _ _ xk yk).mp
    · exact .inr (prior _ _ xk yu yk)

/-- Actual simultaneous agreement of the truth tables, of both
selector graphs with results in the prescribed level and of the whole
negative domain for every rooted quantifier. No elementarity premise. -/
theorem SharpEMCandidateFacts.selectors (h : SharpEMCandidateFacts V B γ w)
    (G : SharpEMDecoder V) (ob : V.Ordinal b)
    (level : relativeLast V (sharpMarkedDefBase V B) b K) :
    ∃ L, longBlocks V (fun i => (sharpEMWordPoint V B w i ∧ sharpEMCutSlice V B K i L) ∧ V.mem b i) ∧
      ∀ i j U O C E S W Q D F T,
        V.mem b i → V.mem b j → sharpEMCutSlice V B K i L → sharpEMCutSlice V B K j L →
        sharpEMCutFrame V B i U O C E S → sharpEMCutFrame V B j W Q D F T →
        ∀ d g, V.mem d G.C → V.Map g V.omega K →
          (V.atPair S d g ↔ V.atPair T d g) ∧
          (∀ x, V.mem x K → ∀ sign : Prop,
            sharpEMSignedPick V U O S d g x sign ↔ sharpEMSignedPick V W Q T d g x sign) ∧
          (∀ p, V.mem p G.C → V.atPair G.Bdy p d →
            ((∃ x, sharpEMLeastFailure V U O S d g x) ↔ ∃ x, sharpEMLeastFailure V W Q T d g x)) := by
  obtain ⟨R,base,_⟩ := sharp_actual_em_canonical_at ob level
  obtain ⟨L,blocks,agree⟩ := h.refine ob level
  refine ⟨L,sharp_actual_em_high_blocks (fun _ q => (h.points _ q.1).1) blocks ob,?_⟩
  intro i j U O C E S W Q D F T bi bj left right f k d g dc gm
  have gu := sharp_em_map_widen gm (sharp_actual_em_slice_read f left).1
  have gw := sharp_em_map_widen gm (sharp_actual_em_slice_read k right).1
  have eq := (sharp_actual_em_internal_frame_codes G f.2).symm
  have same := agree _ _ _ _ _ _ _ _ _ _ _ _ left right f k
  refine ⟨same d g (eq ▸ dc) gm,fun x xk sign => ?_,fun p pc pd => ?_⟩
  · exact (sharp_actual_em_signed_pick_on G ob base f bi left dc gm xk sign).trans
      (sharp_actual_em_signed_pick_on G ob base k bj right dc gm xk sign).symm
  · exact (sharp_actual_em_negative_domain G f pc dc pd gu).trans
      ((not_congr (same p g (eq ▸ pc) gm)).trans (sharp_actual_em_negative_domain G k pc dc pd gw).symm)

end IU13B2.Dyadic.InternalTree.Loom
