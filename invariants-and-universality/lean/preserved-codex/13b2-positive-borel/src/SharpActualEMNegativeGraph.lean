import SharpActualEMLeastFailure
import SharpActualEMQuantifierClause
import SharpActualEMSliceTruthFailure
import SharpActualEMTupleFailure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {B γ i j K W O Q C E S D F T p d g x : V.obj}

/-- Exactly the domain test for the canonical negative selector, for
any internally coded occurrence d immediately under a quantifier p. -/
theorem sharp_actual_em_negative_domain (G : SharpEMDecoder V)
    (cut : sharpEMCutFrame V B i K O C E S)
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (gm : V.Map g V.omega K) :
    (∃ y, sharpEMLeastFailure V K O S d g y) ↔ ¬ V.atPair S p g := by
  rw [sharp_actual_em_quantifier_clause G cut.2 pc dc pd gm]
  constructor
  · exact fun ⟨y,yk,no,_⟩ all => no (all y yk)
  · intro fail
    apply sharp_actual_em_least_failure G cut dc gm
    exact Classical.byContradiction fun none => fail (fun y yk =>
      Classical.byContradiction fun no => none ⟨y,yk,no⟩)

/-- Restrict only those selector rows which actually occur under a
quantifier. No closure demand is made for unused decoder addresses. -/
def sharpEMNegativeClosed (G : SharpEMDecoder V) (K W Q T : V.obj) :=
  ∀ p d g y, V.mem p G.C → V.mem d G.C → V.atPair G.Bdy p d →
    V.Map g V.omega K → sharpEMLeastFailure V W Q T d g y → V.mem y K

theorem sharp_actual_em_negative_closed_iff (G : SharpEMDecoder V)
    (small : sharpEMCutFrame V B i K O C E S)
    (big : sharpEMCutFrame V B j W Q D F T) (ij : V.mem i j) :
    sharpEMNegativeClosed G K W Q T ↔
      ∀ c a, V.mem c C → V.mem a E → (V.atPair S c a ↔ V.atPair T c a) := by
  obtain ⟨kw,_,prior⟩ := sharp_actual_em_canonical_prior small.1.1 big.1.1
    ((V.mem_succ _ _).mpr (.inl ij)) small.1.2 big.1.2
  have ce := sharp_actual_em_internal_frame_codes G small.2
  constructor
  · intro closed c a cc ae
    apply Classical.byContradiction
    intro diff
    obtain ⟨p,g,d,x,_,pc,ge,_,_,dc,pd,xw,_,_,_,_,_,nx,old⟩ :=
      sharp_actual_em_slice_counterexample G small.2 big.2 kw cc ae diff
    have gm := (sharp_actual_em_cut_stock small _).mp ge
    obtain ⟨y,ly⟩ := sharp_actual_em_least_failure G big dc (sharp_em_map_widen gm kw) ⟨x,xw,nx⟩
    exact ly.2.1 (old _ (closed p d g y pc dc pd gm ly)).2
  intro agree p d g y pc dc pd gm ly
  have yes := (sharp_actual_em_negative_domain G big pc dc pd
    (sharp_em_map_widen gm kw)).mp ⟨y,ly⟩
  have no : ¬ V.atPair S p g :=
    fun h => yes ((agree _ _ (ce.symm ▸ pc) ((sharp_actual_em_cut_stock small _).mpr gm)).mp h)
  obtain ⟨x,xk,nx,_⟩ := (sharp_actual_em_negative_domain G small pc dc pd gm).mpr no
  obtain ⟨b,bm,gb⟩ := sharp_assignment_push_exists xk gm
  have fail : ¬ sharpEMInst V W T d g x := by
    rintro ⟨a,am,ga,t⟩
    have eq := sharp_assignment_push_unique (sharp_em_map_widen gm kw) am (sharp_em_map_widen bm kw) ga gb
    exact nx ⟨b,bm,gb,(agree _ _ (ce.symm ▸ dc) ((sharp_actual_em_cut_stock small _).mpr bm)).mpr (eq ▸ t)⟩
  apply Classical.byContradiction
  intro outside
  rcases ly.2.2 x (kw _ xk) fail with eq|yx
  · exact outside (eq.symm ▸ xk)
  · have wo := (sharp_actual_em_canonical_initial big.1.1 big.1.2 big.1.1
      (.inl rfl) (sharp_actual_em_order_last big.1.2)).2.1
    exact wo.1 _ _ (kw _ xk) ly.1 (prior _ _ xk ly.1 outside) yx


/-- The two selector graphs coincide, including on undefined rows. -/
theorem sharp_actual_em_negative_graph (G : SharpEMDecoder V)
    (small : sharpEMCutFrame V B i K O C E S)
    (big : sharpEMCutFrame V B j W Q D F T) (ij : V.mem i j)
    (closed : sharpEMNegativeClosed G K W Q T)
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (gm : V.Map g V.omega K) (x : V.obj) :
    sharpEMLeastFailure V K O S d g x ↔ sharpEMLeastFailure V W Q T d g x := by
  have agree := (sharp_actual_em_negative_closed_iff G small big ij).mp closed
  obtain ⟨kw,edge,prior⟩ := sharp_actual_em_canonical_prior small.1.1 big.1.1
    ((V.mem_succ _ _).mpr (.inl ij)) small.1.2 big.1.2
  have ce := sharp_actual_em_internal_frame_codes G small.2
  have inst (y : V.obj) (yk : V.mem y K) :
      sharpEMInst V K S d g y ↔ sharpEMInst V W T d g y := by
    obtain ⟨b,bm,gb⟩ := sharp_assignment_push_exists yk gm
    have bw := sharp_em_map_widen bm kw
    have same := agree d b (ce.symm ▸ dc) ((sharp_actual_em_cut_stock small _).mpr bm)
    constructor
    · rintro ⟨a,am,ga,s⟩
      exact ⟨b,bw,gb,same.mp (sharp_assignment_push_unique gm am bm ga gb ▸ s)⟩
    · rintro ⟨a,am,ga,t⟩
      exact ⟨b,bm,gb,same.mpr
        (sharp_assignment_push_unique (sharp_em_map_widen gm kw) am bw ga gb ▸ t)⟩
  constructor
  · rintro ⟨xk,nx,mn⟩
    refine ⟨kw _ xk,fun t => nx ((inst _ xk).mpr t),fun y yw ny => ?_⟩
    by_cases yk : V.mem y K
    · exact (mn _ yk (fun s => ny ((inst _ yk).mp s))).imp id (edge _ _ xk yk).mp
    · exact .inr (prior x y xk yw yk)
  · intro ly
    have xk := closed p d g x pc dc pd gm ly
    exact ⟨xk,fun s => ly.2.1 ((inst _ xk).mp s),fun y yk ny =>
      (ly.2.2 _ (kw _ yk) (fun t => ny ((inst _ yk).mpr t))).imp id (edge _ _ xk yk).mpr⟩
end IU13B2.Dyadic.InternalTree.Loom
