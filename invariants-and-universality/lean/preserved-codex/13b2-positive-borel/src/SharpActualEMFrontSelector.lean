import SharpActualEMFrontRange
import SharpActualEMRankedSelector
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A Y W i j n s t a b c p d v Q D E T γ σ L k : V.obj}
  {H : V.obj → Prop}

variable {G : SharpEMDecoder V}

theorem SharpEMFrontMin.selector (mn : SharpEMFrontMin G A Y W T j p)
    (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (cut : sharpEMCutFrame V A v W Q D E T)
    (f : SharpEMFront V Y W i j n s t) (ab : sharpEMReadPair V A W i n s t a b)
    (diff : ¬ (V.atPair T p a ↔ V.atPair T p b)) :
    ∃ d y, (SharpEMTupleFailure G A W i n s t E T p d a b y ∧
      sharpEMLeastFailure V W Q T d b y) ∨
      (SharpEMTupleFailure G A W i n t s E T p d b a y ∧
        sharpEMLeastFailure V W Q T d a y) := by
  obtain ⟨_,_,_,_,_,r⟩ := sharp_actual_em_slice_reader G cut.2
  by_cases yes : V.atPair T p a
  · have no := fun h => diff ⟨fun _ => h,fun _ => yes⟩
    obtain ⟨d,y,bad⟩ := sharp_actual_em_ranked_selector cut r q.facts.bound q.facts.mark
      q.low_ord f.base f.len f.upper f.lower mn.code ab.1 ab.2.1 ab.2.2 (mn.before f) yes no
    exact ⟨d,y,.inl bad⟩
  have bp : V.atPair T p b := Classical.byContradiction fun no => diff (iff_of_false yes no)
  obtain ⟨d,y,bad⟩ := sharp_actual_em_ranked_selector cut r q.facts.bound q.facts.mark
    q.low_ord f.base f.len f.lower f.upper mn.code ab.2.1 ab.1
    (sharp_actual_em_tuple_symm ab.2.2)
    (fun c u v cc lt um vm uv => (mn.before f c v u cc lt vm um (sharp_actual_em_tuple_symm uv)).symm)
    bp yes
  exact ⟨d,y,.inr bad⟩

/-- At a disagreement the two trials agree whenever the pushed
pair is itself a permitted pair of names. -/
theorem SharpEMFrontMin.instance (mn : SharpEMFrontMin G A Y W T j p)
    (f : SharpEMFront V Y W i j n s t) (ab : sharpEMReadPair V A W i n s t a b)
    (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    {x y : V.obj} (xw : V.mem x W) (yw : V.mem y W)
    (xy : sharpEMFrameVaries V A i n s t x y) :
    sharpEMInst V W T d a x ↔ sharpEMInst V W T d b y := by
  obtain ⟨am,bm,pair⟩ := ab
  obtain ⟨u,um,au⟩ := sharp_assignment_push_exists xw am
  obtain ⟨z,zm,bz⟩ := sharp_assignment_push_exists yw bm
  have row := mn.before f d u z dc (G.decrease _ _ mn.code dc (.inr (.inr pd))) um zm
    (sharp_actual_em_tuple_push am bm pair xy um zm au bz)
  constructor
  · rintro ⟨l,lm,al,sat⟩
    exact ⟨z,zm,bz,row.mp (sharp_assignment_push_unique am lm um al au ▸ sat)⟩
  rintro ⟨l,lm,bl,sat⟩
  exact ⟨u,um,au,row.mpr (sharp_assignment_push_unique bm lm zm bl bz ▸ sat)⟩

end IU13B2.Dyadic.InternalTree.Loom
