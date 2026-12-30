import SharpActualEMLevelCode
import SharpActualEMRangeBad
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}

variable {k v Y d n : V.obj}

/-- One quantifier step in the internal induction. The compared
predicates are the actual coded rows, not syntactic translations
postulated to exist in the smaller level. -/
theorem SharpEMRealizationTest.range_step (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (dc : V.mem d G.C) (nw : V.mem n V.omega) :
    ∃ c, V.mem c G.C ∧
      ∀ i u U K O C E S, sharpEMRealizingLevel V A γ σ σ L L i u U →
        relativeLast V (sharpMarkedDefBase V A) i K → sharpEMCutFrame V A u U O C E S →
        (sharpEMRangeAll V K i A n U S c ↔ sharpEMRangeAll V K i A (V.succ n) U S d) := by
  obtain ⟨φ,read⟩ := q.level_guard
  obtain ⟨a,aw,slots⟩ := sharp_actual_em_mark_slots V nw
  obtain ⟨c,cc,code⟩ := sharp_actual_em_formula_guard G dc φ a aw
  refine ⟨_,cc,?_⟩
  intro i u U K O C E S low level f
  obtain ⟨ku,mem⟩ := read _ _ _ _ low level
  constructor
  · intro all b bm row
    obtain ⟨s,sm,sb⟩ := sharp_actual_em_assignment_tail bm
    obtain ⟨yk,r⟩ := (sharp_actual_em_range_push nw sm bm sb).mp row
    have test := (code _ _ _ _ _ _ f.2 sm).mp (all s sm r) _ (ku _ yk) b bm sb
    rw [slots _ _ _ _ _ _ sm bm r.2.1 r.2.2.1 sb] at test
    obtain ⟨l,lm,sl,sat⟩ := test ((mem _ (ku _ yk)).mpr yk)
    exact sharp_assignment_push_unique sm lm bm sl sb ▸ sat
  · intro all s sm r
    rw [code _ _ _ _ _ _ f.2 sm]
    intro y yu b bm sb test
    rw [slots _ _ _ _ _ _ sm bm r.2.1 r.2.2.1 sb] at test
    exact ⟨b,bm,sb,all b bm ((sharp_actual_em_range_push nw sm bm sb).mpr
      ⟨(mem _ yu).mp test,r⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
