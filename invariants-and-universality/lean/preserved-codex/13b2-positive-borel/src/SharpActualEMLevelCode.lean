import SharpActualEMNamedLevel
import SharpActualEMFormulaGuard
import SharpActualEMMarkRepoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}

variable {k v Y d : V.obj}

/-- The prefix bound comes from the actual body. Trials range over
the entire earlier marked carrier. -/
theorem SharpEMRealizationTest.level_code (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (dc : V.mem d G.C) :
    ∃ n c, sharpEMBodyBound V d n ∧ V.mem c G.C ∧
      ∀ i u U K O C E S b, sharpEMRealizingLevel V A γ σ σ L L i u U →
        relativeLast V (sharpMarkedDefBase V A) i K → sharpEMCutFrame V A u U O C E S →
        V.Map b V.omega U → V.app b n = i → V.app b (V.succ n) = A →
        (V.atPair S c b ↔ ∀ y, V.mem y K → sharpEMInst V U S d b y) := by
  obtain ⟨n,bound⟩ := sharp_actual_em_body_bound G dc
  obtain ⟨φ,read⟩ := q.level_guard
  obtain ⟨a,aw,slots⟩ := sharp_actual_em_mark_slots V bound.1
  obtain ⟨c,cc,code⟩ := sharp_actual_em_formula_guard G dc φ a aw
  refine ⟨n,c,bound,cc,?_⟩
  intro i u U K O C E S b low level f bm bi ba
  obtain ⟨ku,mem⟩ := read _ _ _ _ low level
  rw [code _ _ _ _ _ _ f.2 bm]
  constructor
  · intro all y yk
    have yu := ku _ yk
    obtain ⟨s,sm,bs⟩ := sharp_assignment_push_exists yu bm
    apply all y yu s sm bs
    rw [slots _ _ _ _ _ _ bm sm bi ba bs]
    exact (mem _ yu).mpr yk
  · intro all y yu s sm bs test
    rw [slots _ _ _ _ _ _ bm sm bi ba bs] at test
    exact all _ ((mem _ yu).mp test)

end IU13B2.Dyadic.InternalTree.Loom
