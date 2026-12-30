import SharpActualEMBoundSearch
import SharpActualEMCapTest
import SharpActualEMPullStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k i j v K W O Q C D E F S T w : V.obj}

/-- A single bound before choosing either of the two word diagrams. -/
def sharpEMCutoff (V : ZFCModel.{0}) (A γ k : V.obj) :=
  ∀ σ τ L R v, let w := sharpEMWordWitness V γ σ τ L R
    sharpEMWordPoint V A w v →
    (sharpEMCompatibility V A (sharpEMWordPoint V A w) ↔
      ∀ j, V.mem j k → sharpEMCapTest V A w j)

theorem sharp_actual_em_cutoff (V : ZFCModel.{0}) (A γ : V.obj) :
    ∃ k, V.Ordinal k ∧ sharpEMCutoff V A γ k := by
  obtain ⟨k,ok,search⟩ := sharp_actual_em_word_search V A γ
    (fun M B w j => ¬ sharpEMCapTest M B w j)
    (fun b w j => (sharp_actual_em_uniform_cap_test b w j).neg)
  refine ⟨k,ok,fun σ τ L R v pv => ?_⟩
  rw [sharp_actual_em_cap_test]
  refine ⟨fun h j _ => h j,?_⟩
  intro h j pj
  apply Classical.byContradiction
  intro no
  have oj := (sharp_actual_em_point_above (sharp_actual_em_word_point_left pj)).2.2.1
  obtain ⟨r,rk,bad⟩ := search σ τ L R v pv ⟨j,oj,fun pass => no (pass pj)⟩
  exact bad (h r rk)

theorem sharp_actual_em_cutoff_raise {b : V.obj} (s : sharpEMCutoff V A γ k) (kb : V.sub k b) :
    sharpEMCutoff V A γ b := by
  intro σ τ L R v w pv
  refine ⟨fun ok j _ => (sharp_actual_em_cap_test V _ _).mp ok j,?_⟩
  exact fun h => (s _ _ _ _ _ pv).mpr (fun j jk => h j (kb j jk))

end IU13B2.Dyadic.InternalTree.Loom
