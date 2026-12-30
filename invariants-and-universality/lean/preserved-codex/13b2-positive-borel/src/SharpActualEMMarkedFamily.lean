import SharpActualEMBoundedHistory
import SharpActualEMRowOrder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {θ ℓ A γ D Q : V.obj}

/-- The level in this joint realization is the actual marked level at
the selected member of the original block. No selector or decoder
hypothesis is needed. Every suitable order works on this same level. -/
theorem sharp_actual_em_marked_family
    (og : V.Ordinal γ) (ag : V.sub A γ) (ol : V.Ordinal ℓ)
    (ot : V.Ordinal θ) (large : ¬ V.AtMost θ V.omega)
    (dm : V.Map D θ Q) (ord : ∀ i, V.mem i θ → V.Ordinal (V.app D i))
    (high : ∀ i, V.mem i θ → V.mem γ (V.app D i))
    (inc : ∀ i j, V.mem i θ → V.mem j θ → V.mem i j → V.mem (V.app D i) (V.app D j)) :
    ∃ G : SharpEMDecoder V, ∃ Big Words Terms s,
      (∀ z, V.mem z Big ↔ (∃ i, V.mem i ℓ ∧ z = V.ordered V.empty i) ∨
        (∃ x, (V.mem x (V.succ γ) ∨ x = A) ∧ z = V.ordered (V.succ V.empty) x)) ∧
      (∀ w, V.mem w Words ↔ V.Map w V.omega Big) ∧
      V.Product G.C Words Terms ∧ V.Map s Terms (V.power ℓ) ∧
      (∀ t, V.mem t Terms → V.AtMost (V.app s t) V.omega) ∧
      (∀ c w i, V.mem c G.C → V.mem w Words →
        (V.mem i (V.app s (V.ordered c w)) ↔
          V.mem i ℓ ∧ ∃ n, V.mem n V.omega ∧ V.atPair w n (V.ordered V.empty i))) ∧
      ∀ f, V.Map f V.omega Terms →
        ∃ B b M, V.sub B ℓ ∧ V.AtMost B V.omega ∧
          (∀ i, V.mem i B ↔ ∃ n, V.mem n V.omega ∧ V.mem i (V.app s (V.app f n))) ∧
          V.mem b θ ∧ V.Map M B (V.app D b) ∧
          (∀ i, V.mem i B → ∃ j, V.mem j b ∧ V.app M i = V.app D j) ∧
          (∀ i j, V.mem i B → V.mem j B → V.mem i j → V.mem (V.app M i) (V.app M j)) ∧
          ∃ U, relativeLast V (sharpMarkedDefBase V A) (V.app D b) U ∧
            V.isTrans U ∧ V.mem A U ∧ V.sub (V.app D b) U ∧
            (∀ x, V.Ordinal x → (V.mem x U ↔ V.mem x (V.app D b))) ∧
            (∃ O, sharpEMMinima V U O) ∧
            ∀ O, sharpEMMinima V U O →
              ∃ T Theory, V.isTrans T ∧ V.mem A T ∧ V.mem γ T ∧
                sharpEMFamily G U A O γ B M T Theory f := by
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨Big,Words,Terms,s,big,words,terms,sm,each,read,families⟩ :=
    sharp_actual_em_bounded_family G og ag ol ot large dm ord high inc
  refine ⟨G,Big,Words,Terms,s,big,words,terms,sm,each,read,?_⟩
  intro f fm
  obtain ⟨B,b,M,sub,small,exactB,bt,mm,old,mi,run⟩ := families _ fm
  obtain ⟨U,level,tr,au,du,seg⟩ := sharp_actual_em_history_level ag (ord _ bt) (high _ bt)
  exact ⟨B,b,M,sub,small,exactB,bt,mm,old,mi,U,level,tr,au,du,seg,run U tr du au⟩

end IU13B2.Dyadic.InternalTree.Loom
