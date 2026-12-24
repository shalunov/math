import IUVaughtGateGraphStock

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
variable {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

variable (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X)

omit [IsTopologicalGroup G] [PolishSpace X] in
instance : MulAction G (GateGraph B roots) where
  smul g p := liftVaught B roots (g • p.val.1)
  one_smul p := by
    change liftVaught B roots ((1 : G) • p.val.1)=p
    rw [one_smul]
    exact liftVaught_readback B roots p
  mul_smul g h p := by
    change liftVaught B roots ((g*h) • p.val.1)=liftVaught B roots (g • h • p.val.1)
    rw [mul_smul]

omit [PolishSpace X] in
theorem shift_vaught_eval (s : G) (p : GateGraph B roots) (c : VaughtNodes roots) (a : FiberIndex B) :
    (s • p).val.2 c a = p.val.2 c (shiftIndex B a s) := by
  change actualVaughtBits B roots (s • p.val.1) c a = p.val.2 c (shiftIndex B a s)
  rw [gateGraph_bits_exact B roots p c.val c.property]
  unfold actualVaughtBits
  rw [show (s • p.val.1∈deltaOn B c.val.read a) = (p.val.1∈deltaOn B c.val.read (shiftIndex B a s))
      from propext (deltaOn_shift B c.val.read a p.val.1 s)]

omit [PolishSpace X] in
instance : ContinuousSMul G (GateGraph B roots) := by
  constructor
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_fst.smul (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  · apply continuous_pi
    intro c
    apply continuous_pi
    intro a
    apply continuous_iff_continuousAt.mpr
    intro p
    let i := shiftIndex B a p.1
    have hfix : ∀ᶠ q : G×GateGraph B roots in 𝓝 p, shiftIndex B a q.1=i := by
      have t : ∀ᶠ q : G×GateGraph B roots in 𝓝 p, q.1∈fiberAt B ⟨a.1,B.q a.1 p.1⟩ :=
        (continuous_fst.continuousAt : ContinuousAt Prod.fst p).eventually
          ((B.openFiber a.1 (B.q a.1 p.1)).mem_nhds rfl)
      filter_upwards [t] with q hq
      change B.q a.1 q.1=B.q a.1 p.1 at hq
      dsimp [i,shiftIndex]
      rw [hq]
    have hconst : Continuous (fun q : G×GateGraph B roots=>q.2.val.2 c i) :=
      (continuous_apply i).comp ((continuous_apply c).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
    apply hconst.continuousAt.congr_of_eventuallyEq
    filter_upwards [hfix] with q hq
    change (q.1 • q.2).val.2 c a = q.2.val.2 c i
    rw [shift_vaught_eval,hq]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [BorelSpace X] in
theorem gateGraph_polish [∀ n,Countable (B.K n)] : PolishSpace (GateGraph B roots) := by
  let : Countable (FiberIndex B) := inferInstanceAs (Countable (Σ n,B.K n))
  let : PolishSpace Bool := PolishSpace.mk
  exact InvariantsUniversality.gdelta_polish_subtype (gateGraph_gdelta B roots)

omit [IsTopologicalGroup G] in
theorem measurable_liftVaught [∀ n,Countable (B.K n)] :
    @Measurable X (GateGraph B roots) _ (borel _) (liftVaught B roots) := by
  let : MeasurableSpace (GateGraph B roots) := borel _
  let : BorelSpace (GateGraph B roots) := ⟨rfl⟩
  let : PolishSpace (GateGraph B roots) := gateGraph_polish B roots
  let π : GateGraph B roots→X := fun p=>p.val.1
  have hm : MeasurableEmbedding π := (continuous_fst.comp continuous_subtype_val).measurableEmbedding
    (fun p q h=>by
      change p.val.1=q.val.1 at h
      exact (liftVaught_readback B roots p).symm.trans
        ((congrArg (liftVaught B roots) h).trans (liftVaught_readback B roots q)))
  intro U hU
  have he : (liftVaught B roots) ⁻¹' U = π '' U := by
    ext x
    constructor
    · intro hx
      exact ⟨liftVaught B roots x,hx,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      change liftVaught B roots p.val.1 ∈ U
      rwa [liftVaught_readback B roots p]
  rw [he]
  exact hm.measurableSet_image' hU

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.measurable_liftVaught
