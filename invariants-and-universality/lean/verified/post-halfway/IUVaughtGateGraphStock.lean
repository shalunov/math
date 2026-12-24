import IUVaughtCodeStock
import IUGdeltaPolishSubtypeStock

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

abbrev VaughtNodes (roots : ℕ→VaughtCode X) := VaughtCode.codeBank roots
instance (roots : ℕ→VaughtCode X) : Countable (VaughtNodes roots) :=
  (VaughtCode.codeBank_countable roots).to_subtype

abbrev VaughtBits (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X) :=
  VaughtNodes roots→FiberIndex B→Bool

def rhsGate (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X)
    (p : X×VaughtBits B roots) (a : FiberIndex B) :
    (c : VaughtCode X)→ c∈VaughtCode.codeBank roots→Prop
  | .basic U _,_=>p.1∈deltaOn B U a
  | .compl c,h=>
    ∃ b : FiberIndex B,fiberAt B b⊆fiberAt B a ∧
      p.2 ⟨c,VaughtCode.child_mem_codeBank h 0⟩ b=false
  | .sum c,h=>∃ n,p.2 ⟨c n,VaughtCode.child_mem_codeBank h n⟩ a=true

def gateGraph (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X) :
    Set (X×VaughtBits B roots) :=
  {p | ∀ (z : VaughtNodes roots) (a : FiberIndex B),
      (p.2 z a=true ↔ rhsGate B roots p a z.val z.property)}

abbrev GateGraph (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X) := gateGraph B roots

omit [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [PolishSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousSMul G X] in
theorem bitOpen (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X)
    (n : VaughtNodes roots) (a : FiberIndex B) (b : Bool) :
    IsOpen {p : X×VaughtBits B roots | p.2 n a=b} := by
  have h : Continuous (fun p : X×VaughtBits B roots=>p.2 n a) :=
    (continuous_apply a).comp ((continuous_apply n).comp continuous_snd)
  exact (isOpen_discrete ({b} : Set Bool)).preimage h

omit [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [PolishSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousSMul G X] in
theorem bitClosed (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X)
    (n : VaughtNodes roots) (a : FiberIndex B) (b : Bool) :
    IsClosed {p : X×VaughtBits B roots | p.2 n a=b} := by
  have h : Continuous (fun p : X×VaughtBits B roots=>p.2 n a) :=
    (continuous_apply a).comp ((continuous_apply n).comp continuous_snd)
  exact isClosed_eq h continuous_const

omit [MeasurableSpace G] [BorelSpace G] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem rhsGate_open (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X)
    (a : FiberIndex B) (c : VaughtCode X) (hc : c∈VaughtCode.codeBank roots) :
    IsOpen {p : X×VaughtBits B roots | rhsGate B roots p a c hc} := by
  cases c with
  | basic U hU=>exact (deltaOn_open B hU a).preimage continuous_fst
  | compl c =>
    have he : {p : X×VaughtBits B roots | rhsGate B roots p a (.compl c) hc} =
        ⋃ b : {b : FiberIndex B // fiberAt B b⊆fiberAt B a},
          {p | p.2 ⟨c,VaughtCode.child_mem_codeBank hc 0⟩ b.val=false} := by
      ext p
      constructor
      · rintro ⟨b,hb,hp⟩
        exact mem_iUnion.mpr ⟨⟨b,hb⟩,hp⟩
      · intro h
        obtain ⟨b,hb⟩ := mem_iUnion.mp h
        exact ⟨b.val,b.property,hb⟩
    rw [he]
    exact isOpen_iUnion fun b=>bitOpen B roots _ b.val false
  | sum c =>
    have he : {p : X×VaughtBits B roots | rhsGate B roots p a (.sum c) hc} =
        ⋃ n,{p | p.2 ⟨c n,VaughtCode.child_mem_codeBank hc n⟩ a=true} := by
      ext p
      constructor
      · rintro ⟨n,hn⟩
        exact mem_iUnion.mpr ⟨n,hn⟩
      · intro h
        obtain ⟨n,hn⟩ := mem_iUnion.mp h
        exact ⟨n,hn⟩
    rw [he]
    exact isOpen_iUnion fun n=>bitOpen B roots _ a true

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [BorelSpace X] in
theorem gateGraph_gdelta (B : QuotientChartBasis.{u,w} G) [∀ n,Countable (B.K n)]
    (roots : ℕ→VaughtCode X) : IsGδ (gateGraph B roots) := by
  let : Countable (FiberIndex B) := inferInstanceAs (Countable (Σ n,B.K n))
  let : PolishSpace Bool := PolishSpace.mk
  have hgate (n : VaughtNodes roots) (a : FiberIndex B) :
      IsGδ {p : X×VaughtBits B roots | (p.2 n a=true ↔ rhsGate B roots p a n.val n.property)} := by
    let U := {p : X×VaughtBits B roots | rhsGate B roots p a n.val n.property}
    have ho : IsOpen U := rhsGate_open B roots a n.val n.property
    let V (b : Bool) := {p : X×VaughtBits B roots | p.2 n a=b}
    have he : {p : X×VaughtBits B roots | (p.2 n a=true ↔ rhsGate B roots p a n.val n.property)} =
      (V true∩U) ∪ (V false∩Uᶜ) := by
      ext p
      cases h : p.2 n a <;> simp [V,U,h]
    rw [he]
    exact ((bitOpen B roots n a true).inter ho).isGδ.union
      (((bitClosed B roots n a false).inter ho.isClosed_compl).isGδ)
  have he : gateGraph B roots =
      ⋂ (n : VaughtNodes roots) (a : FiberIndex B),
        {p | p.2 n a=true ↔ rhsGate B roots p a n.val n.property} := by
    ext p
    simp [gateGraph]
  rw [he]
  exact IsGδ.iInter fun n=>IsGδ.iInter fun a=>hgate n a

def actualVaughtBits (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X)
    (x : X) (c : VaughtNodes roots) (a : FiberIndex B) : Bool :=
  if x∈deltaOn B c.val.read a then true else false

omit [PolishSpace X] in
theorem actualVaughtBits_gate (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X)
    (x : X) (c : VaughtCode X) (hc : c∈VaughtCode.codeBank roots) (a : FiberIndex B) :
    (actualVaughtBits B roots x ⟨c,hc⟩ a=true) ↔
      rhsGate B roots (x,actualVaughtBits B roots x) a c hc := by
  cases c with
  | basic U hU =>
    change ((if x∈deltaOn B U a then true else false)=true) ↔ x∈deltaOn B U a
    split_ifs <;> simp_all
  | compl c =>
    change ((if x∈deltaOn B c.readᶜ a then true else false)=true) ↔
      ∃ b : FiberIndex B,fiberAt B b⊆fiberAt B a ∧
        ((if x∈deltaOn B c.read b then true else false)=false)
    rw [show ((if x∈deltaOn B c.readᶜ a then true else false)=true) ↔
      x∈deltaOn B c.readᶜ a by split_ifs <;> simp_all,deltaOn_compl B c.read_measurable a x]
    exact exists_congr fun b=>and_congr_right fun _=>by split_ifs <;> simp_all
  | sum c =>
    change ((if x∈deltaOn B (⋃ n,(c n).read) a then true else false)=true) ↔
      ∃ n,((if x∈deltaOn B (c n).read a then true else false)=true)
    rw [deltaOn_iUnion]
    by_cases h : x∈⋃ n,deltaOn B (c n).read a
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      simp only [ite_eq_left h,eq_self,true_iff]
      exact ⟨n,ite_eq_left hn⟩
    · simp only [ite_eq_right h,Bool.false_eq_true,false_iff,not_exists]
      intro n
      exact fun h'=>(h (mem_iUnion.mpr ⟨n,by split_ifs at h' with hh; exact hh⟩))

def liftVaught (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X) (x : X) :
    GateGraph B roots :=
  ⟨(x,actualVaughtBits B roots x),fun n a=>actualVaughtBits_gate B roots x n.val n.property a⟩

omit [PolishSpace X] in
theorem gateGraph_bits_exact (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X)
    (p : GateGraph B roots) (c : VaughtCode X) (hc : c∈VaughtCode.codeBank roots)
    (a : FiberIndex B) : p.val.2 ⟨c,hc⟩ a=actualVaughtBits B roots p.val.1 ⟨c,hc⟩ a := by
  have go : ∀ c : VaughtCode X,∀ hc : c∈VaughtCode.codeBank roots,∀ a : FiberIndex B,
      p.val.2 ⟨c,hc⟩ a=actualVaughtBits B roots p.val.1 ⟨c,hc⟩ a := by
    intro c
    induction c with
    | basic U hU =>
      intro hc a
      have hp := p.property ⟨.basic U hU,hc⟩ a
      have ha := actualVaughtBits_gate B roots p.val.1 (.basic U hU) hc a
      exact Bool.eq_iff_iff.mpr (hp.trans ha.symm)
    | compl c ih =>
      intro hc a
      have hp := p.property ⟨.compl c,hc⟩ a
      have ha := actualVaughtBits_gate B roots p.val.1 (.compl c) hc a
      apply Bool.eq_iff_iff.mpr
      refine hp.trans (Iff.trans ?_ ha.symm)
      change (∃ b : FiberIndex B,fiberAt B b⊆fiberAt B a ∧
        p.val.2 ⟨c,VaughtCode.child_mem_codeBank hc 0⟩ b=false) ↔ _
      exact exists_congr fun b=>and_congr_right fun _=>by
        rw [ih (VaughtCode.child_mem_codeBank hc 0) b]
    | sum c ih =>
      intro hc a
      have hp := p.property ⟨.sum c,hc⟩ a
      have ha := actualVaughtBits_gate B roots p.val.1 (.sum c) hc a
      apply Bool.eq_iff_iff.mpr
      refine hp.trans (Iff.trans ?_ ha.symm)
      change (∃ n,p.val.2 ⟨c n,VaughtCode.child_mem_codeBank hc n⟩ a=true) ↔ _
      exact exists_congr fun n=>by
        rw [ih n (VaughtCode.child_mem_codeBank hc n) a]
  exact go c hc a

omit [PolishSpace X] in
theorem liftVaught_readback (B : QuotientChartBasis.{u,w} G) (roots : ℕ→VaughtCode X)
    (p : GateGraph B roots) : liftVaught B roots p.val.1=p := by
  exact Subtype.ext (Prod.ext rfl (funext fun n=>funext fun a=>
    (gateGraph_bits_exact B roots p n.val n.property a).symm))

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.gateGraph_gdelta
#print axioms InvariantsUniversality.NonarchimedeanTSI.liftVaught_readback
