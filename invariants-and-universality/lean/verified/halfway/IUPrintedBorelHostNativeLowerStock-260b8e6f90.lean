import IUPrintedBorelHostXorFactorStock

open Set Function MeasurableSpace
open scoped Classical Topology
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe v w k l

abbrev HostEventConstant (A : Set FairTape) (_ : Unit) : Set FairTape := A

theorem hostEventConstant_measurable {A : Set FairTape} (mA : MeasurableSet A) :
    MeasurableSet {p : Unit×FairTape | p.2∈HostEventConstant A p.1} :=
  mA.preimage measurable_snd

abbrev HostNativePower {K : Type v} [Countable K] {A : Set FairTape} (mA : MeasurableSet A)
    (e : ℕ→K) :=
  EventPartitionFiber (HostEventConstant A) (hostEventConstant_measurable mA) e ()

section Lower
variable {K : Type v} [Countable K] (e : ℕ→K) (he : Surjective e)
  {S : Type w} (arity : S→ℕ) (ops : ∀ s,(Fin (arity s)→K)→K)
  {n m : ℕ} (a b : Fin n→K) (c d : Fin m→K) (t : FieldcutTerm arity (Fin n⊕Fin m))

/-- An arbitrary Borel algebra in the same signature receives the
actual Boolean-power guest by a Borel algebra embedding. No Horn
hypothesis on the target is built into the lower obstruction. -/
def HostReceivesNativePower {W : Type k} [MeasurableSpace W] (oW : ∀ s,(Fin (arity s)→W)→W)
    {A : Set FairTape} (mA : MeasurableSet A) : Prop :=
  ∃ g : HostNativePower mA e→W,Measurable g ∧ Injective g ∧
    ∀ s (p : Fin (arity s)→HostNativePower mA e),
      g (partitionOperation (eventCodeOps _ (hostEventConstant_measurable mA))
        (eventCodeSemantics _ (hostEventConstant_measurable mA)) e he (ops s) () p)=oW s (g∘p)

def hostFixedComparison {W : Type k} (oW : ∀ s,(Fin (arity s)→W)→W) :
    Set (FieldcutRoleLabels W n m × FieldcutRoleLabels W n m) :=
  {p | t.eval oW (Sum.elim p.1.1 p.2.2)≠t.eval oW (Sum.elim p.1.1 p.1.2)}

theorem hostFixedComparison_measurable {W : Type k} [MeasurableSpace W] [MeasurableEq W]
    (oW : ∀ s,(Fin (arity s)→W)→W) (mW : ∀ s,Measurable (oW s)) :
    MeasurableSet (hostFixedComparison arity t oW) := by
  have h₁ : Measurable (fun p : FieldcutRoleLabels W n m × FieldcutRoleLabels W n m =>
      t.eval oW (Sum.elim p.1.1 p.2.2)) :=
    t.eval_measurable oW mW _ (by
      intro i
      cases i with
      | inl i => exact (measurable_pi_apply i).comp measurable_fst.fst
      | inr j => exact (measurable_pi_apply j).comp measurable_snd.snd)
  have h₀ : Measurable (fun p : FieldcutRoleLabels W n m × FieldcutRoleLabels W n m =>
      t.eval oW (Sum.elim p.1.1 p.1.2)) :=
    t.eval_measurable oW mW _ (by
      intro i
      cases i with
      | inl i => exact (measurable_pi_apply i).comp measurable_fst.fst
      | inr j => exact (measurable_pi_apply j).comp measurable_fst.snd)
  exact (h₁.eq h₀).not.setOf

def hostConstantFieldToFiber {A : Set FairTape} (mA : MeasurableSet A)
    (p : EventPartitionField (HostEventConstant A) (hostEventConstant_measurable mA) e) :
    HostNativePower mA e :=
  ⟨p.val.2,by simpa only [Subsingleton.elim p.val.1 ()] using p.property⟩

theorem hostConstantFieldToFiber_measurable {A : Set FairTape} (mA : MeasurableSet A) :
    Measurable (hostConstantFieldToFiber e mA) :=
  (measurable_snd.comp measurable_subtype_coe).subtype_mk

theorem hostReceivedPower_real_labels {W : Type k} [MeasurableSpace W] [StandardBorelSpace W]
    (oW : ∀ s,(Fin (arity s)→W)→W) (mW : ∀ s,Measurable (oW s))
    (h₀ : t.eval ops (Sum.elim a c)=t.eval ops (Sum.elim a d))
    (h₁ : t.eval ops (Sum.elim b c)≠t.eval ops (Sum.elim b d))
    {A : Set FairTape} (mA : MeasurableSet A)
    (h : HostReceivesNativePower e he arity ops oW mA) :
    ∃ L M : FairTape→FieldcutRoleLabels W n m,Measurable L ∧ Measurable M ∧
      ∀ x y,xorDifference (x,y)∈A ↔ (L x,M y)∈hostFixedComparison arity t oW := by
  obtain ⟨g,mg,ig,hg⟩ := h
  let B : FieldcutEmbedding (HostEventConstant A) (hostEventConstant_measurable mA) e he arity ops W :=
    { ms := inferInstance
      std := inferInstance
      operation := oW
      measurable_operation := mW
      image := g∘hostConstantFieldToFiber e mA
      measurable_image := mg.comp (hostConstantFieldToFiber_measurable e mA)
      fiber_injective := by intro z; cases z; exact ig
      preserves := by intro z s p; cases z; exact hg s p }
  let L := fieldcutRoleLabels B a b c d false
  let M := fieldcutRoleLabels B a b c d true
  let t₀ (x : FairTape) := ((),x)
  have mt₀ : Measurable t₀ := measurable_const.prodMk measurable_id
  exact ⟨L∘t₀,M∘t₀,(measurable_fieldcutRoleLabels B a b c d false).comp mt₀,
    (measurable_fieldcutRoleLabels B a b c d true).comp mt₀,fun x y=>
      fieldcutRoleComparison_exact B a b c d t h₀ h₁ () (x,y)⟩

set_option maxHeartbeats 1400000 in
theorem hostNoCountableBorelNativePowerFamily {W : ℕ→Type k}
    [∀ i,MeasurableSpace (W i)] [∀ i,StandardBorelSpace (W i)]
    (oW : ∀ i s,(Fin (arity s)→W i)→W i) (mW : ∀ i s,Measurable (oW i s))
    (h₀ : t.eval ops (Sum.elim a c)=t.eval ops (Sum.elim a d))
    (h₁ : t.eval ops (Sum.elim b c)≠t.eval ops (Sum.elim b d)) :
    ∃ (A : Set FairTape) (mA : MeasurableSet A),∀ i,
      ¬ HostReceivesNativePower e he arity ops (oW i) mA := by
  let B i := FieldcutRoleLabels (W i) n m
  have code (i : ℕ) : ∃ e : B i→FairTape,MeasurableEmbedding e := by
    obtain ⟨e,me,ie⟩ := measurable_injection_nat_bool_of_countablySeparated (B i)
    exact ⟨e,me.measurableEmbedding ie⟩
  choose code hcode using code
  let enc (i : ℕ) (p : B i×B i) := (code i p.1,code i p.2)
  have henc (i : ℕ) : MeasurableEmbedding (enc i) :=
    (((hcode i).measurable.comp measurable_fst).prodMk ((hcode i).measurable.comp measurable_snd)).measurableEmbedding
      (by intro p q h; exact Prod.ext ((hcode i).injective (congrArg Prod.fst h)) ((hcode i).injective (congrArg Prod.snd h)))
  let R (i : ℕ) := enc i '' hostFixedComparison arity t (oW i)
  have mR (i : ℕ) : MeasurableSet (R i) := (henc i).measurableSet_image.2
    (hostFixedComparison_measurable arity t (oW i) (mW i))
  obtain ⟨A,mA,impossible⟩ := hostTape_comparison_diagonal R mR
  refine ⟨A,mA,fun i h=>?_⟩
  obtain ⟨L,M,mL,mM,rel⟩ := hostReceivedPower_real_labels e he arity ops a b c d t
    (oW i) (mW i) h₀ h₁ mA h
  have r (x y : FairTape) : xorDifference (x,y)∈A ↔ (code i (L x),code i (M y))∈R i :=
    (rel x y).trans ⟨fun hr=>⟨(L x,M y),hr,rfl⟩,by
      rintro ⟨u,hu,himages⟩
      have eq : u=(L x,M y) := (henc i).injective (show enc i u=enc i (L x,M y) from himages)
      exact eq ▸ hu⟩
  obtain ⟨f,cf,eq⟩ := hostTape_BorelLabels_continuousFactor (code i ∘ L) (code i ∘ M)
    ((hcode i).measurable.comp mL) ((hcode i).measurable.comp mM) A (R i) r
  exact impossible i f cf eq

/-- Includes all finite lists (including the empty list) and every
countably infinite index type, with arbitrary Borel receiver algebras. -/
theorem hostNoCountableBorelNativePowerFamily_indexed
    {I : Type l} [Countable I] {W : I→Type k}
    [∀ i,MeasurableSpace (W i)] [∀ i,StandardBorelSpace (W i)]
    (oW : ∀ i s,(Fin (arity s)→W i)→W i) (mW : ∀ i s,Measurable (oW i s))
    (h₀ : t.eval ops (Sum.elim a c)=t.eval ops (Sum.elim a d))
    (h₁ : t.eval ops (Sum.elim b c)≠t.eval ops (Sum.elim b d)) :
    ∃ (A : Set FairTape) (mA : MeasurableSet A),∀ i,
      ¬ HostReceivesNativePower e he arity ops (oW i) mA := by
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨∅,MeasurableSet.empty,fun i=>(h.false i).elim⟩
  | inr h =>
    let _ := h
    obtain ⟨f,hf⟩ := exists_surjective_nat I
    obtain ⟨A,mA,no⟩ := hostNoCountableBorelNativePowerFamily e he arity ops a b c d t
      (fun i=>oW (f i)) (fun i=>mW (f i)) h₀ h₁
    exact ⟨A,mA,fun i=>by obtain ⟨j,rfl⟩ := hf i; exact no j⟩

end Lower

#print axioms hostReceivedPower_real_labels
#print axioms hostNoCountableBorelNativePowerFamily_indexed

end
end InvariantsUniversality.MarkedTable
