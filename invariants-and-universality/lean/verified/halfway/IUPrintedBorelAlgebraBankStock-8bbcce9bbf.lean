import IUPrintedUniversalBorelRankCodesStock

open Set Function TopologicalSpace MeasurableSpace Ordinal
open scoped Classical Topology
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe u w

private theorem hostOpenEnum_exists (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    ∃ e : ℕ→Option ↥(countableBasis X),Surjective e := by
  let _ : Countable ↥(countableBasis X) := (countable_countableBasis X).to_subtype
  exact exists_surjective_nat _

def hostOpenEnum (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] (n : ℕ) : Set X :=
  ((hostOpenEnum_exists X).choose n).elim ∅ Subtype.val

theorem hostOpenEnum_isOpen (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] (n : ℕ) :
    IsOpen (hostOpenEnum X n) := by
  unfold hostOpenEnum
  cases (hostOpenEnum_exists X).choose n with
  | none => exact isOpen_empty
  | some s => exact isOpen_of_mem_countableBasis s.property

theorem hostOpenEnum_cover (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    ∀ U : Set X,IsOpen U→∃ I : Set ℕ,U=⋃ n∈I,hostOpenEnum X n := by
  intro U hU
  refine ⟨{n | hostOpenEnum X n⊆U},?_⟩
  ext x
  constructor
  · intro hu
    obtain ⟨s,hs,hx,ss⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hu hU
    obtain ⟨n,hn⟩ := (hostOpenEnum_exists X).choose_spec (some ⟨s,hs⟩)
    have eq : hostOpenEnum X n=s := by unfold hostOpenEnum; rw [hn]; rfl
    exact mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨by simpa only [mem_ofPred_eq,eq] using ss,eq.symm ▸ hx⟩⟩
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.1 h
    obtain ⟨hsub,hx⟩ := mem_iUnion.1 hn
    exact hsub hx

/-- One ambient countable-rank stage admits all lower ranks. This
lets different basic operations and output bits use their own code
without imposing any uniform low-rank condition on the guest. -/
def hostBorelBankRead {X : Type u} (base : ℕ→Set X) (a : HostBorelStage)
    (p : ℕ×FairTape) (x : X) : Prop :=
  ∃ b : Iio a.val,hostStageEnum a p.1=some b ∧
    hostBorelCode base ⟨b.val,(show b.val < a.val from b.property).trans (show a.val < ω₁ from a.property)⟩ p.2 x

theorem hostBorelBankRead_measurable {X : Type u} [MeasurableSpace X]
    (base : ℕ→Set X) (mB : ∀ n,MeasurableSet (base n)) (a : HostBorelStage) :
    Measurable (fun p : (ℕ×FairTape)×X=> hostBorelBankRead base a p.1 p.2) := by
  let _ : Countable (Iio a.val) := (Cardinal.countable_Iio_of_lt_omega_one a.property).to_subtype
  exact Measurable.exists fun b=>
    (((measurable_of_countable (fun i : ℕ=>hostStageEnum a i=some b)).comp measurable_fst.fst).and
      (measurableSet_setOfPred.1 ((hostBorelCode_measurable base mB
        ⟨b.val,(show b.val < a.val from b.property).trans (show a.val < ω₁ from a.property)⟩).preimage
          (measurable_fst.snd.prodMk measurable_snd))))

theorem hostBorelBankRead_recovers {X : Type u} (base : ℕ→Set X) {a b : HostBorelStage}
    (h : b.val < a.val) (p : FairTape) :
    ∃ i,{x | hostBorelBankRead base a (i,p) x}=hostBorelSection base b p := by
  let c : Iio a.val := ⟨b.val,h⟩
  obtain ⟨i,hi⟩ := hostStageEnum_surjective a (some c)
  refine ⟨i,?_⟩
  ext x
  constructor
  · rintro ⟨q,hq,xq⟩
    have eq := Option.some.inj (hq.symm.trans hi)
    subst q
    exact xq
  · intro hx
    exact ⟨c,hi,hx⟩

abbrev HostAlgebraBankCode (S : Type w) :=
  (ℕ×FairTape) × (FairTape × (S→ℕ→ℕ×FairTape))

section Operations
variable {S : Type w} [Countable S] (arity : S→ℕ)

def hostBankDomain (a : HostBorelStage) (p : HostAlgebraBankCode S) : Set FairTape :=
  {x | hostBorelBankRead (hostOpenEnum FairTape) a p.1 x}

def hostBankOperation (a : HostBorelStage) (p : HostAlgebraBankCode S)
    (s : S) (x : Fin (arity s)→FairTape) : FairTape :=
  fun i=>decide (hostBorelBankRead (hostOpenEnum (Fin (arity s)→FairTape)) a (p.2.2 s i) x)

omit [Countable S] in
theorem hostBankDomain_joint (a : HostBorelStage) :
    MeasurableSet {p : HostAlgebraBankCode S×FairTape | p.2∈hostBankDomain a p.1} :=
  ((hostBorelBankRead_measurable (hostOpenEnum FairTape)
    (fun n=>(hostOpenEnum_isOpen FairTape n).measurableSet) a).comp
    (measurable_fst.fst.prodMk measurable_snd)).setOf

omit [Countable S] in
theorem hostBankOperation_joint (a : HostBorelStage) (s : S) :
    Measurable (fun p : HostAlgebraBankCode S×(Fin (arity s)→FairTape)=>hostBankOperation arity a p.1 s p.2) := by
  apply measurable_pi_iff.2
  intro i
  have h : Measurable (fun p : HostAlgebraBankCode S×(Fin (arity s)→FairTape)=>p.1.2.2 s i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply s).comp measurable_fst.snd.snd)
  let u (p : HostAlgebraBankCode S×(Fin (arity s)→FairTape)) :=
    hostBorelBankRead (hostOpenEnum (Fin (arity s)→FairTape)) a (p.1.2.2 s i) p.2
  have mu : Measurable u := (hostBorelBankRead_measurable (hostOpenEnum (Fin (arity s)→FairTape))
    (fun n=>(hostOpenEnum_isOpen _ n).measurableSet) a).comp (h.prodMk measurable_snd)
  have mt : Measurable (fun p=>if u p then true else false) :=
    measurable_const.ite mu.setOf measurable_const
  convert mt using 1
  funext p
  change decide (u p)=_
  by_cases hh : u p <;> simp [hh]

set_option maxHeartbeats 1650000 in
theorem hostAlgebraBank_covers (D : Set FairTape) (mD : MeasurableSet D) (zero : FairTape)
    (ops : ∀ s,(Fin (arity s)→FairTape)→FairTape) (mops : ∀ s,Measurable (ops s)) :
    ∃ (a : HostBorelStage) (p : HostAlgebraBankCode S),
      hostBankDomain a p=D ∧ p.2.1=zero ∧ ∀ s,hostBankOperation arity a p s=ops s := by
  obtain ⟨a₀,p₀,h₀⟩ := hostBorelSections_cover_Borel _ (hostOpenEnum_cover FairTape) D mD
  have bit (s : S) (i : ℕ) :
      ∃ (a : HostBorelStage) (p : FairTape),hostBorelSection (hostOpenEnum (Fin (arity s)→FairTape)) a p =
        {x | ops s x i=true} :=
    hostBorelSections_cover_Borel _ (hostOpenEnum_cover _) _
      (((measurable_pi_apply i).comp (mops s)).eq_const true).setOf
  choose a p hp using bit
  let r : Unit ⊕ (S×ℕ)→HostBorelStage := Sum.elim (fun _=>a₀) (fun i=>a i.1 i.2)
  let stage : HostBorelStage := ⟨⨆ j,(hostBorelNext (r j)).val,
    Ordinal.iSup_lt_omega_one (fun j=>(hostBorelNext (r j)).property)⟩
  have lt (j : Unit⊕(S×ℕ)) : (r j).val < stage.val :=
    (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun j=>(hostBorelNext (r j)).val) j)
  obtain ⟨j₀,hj₀⟩ := hostBorelBankRead_recovers (hostOpenEnum FairTape) (lt (.inl ())) p₀
  have recover (s : S) (i : ℕ) := hostBorelBankRead_recovers (hostOpenEnum (Fin (arity s)→FairTape))
    (lt (.inr (s,i))) (p s i)
  choose j hj using recover
  refine ⟨stage,((j₀,p₀),zero,fun s i=>(j s i,p s i)),hj₀.trans h₀,rfl,?_⟩
  intro s
  funext x i
  have read (y : Fin (arity s)→FairTape) :
      hostBorelBankRead (hostOpenEnum (Fin (arity s)→FairTape)) stage (j s i,p s i) y ↔ ops s y i=true :=
    Set.ext_iff.1 ((hj s i).trans (hp s i)) y
  change decide (hostBorelBankRead _ stage (j s i,p s i) x)=ops s x i
  rw [read]
  cases ops s x i <;> simp

end Operations

#print axioms hostBankDomain_joint
#print axioms hostBankOperation_joint
#print axioms hostAlgebraBank_covers

end
end InvariantsUniversality.MarkedTable
