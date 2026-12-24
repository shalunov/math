import IUPrintedBorelAlgebraBankStock
import IUPrintedBorelHornTermsStock
import IUPrintedCoanalyticBorelCutsStock

open Set Function MeasureTheory TopologicalSpace MeasurableSpace
open scoped Classical Topology
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe w

section Validity

local instance hostBankTopo (S : Type w) [Countable S] : TopologicalSpace (HostAlgebraBankCode S) :=
  (upgradeStandardBorel (HostAlgebraBankCode S)).toTopologicalSpace

local instance hostBankPolish (S : Type w) [Countable S] : PolishSpace (HostAlgebraBankCode S) :=
  (upgradeStandardBorel (HostAlgebraBankCode S)).toPolishSpace

local instance hostBankBorel (S : Type w) [Countable S] : BorelSpace (HostAlgebraBankCode S) :=
  (upgradeStandardBorel (HostAlgebraBankCode S)).toBorelSpace

variable {S : Type w} [Countable S] (arity : S→ℕ) (T : HostHornTheory arity) (a : HostBorelStage)

def hostBorelBankValid (p : HostAlgebraBankCode S) : Prop :=
  p.2.1∈hostBankDomain a p ∧
  (∀ s x,(∀ i,x i∈hostBankDomain a p)→hostBankOperation arity a p s x∈hostBankDomain a p) ∧
  (∀ s,hostBankOperation arity a p s (fun _=>p.2.1)=p.2.1) ∧
  ∀ (c : T) (x : Fin c.val.1→FairTape),(∀ i,x i∈hostBankDomain a p)→
    c.val.2.Holds (hostBankOperation arity a p) x

private theorem hostAnalytic_union {Y : Type*} [TopologicalSpace Y] {U V : Set Y}
    (hU : AnalyticSet U) (hV : AnalyticSet V) : AnalyticSet (U∪V) := by
  have eq : U∪V=⋃ b : Bool,if b then U else V := by
    ext y
    simp only [mem_union,mem_iUnion]
    constructor
    · rintro (h|h)
      · exact ⟨true,by simpa using h⟩
      · exact ⟨false,by simpa using h⟩
    · rintro ⟨b,h⟩
      cases b
      · exact Or.inr (by simpa using h)
      · exact Or.inl (by simpa using h)
  rw [eq]
  apply AnalyticSet.iUnion
  intro b
  cases b
  · simpa using hV
  · simpa using hU

set_option maxHeartbeats 1800000 in
theorem hostBorelBankInvalid_analytic :
    AnalyticSet {p | ¬hostBorelBankValid arity T a p} := by
  let P := HostAlgebraBankCode S
  let _ : TopologicalSpace P := hostBankTopo S
  let _ : PolishSpace P := hostBankPolish S
  let _ : BorelSpace P := hostBankBorel S
  let none : Set P := {p | p.2.1∉hostBankDomain a p}
  let closedFail (s : S) : Set P := {p | ∃ x : Fin (arity s)→FairTape,
    (∀ i,x i∈hostBankDomain a p) ∧ hostBankOperation arity a p s x∉hostBankDomain a p}
  let anchorFail (s : S) : Set P := {p | hostBankOperation arity a p s (fun _=>p.2.1)≠p.2.1}
  let lawFail (c : T) : Set P := {p | ∃ x : Fin c.val.1→FairTape,
    (∀ i,x i∈hostBankDomain a p) ∧ ¬c.val.2.Holds (hostBankOperation arity a p) x}
  have mNone : MeasurableSet none := ((hostBankDomain_joint (S:=S) a).preimage
    (measurable_id.prodMk measurable_snd.fst)).compl
  have dom (n : ℕ) (i : Fin n) :
      Measurable (fun p : P×(Fin n→FairTape)=>p.2 i∈hostBankDomain a p.1) :=
    measurableSet_setOfPred.1 ((hostBankDomain_joint (S:=S) a).preimage
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have out (s : S) :
      Measurable (fun p : P×(Fin (arity s)→FairTape)=>
        hostBankOperation arity a p.1 s p.2∈hostBankDomain a p.1) :=
    measurableSet_setOfPred.1 ((hostBankDomain_joint (S:=S) a).preimage
      (measurable_fst.prodMk (hostBankOperation_joint arity a s)))
  have aClosed (s : S) : AnalyticSet (closedFail s) := by
    let X := Fin (arity s)→FairTape
    let _ : PolishSpace X := PolishSpace.mk
    let Q : Set (P×X) := {p | (∀ i,p.2 i∈hostBankDomain a p.1) ∧
      hostBankOperation arity a p.1 s p.2∉hostBankDomain a p.1}
    have mQ : MeasurableSet Q := ((Measurable.forall (dom (arity s))).and (out s).not).setOf
    have eq : closedFail s=Prod.fst '' Q := by
      ext p
      exact ⟨fun ⟨x,h⟩=>⟨(p,x),h,rfl⟩,by rintro ⟨⟨_,x⟩,h,rfl⟩; exact ⟨x,h⟩⟩
    rw [eq]
    exact mQ.analyticSet.image_of_continuous continuous_fst
  have mAnchor (s : S) : MeasurableSet (anchorFail s) := by
    have m : Measurable (fun p : P=>hostBankOperation arity a p s (fun _=>p.2.1)) :=
      (hostBankOperation_joint arity a s).comp (measurable_id.prodMk (measurable_pi_iff.2 fun _=>
        measurable_snd.fst))
    exact (m.eq measurable_snd.fst).not.setOf
  let _ (n : ℕ) : Countable (HostHornClause arity n) := hostHornClause_countable arity n
  have aLaw (c : T) : AnalyticSet (lawFail c) := by
    let X := Fin c.val.1→FairTape
    let _ : PolishSpace X := PolishSpace.mk
    let Q : Set (P×X) := {p | (∀ i,p.2 i∈hostBankDomain a p.1) ∧
      ¬c.val.2.Holds (hostBankOperation arity a p.1) p.2}
    have mh := hostHornHolds_joint_measurable
      (fun s (p : P×X)=>hostBankOperation arity a p.1 s)
      (fun s=>(hostBankOperation_joint arity a s).comp (measurable_fst.fst.prodMk measurable_snd))
      c.val.2 Prod.snd (fun i=>(measurable_pi_apply i).comp measurable_snd)
    have mQ : MeasurableSet Q := ((Measurable.forall (dom c.val.1)).and mh.not).setOf
    have eq : lawFail c=Prod.fst '' Q := by
      ext p
      exact ⟨fun ⟨x,h⟩=>⟨(p,x),h,rfl⟩,by rintro ⟨⟨_,x⟩,h,rfl⟩; exact ⟨x,h⟩⟩
    rw [eq]
    exact mQ.analyticSet.image_of_continuous continuous_fst
  have eq : {p | ¬hostBorelBankValid arity T a p} =
      none ∪ ((⋃ s,closedFail s) ∪ ((⋃ s,anchorFail s) ∪ ⋃ c,lawFail c)) := by
    ext p
    have h₁ : (¬∀ s x,(∀ i,x i∈hostBankDomain a p)→hostBankOperation arity a p s x∈hostBankDomain a p)
        ↔ ∃ s,p∈closedFail s := by
      simp only [closedFail,not_forall]
      exact ⟨fun ⟨s,x,hx,hy⟩=>⟨s,x,hx,hy⟩,fun ⟨s,x,hx,hy⟩=>⟨s,x,hx,hy⟩⟩
    have h₂ : (¬∀ s,hostBankOperation arity a p s (fun _=>p.2.1)=p.2.1) ↔ ∃ s,p∈anchorFail s :=
      not_forall
    have h₃ : (¬∀ (c : T) (x : Fin c.val.1→FairTape),(∀ i,x i∈hostBankDomain a p)→
        c.val.2.Holds (hostBankOperation arity a p) x) ↔ ∃ c,p∈lawFail c := by
      simp only [lawFail,not_forall]
      exact ⟨fun ⟨s,x,hx,hy⟩=>⟨s,x,hx,hy⟩,fun ⟨s,x,hx,hy⟩=>⟨s,x,hx,hy⟩⟩
    simp only [hostBorelBankValid,Set.mem_ofPred_eq,Set.mem_union,Set.mem_iUnion]
    rw [not_and_or,not_and_or,not_and_or,h₁,h₂,h₃]
    rfl
  rw [eq]
  exact hostAnalytic_union mNone.analyticSet (hostAnalytic_union (AnalyticSet.iUnion aClosed)
    (hostAnalytic_union (MeasurableSet.iUnion mAnchor).analyticSet (AnalyticSet.iUnion aLaw)))

theorem hostBorelBankValid_strata :
    ∃ B : HostBorelStage→Set (HostAlgebraBankCode S), (∀ b,MeasurableSet (B b)) ∧
      {p | hostBorelBankValid arity T a p}=⋃ b,B b := by
  apply hostCoanalytic_borel_exhaustion
  have eq : {p | hostBorelBankValid arity T a p}ᶜ={p | ¬hostBorelBankValid arity T a p} := rfl
  rw [eq]
  exact hostBorelBankInvalid_analytic arity T a

end Validity

#print axioms hostBorelBankInvalid_analytic
#print axioms hostBorelBankValid_strata

end
end InvariantsUniversality.MarkedTable
