import IUPrintedFieldcutFinalExactStock

open Set Function MeasurableSpace TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section

/-- A literal initial-segment cylinder in the original fair Cantor tape. -/
def hostTapeCylinder (n : ℕ) (x : FairTape) : Set FairTape := {y | ∀ i : Fin n,y i=x i}

theorem hostTapeCylinder_self (n : ℕ) (x : FairTape) : x∈hostTapeCylinder n x := fun _=>rfl

theorem hostTapeCylinder_open (n : ℕ) (x : FairTape) : IsOpen (hostTapeCylinder n x) := by
  have e : hostTapeCylinder n x=⋂ i : Fin n,{y : FairTape | y i=x i} := by
    ext y
    simp [hostTapeCylinder]
  rw [e]
  exact isOpen_iInter_of_finite (fun i=>
    (isOpen_discrete ({x i} : Set Bool)).preimage (show Continuous (fun y : FairTape=>y i) from continuous_apply _))

theorem hostTapeCylinder_closed (n : ℕ) (x : FairTape) : IsClosed (hostTapeCylinder n x) := by
  have e : hostTapeCylinder n x=⋂ i : Fin n,{y : FairTape | y i=x i} := by
    ext y
    simp [hostTapeCylinder]
  rw [e]
  exact isClosed_iInter (fun i=>
    (isClosed_singleton (x:=x i)).preimage (show Continuous (fun y : FairTape=>y i) from continuous_apply _))

theorem hostTapeCylinder_mono {x : FairTape} {n m : ℕ} (h : n≤m) :
    hostTapeCylinder m x⊆hostTapeCylinder n x := by
  intro y hy i
  exact hy (Fin.castLE h i)

theorem hostTapeCylinder_basis {V : Set FairTape} (hV : IsOpen V) {x : FairTape} (hx : x∈V) :
    ∃ n,hostTapeCylinder n x⊆V := by
  obtain ⟨I,s,ch,hsub⟩ := isOpen_pi_iff.mp hV x hx
  refine ⟨I.sup id+1,fun y hy=>hsub ?_⟩
  intro i hi
  have le : i≤I.sup id := Finset.le_sup (f:=id) hi
  rw [show y i=x i from hy ⟨i,Nat.lt_succ_of_le le⟩]
  exact (ch i hi).2

/-- Algebraic finite coding of one continuous output bit; compactness
supplies a *uniform* finite prefix even though the local lengths vary. -/
theorem hostTape_continuousBit_finitePrefix (f : FairTape→Bool) (hf : Continuous f) :
    ∃ n,∀ x y,y∈hostTapeCylinder n x→f x=f y := by
  have nearby (x : FairTape) : ∃ n,hostTapeCylinder n x⊆f ⁻¹' {f x} :=
    hostTapeCylinder_basis (hf.isOpen_preimage _ (isOpen_discrete _)) rfl
  choose n hn using nearby
  obtain ⟨F,hF⟩ := (isCompact_univ : IsCompact (univ : Set FairTape)).elim_finite_subcover
    (fun x=>hostTapeCylinder (n x) x) (fun x=>hostTapeCylinder_open _ _) (by
      intro x _
      exact mem_iUnion.2 ⟨x,hostTapeCylinder_self _ _⟩)
  refine ⟨F.sup n,?_⟩
  intro x y hxy
  obtain ⟨p,hp⟩ := mem_iUnion.1 (hF (mem_univ x))
  obtain ⟨hpF,hx⟩ := mem_iUnion.1 hp
  have nn : n p≤F.sup n := Finset.le_sup hpF
  have hy : y∈hostTapeCylinder (n p) p := by
    intro i
    exact (hostTapeCylinder_mono nn hxy i).trans (hx i)
  exact (hn p hx).trans (hn p hy).symm

abbrev HostTapeBitCode := Σ n : ℕ, ((Fin n→Bool)→Bool)

def hostTapeBitEval (p : HostTapeBitCode) (x : FairTape) : Bool :=
  p.2 (fun i=>x i)

theorem hostTapeBitEval_continuous (p : HostTapeBitCode) : Continuous (hostTapeBitEval p) := by
  exact (continuous_of_discreteTopology : Continuous p.2).comp (continuous_pi_iff.2
    (fun i : Fin p.1=>continuous_apply i.val))

theorem hostTapeBitEval_covers (f : FairTape→Bool) (hf : Continuous f) :
    ∃ p,hostTapeBitEval p=f := by
  obtain ⟨n,h⟩ := hostTape_continuousBit_finitePrefix f hf
  let ext (d : Fin n→Bool) (i : ℕ) := if h : i<n then d ⟨i,h⟩ else false
  refine ⟨⟨n,fun d=>f (ext d)⟩,funext fun x=>?_⟩
  change f (ext (fun i=>x i))=f x
  exact (h x _ (fun i=>dite_eq_left i.isLt)).symm

theorem hostTapeBitEval_numbered_measurable (e : ℕ→HostTapeBitCode) :
    Measurable (fun p : ℕ×FairTape=>hostTapeBitEval (e p.1) p.2) := by
  intro U hU
  have eq : (fun p : ℕ×FairTape=>hostTapeBitEval (e p.1) p.2) ⁻¹' U =
      ⋃ n, (Prod.fst ⁻¹' {n}) ∩ (fun p : ℕ×FairTape=>hostTapeBitEval (e n) p.2) ⁻¹' U := by
    ext p
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    exact ⟨fun h=>⟨p.1,rfl,h⟩,fun ⟨n,hn,hm⟩=>hn.symm ▸ hm⟩
  rw [eq]
  exact MeasurableSet.iUnion fun n => (measurable_fst (measurableSet_singleton n)).inter
    ((hostTapeBitEval_continuous (e n)).measurable.comp measurable_snd hU)

abbrev HostTapeTestCode := ℕ × ((ℕ→ℕ) × (ℕ→ℕ))

def hostTapeTestEval (e : ℕ→HostTapeBitCode) (t : HostTapeTestCode) (x : FairTape) :
    FairTape × FairTape :=
  (fun i=>hostTapeBitEval (e (t.2.1 i)) x,fun i=>hostTapeBitEval (e (t.2.2 i)) x)

theorem hostTapeTestEval_measurable (e : ℕ→HostTapeBitCode) :
    Measurable (fun p : HostTapeTestCode×FairTape=>hostTapeTestEval e p.1 p.2) := by
  have m₀ (i : ℕ) : Measurable (fun p : HostTapeTestCode×FairTape=>p.1.2.1 i) :=
    (measurable_pi_apply i).comp measurable_fst.snd.fst
  have m₁ (i : ℕ) : Measurable (fun p : HostTapeTestCode×FairTape=>p.1.2.2 i) :=
    (measurable_pi_apply i).comp measurable_fst.snd.snd
  exact (measurable_pi_iff.2 fun i=>(hostTapeBitEval_numbered_measurable e).comp
    ((m₀ i).prodMk measurable_snd)).prodMk
    (measurable_pi_iff.2 fun i=>(hostTapeBitEval_numbered_measurable e).comp
      ((m₁ i).prodMk measurable_snd))

theorem hostTapeTestEval_covers (e : ℕ→HostTapeBitCode) (he : Surjective e)
    (i : ℕ) (f : FairTape→FairTape×FairTape) (hf : Continuous f) :
    ∃ t : HostTapeTestCode,t.1=i ∧ hostTapeTestEval e t=f := by
  have h₀ (n : ℕ) := hostTapeBitEval_covers _ ((continuous_apply n).comp hf.fst)
  have h₁ (n : ℕ) := hostTapeBitEval_covers _ ((continuous_apply n).comp hf.snd)
  choose α hα using h₀
  choose β hβ using h₁
  choose j hj using fun n=>he (α n)
  choose k hk using fun n=>he (β n)
  refine ⟨(i,j,k),rfl,funext fun x=>Prod.ext (funext fun n=>?_) (funext fun n=>?_)⟩
  · exact congrFun ((congrArg hostTapeBitEval (hj n)).trans (hα n)) x
  · exact congrFun ((congrArg hostTapeBitEval (hk n)).trans (hβ n)) x

/-- A countable family of Borel comparisons cannot continuously
receive all Borel sets. This diagonal replaces the use of rank scores
for the zero-error lower arm of 16.2.8. -/
theorem hostTape_comparison_diagonal (R : ℕ→Set (FairTape×FairTape))
    (mR : ∀ i,MeasurableSet (R i)) :
    ∃ A : Set FairTape,MeasurableSet A ∧
      ∀ i (f : FairTape→FairTape×FairTape),Continuous f→A≠f ⁻¹' R i := by
  obtain ⟨e,he⟩ := exists_surjective_nat HostTapeBitCode
  obtain ⟨encode,me,ie⟩ := measurable_injection_nat_bool_of_countablySeparated HostTapeTestCode
  let B := me.measurableEmbedding ie
  let decode := B.invFun
  have md : Measurable decode := B.measurable_invFun
  have ds : Surjective decode := B.leftInverse_invFun.surjective
  let q (x : FairTape) := hostTapeTestEval e (decode x) x
  have mq : Measurable q := (hostTapeTestEval_measurable e).comp (md.prodMk measurable_id)
  let A := {x | q x∉R (decode x).1}
  refine ⟨A,?_,?_⟩
  · have eq : A=⋃ i : ℕ, ((fun x=>(decode x).1) ⁻¹' {i}) ∩ (q ⁻¹' (R i)ᶜ) := by
      ext x
      simp only [A,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff,mem_compl_iff]
      exact ⟨fun h=>⟨_,rfl,h⟩,fun ⟨i,hi,h⟩=>hi.symm ▸ h⟩
    rw [eq]
    exact MeasurableSet.iUnion fun i => (md.fst (measurableSet_singleton i)).inter (mq (mR i).compl)
  · intro i f hf eq
    obtain ⟨t,hi,ht⟩ := hostTapeTestEval_covers e he i f hf
    obtain ⟨x,hx⟩ := ds t
    have h := Set.ext_iff.mp eq x
    change (hostTapeTestEval e (decode x) x∉R (decode x).1) ↔ f x∈R i at h
    rw [hx,hi,ht] at h
    exact (Classical.em (f x∈R i)).elim (fun hp=>h.mpr hp hp) (fun hn=>hn (h.mp hn))

#print axioms hostTape_continuousBit_finitePrefix
#print axioms hostTapeTestEval_covers
#print axioms hostTape_comparison_diagonal

end
end InvariantsUniversality.MarkedTable
