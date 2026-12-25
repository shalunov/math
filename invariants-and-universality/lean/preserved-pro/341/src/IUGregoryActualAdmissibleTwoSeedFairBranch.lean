import IUGregoryActualAdmissibleRawLogicalAgenda
import IUGregoryActualAdmissibleTwoSeedRuleMatrix

open Set Function
open scoped Classical
universe seedD

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

abbrev ActualSeedRow {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank}
    {n : ℕ} {Γ : Set (Formula n)} (A : ActualOriginalAdmittedTheory.{seedD} (E:=E) nums B n Γ) :=
  {r : ℕ×ℕ×ℕ // A.q.realize (rawMem E) ![A.param,nums n,r.1,r.2.1,r.2.2]}

/-- The schedule asks for every literally admitted seed row, keeping
the two bounded input witnesses and the exact tuple. It never
postulates an ambient set collecting the entire seed theory. -/
noncomputable def actualSeedRequest
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n : ℕ} {Γ : Set (Formula n)}
    {A : ActualOriginalAdmittedTheory.{seedD} (E:=E) nums B n Γ}
    (names : Fin n→ℕ) (r : ActualSeedRow A) : FrontierRule SignedRawSite :=
  ⟨∅,{rawSiteSign true r.val.1 names}⟩

theorem actual_two_seed_fair_branch
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n m : ℕ}
    {Γ : Set (Formula n)} {T : Set (Formula m)}
    (A : ActualOriginalAdmittedTheory.{seedD} (E:=E) nums B n Γ)
    (P : ActualOriginalAdmittedTheory.{seedD} (E:=E) nums B m T)
    (base : Fin n→ℕ) (target : Fin m→ℕ)
    [DecidableEq SignedRawSite] (closes : Finset SignedRawSite→Prop)
    (mono : Monotone closes)
    (logic : ∀ j : RawLogicalAgenda E nums,(rawLogicalRequest j).RespectsClosure closes)
    (baseRules : ∀ r : ActualSeedRow A,(actualSeedRequest base r).RespectsClosure closes)
    (targetRules : ∀ r : ActualSeedRow P,(actualSeedRequest target r).RespectsClosure closes)
    (clash : ∀ {k p} (t : Fin k→ℕ) s,
      rawSiteSign true p t∈s→ rawSiteSign false p t∈s→closes s)
    (start : Finset SignedRawSite) (openStart : ¬closes start) :
    ∃ S : Set SignedRawSite,(↑start : Set SignedRawSite) ⊆ S ∧ RawSignedBranchLogic E nums S ∧
      (∀ s : Finset SignedRawSite,(↑s : Set SignedRawSite) ⊆ S→¬closes s) ∧
      (∀ r : ActualSeedRow A,HasRawSign S true r.val.1 base) ∧
      ∀ r : ActualSeedRow P,HasRawSign S true r.val.1 target := by
  let J := RawLogicalAgenda E nums ⊕ (ActualSeedRow A ⊕ ActualSeedRow P)
  let _ : Nonempty J := ⟨.inl (.inl ⟨0,0,Fin.elim0⟩)⟩
  let _ : Countable J := inferInstanceAs (Countable (RawLogicalAgenda E nums ⊕ (ActualSeedRow A ⊕ ActualSeedRow P)))
  let request : J→FrontierRule SignedRawSite
    | .inl j => rawLogicalRequest j
    | .inr (.inl r) => actualSeedRequest base r
    | .inr (.inr r) => actualSeedRequest target r
  have good (j : J) : (request j).RespectsClosure closes := by
    rcases j with j|(a|b)
    · exact logic j
    · exact baseRules a
    · exact targetRules b
  obtain ⟨S,kept,opened,done⟩ :=
    FrontierRule.exists_closed_branch_from_open_frontier mono request good start openStart
  have noClash {k p : ℕ} (t : Fin k→ℕ) (hp : rawSiteSign true p t∈S)
      (hn : rawSiteSign false p t∈S) : False := by
    let s : Finset SignedRawSite := {rawSiteSign true p t,rawSiteSign false p t}
    have hs : (↑s : Set SignedRawSite) ⊆ S := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|old
      · exact hp
      · have eq : w=rawSiteSign false p t := Finset.mem_singleton.mp old
        exact eq.symm ▸ hn
    exact opened s hs (clash (p:=p) t s (by simp [s]) (by simp [s]))
  refine ⟨S,kept,RawSignedBranchLogic.of_logical_requests S noClash
    (fun j h=>done (.inl j) h),opened,?_,?_⟩
  · intro r
    obtain ⟨row,eq,hr⟩ := done (.inr (.inl r)) (by simp [request,actualSeedRequest])
    have e : row=rawSiteSign true r.val.1 base := eq
    exact Eq.mp (congrArg (fun z => z ∈ S) e) hr
  · intro r
    obtain ⟨row,eq,hr⟩ := done (.inr (.inr r)) (by simp [request,actualSeedRequest])
    have e : row=rawSiteSign true r.val.1 target := eq
    exact Eq.mp (congrArg (fun z => z ∈ S) e) hr

/-- Externally read all actual positive input rows back into the
original admitted theory, *on the quotient of the one branch*. -/
theorem RawHenkinNamedDiagram.realizes_admitted_seed
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n : ℕ}
    (O : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (H : RawHenkinNamedDiagram E nums)
    {Γ : Set (Formula n)} (A : ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ) (t : Fin n→ℕ)
    (rows : ∀ r : ActualSeedRow A,H.yes n r.val.1 t) :
    theoryRealizes Γ H.tape (H.name ∘ t) := by
  let raw := addressEqualityTape nums H.tape
  have id : ∀ u : Fin 2→H.Carrier,raw 2 (nums 0) u↔u 0=u 1 :=
    fun u=>addressEqualityTape_at nums O.nat_injective H.tape 0 u
  have original : originalAddressTape nums raw=H.tape := by
    funext k l u
    exact propext (addressEqualityTape_at nums O.nat_injective H.tape (l+1) u)
  have exactSeed := A.semantic H.Carrier raw id (H.name ∘ t)
  rw [original] at exactSeed
  apply exactSeed.mpr
  intro p y z checked
  obtain ⟨typed,mark⟩ := A.typedMarked p y z checked
  have read := B.originalMarkedParserRow_true_iff wf O parser tags hn hb hnb typed mark raw id (H.name ∘ t)
  rw [original] at read
  exact read.mpr ((H.marked_root_true_iff O B wf parser typed mark t).mpr (rows ⟨⟨p,y,z⟩,checked⟩))

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_two_seed_fair_branch
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.RawHenkinNamedDiagram.realizes_admitted_seed
