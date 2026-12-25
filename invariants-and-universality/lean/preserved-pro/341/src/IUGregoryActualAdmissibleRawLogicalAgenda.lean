import IUGregoryActualAdmissibleRawBranchModel
import IUGregoryActualAdmissibleFiniteFrontierFairBranch
import Mathlib.Basic.Countable.Basic

open Set
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

abbrev RawUnaryJobData := Σ n : ℕ,ℕ × ℕ × (Fin n→ℕ)
abbrev RawTripleJobData := Σ n : ℕ,ℕ × ℕ × ℕ × (Fin n→ℕ)

abbrev RawUnaryJob (E : ℕ→ℕ→Bool) (tag : ℕ) :=
  {r : RawUnaryJobData // ModelsSetPair (rawMem E) r.2.1 tag r.2.2.1}

abbrev RawAllChildJob (E : ℕ→ℕ→Bool) (tag : ℕ) :=
  {r : RawTripleJobData // ModelsSetPair (rawMem E) r.2.1 tag r.2.2.1 ∧ rawMem E r.2.2.2.1 r.2.2.1}

abbrev RawExistsInstanceJob (E : ℕ→ℕ→Bool) (tag : ℕ) :=
  {r : RawTripleJobData // ModelsSetPair (rawMem E) r.2.1 tag r.2.2.1}

/-- A single genuinely countable typed schedule. Pairing and actual
child membership are in the job subtype, so no untethered invalid
job needs an artificial alternative. -/
abbrev RawLogicalAgenda (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) :=
  NamedRawSite ⊕ ((Bool × RawUnaryJob E (nums 1)) ⊕
    (RawAllChildJob E (nums 3) ⊕ (RawUnaryJob E (nums 3) ⊕
    (RawUnaryJob E (nums 2) ⊕ RawExistsInstanceJob E (nums 2)))))

def rawSiteSign (sign : Bool) {n : ℕ} (root : ℕ) (t : Fin n→ℕ) : SignedRawSite :=
  (sign,⟨n,root,t⟩)

noncomputable def rawLogicalRequest {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} :
    RawLogicalAgenda E nums → FrontierRule SignedRawSite
  | .inl s => ⟨∅,{r | r=(true,s) ∨ r=(false,s)}⟩
  | .inr (.inl (b,⟨⟨_,p,q,t⟩,_⟩)) =>
    ⟨{rawSiteSign b p t},{rawSiteSign (!b) q t}⟩
  | .inr (.inr (.inl ⟨⟨_,p,_,c,t⟩,_⟩)) =>
    ⟨{rawSiteSign true p t},{rawSiteSign true c t}⟩
  | .inr (.inr (.inr (.inl ⟨⟨_,p,body,t⟩,_⟩))) =>
    ⟨{rawSiteSign false p t},{r | ∃ c,rawMem E c body ∧ r=rawSiteSign false c t}⟩
  | .inr (.inr (.inr (.inr (.inl ⟨⟨_,p,c,t⟩,_⟩)))) =>
    ⟨{rawSiteSign true p t},{r | ∃ a,r=rawSiteSign true c (Fin.snoc t a)}⟩
  | .inr (.inr (.inr (.inr (.inr ⟨⟨_,p,c,a,t⟩,_⟩)))) =>
    ⟨{rawSiteSign false p t},{rawSiteSign false c (Fin.snoc t a)}⟩

/-- Scheduled closure for the literal logical rules produces all
Henkin witnesses in one branch. The caller verifies preservation of
non-refutation by actual proof grafting; this construction does not
treat every finite satisfying assignment as a genuine model. -/
theorem RawSignedBranchLogic.of_logical_requests
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (S : Set SignedRawSite)
    (noClash : ∀ {n root} (t : Fin n→ℕ),
      rawSiteSign true root t∈S → rawSiteSign false root t∈S → False)
    (done : ∀ job : RawLogicalAgenda E nums,
      (↑(rawLogicalRequest job).premises : Set SignedRawSite) ⊆ S →
      ∃ r∈(rawLogicalRequest job).alternatives,r∈S) :
    RawSignedBranchLogic E nums S := by
  classical
  have eligible (r : SignedRawSite) (hr : r∈S) :
      (↑({r} : Finset SignedRawSite) : Set SignedRawSite) ⊆ S := by
    intro p h
    have eq : p=r := Finset.mem_singleton.mp h
    exact eq.symm ▸ hr
  refine ⟨fun t ht hf=>noClash t ht hf,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n p t
    let j : RawLogicalAgenda E nums := .inl ⟨n,p,t⟩
    obtain ⟨r,hR,hr⟩ := done j (by simp [j,rawLogicalRequest])
    change (r=(true,⟨n,p,t⟩) ∨ r=(false,⟨n,p,t⟩)) at hR
    exact hR.elim (fun h=>Or.inl (Eq.mp (congrArg (fun z => z ∈ S) h) hr)) (fun h=>Or.inr (Eq.mp (congrArg (fun z => z ∈ S) h) hr))
  · intro n p q t h hp
    let j : RawLogicalAgenda E nums := .inr (.inl (true,⟨⟨n,p,q,t⟩,h⟩))
    obtain ⟨r,eq,hr⟩ := done j (eligible _ hp)
    have e : r=rawSiteSign false q t := eq
    exact Eq.mp (congrArg (fun z => z ∈ S) e) hr
  · intro n p q t h hp
    let j : RawLogicalAgenda E nums := .inr (.inl (false,⟨⟨n,p,q,t⟩,h⟩))
    obtain ⟨r,eq,hr⟩ := done j (eligible _ hp)
    have e : r=rawSiteSign true q t := eq
    exact Eq.mp (congrArg (fun z => z ∈ S) e) hr
  · intro n p b t h hp c hc
    let j : RawLogicalAgenda E nums := .inr (.inr (.inl ⟨⟨n,p,b,c,t⟩,h,hc⟩))
    obtain ⟨r,eq,hr⟩ := done j (eligible _ hp)
    have e : r=rawSiteSign true c t := eq
    exact Eq.mp (congrArg (fun z => z ∈ S) e) hr
  · intro n p b t h hp
    let j : RawLogicalAgenda E nums := .inr (.inr (.inr (.inl ⟨⟨n,p,b,t⟩,h⟩)))
    obtain ⟨r,ev,hr⟩ := done j (eligible _ hp)
    change ∃ c,rawMem E c b∧r=rawSiteSign false c t at ev
    obtain ⟨c,hc,eq⟩ := ev
    exact ⟨c,hc,Eq.mp (congrArg (fun z => z ∈ S) eq) hr⟩
  · intro n p c t h hp
    let j : RawLogicalAgenda E nums := .inr (.inr (.inr (.inr (.inl ⟨⟨n,p,c,t⟩,h⟩))))
    obtain ⟨r,ev,hr⟩ := done j (eligible _ hp)
    change ∃ a,r=rawSiteSign true c (Fin.snoc t a) at ev
    obtain ⟨a,eq⟩ := ev
    exact ⟨a,Eq.mp (congrArg (fun z => z ∈ S) eq) hr⟩
  · intro n p c t h hp a
    let j : RawLogicalAgenda E nums := .inr (.inr (.inr (.inr (.inr ⟨⟨n,p,c,a,t⟩,h⟩))))
    obtain ⟨r,eq,hr⟩ := done j (eligible _ hp)
    have e : r=rawSiteSign false c (Fin.snoc t a) := eq
    exact Eq.mp (congrArg (fun z => z ∈ S) e) hr

theorem actual_logical_agenda_open_branch
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    [DecidableEq SignedRawSite] (closes : Finset SignedRawSite→Prop)
    (mono : Monotone closes)
    (hRule : ∀ j : RawLogicalAgenda E nums,(rawLogicalRequest j).RespectsClosure closes)
    (clash : ∀ {n p} (t : Fin n→ℕ) s,
      rawSiteSign true p t∈s→ rawSiteSign false p t∈s→closes s)
    (seed : Finset SignedRawSite) (hSeed : ¬closes seed) :
    ∃ S : Set SignedRawSite,(↑seed : Set SignedRawSite) ⊆ S ∧ RawSignedBranchLogic E nums S ∧
      ∀ s : Finset SignedRawSite,(↑s : Set SignedRawSite) ⊆ S→¬closes s := by
  let _ : Nonempty (RawLogicalAgenda E nums) := ⟨.inl ⟨0,0,Fin.elim0⟩⟩
  let _ : Countable (RawLogicalAgenda E nums) := inferInstanceAs (Countable (RawLogicalAgenda E nums))
  obtain ⟨S,seedSub,opened,done⟩ :=
    FrontierRule.exists_closed_branch_from_open_frontier mono rawLogicalRequest hRule seed hSeed
  refine ⟨S,seedSub,RawSignedBranchLogic.of_logical_requests S ?_ done,opened⟩
  intro n p t hp hn
  let s : Finset SignedRawSite := {rawSiteSign true p t,rawSiteSign false p t}
  have hSub : (↑s : Set SignedRawSite) ⊆ S := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h'
    · exact hp
    · have eq : q=rawSiteSign false p t := Finset.mem_singleton.mp h'
      exact eq.symm ▸ hn
  exact opened s hSub (clash (p:=p) t s (by simp [s]) (by simp [s]))

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_logical_agenda_open_branch
