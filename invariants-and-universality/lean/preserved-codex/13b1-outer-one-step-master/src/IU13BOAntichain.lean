import IU13BOAnalytic

/-! The original code predicate and the internal numerical diagram test
the same unrestricted labelled witness, regardless of presentation. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {a : Assignment} {e : Search.Enum} {v : ℕ → Second} {T Y : Z} {k : ℕ} {s : Stem}
variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
    {K : Set P.Conditions} {F : C → C} {D : Z}

theorem presentation_iff {q : ℕ → R} {r : ℕ → C}
    (same : ∀ i, (q i).a = a ∧ (q i).b = v i)
    (read : ∀ i, (q i).Codes (codeEquiv.symm (r i))) :
    r ∈ Predensity.failure ↔ Bad a v := by
  rw [Predensity.failure_iff read (fun i => (same i).1.trans (same 0).1.symm),(same 0).1]
  simp only [fun i => (same i).2]
  rfl

theorem ranked_antichain (A : Assigned P) (B : ModelsGround M) (U : SequenceFragment M)
    (sep : Separates M) (rep : Replaces M) (hg : Generic P K) (u : Align P K F)
    (hy : Y ∈ extension P K) (anti : Anti (extension P K) F Y)
    (pred : Predense (extension P K) F Y) :
    ∃ v a, range (sndCode ∘ v) = Y ∧ tape (serial v) ∈ M ∧
      Carries P K a ∧ Covers a Y ∧ Safe M a Y ∧
      ∃ e, Lists e a ∧ graphSeq e ∈ M ∧ ∃ T ∈ M, Tree a e v T ∧
        ∃ (nodes : ℕ → Z) (D : Z), seqCode nodes ∈ M ∧ range nodes = T ∧
          D ∈ M ∧ Edges T D ∧ tape (link nodes D) ∈ M ∧
          (∃ rank ∈ M, Ranking M T D rank) ∧
          (Bad a v ↔ Ill (link nodes D)) ∧ ¬ Ill (link nodes D) ∧
          ¬ Escape M v a ∧ Wide a Y ∧
          (∃ (q : ℕ → R) (r : ℕ → C), (∀ i, (q i).a = a ∧ (q i).b = v i) ∧
            (∀ i, (q i).Codes (codeEquiv.symm (r i)))) ∧
          ∀ (q : ℕ → R) (r : ℕ → C), (∀ i, (q i).a = a ∧ (q i).b = v i) →
            (∀ i, (q i).Codes (codeEquiv.symm (r i))) → r ∉ Predensity.failure := by
  obtain ⟨v,a,eq,hv,ka,cov,safe,e,en,me,T,mt,tr,_,stop⟩ :=
    stage_search A B U sep rep hg u hy anti pred
  have cv (i) : Dom a (v i) :=
    cov (v i) (eq ▸ (mem_range.mpr ⟨i,rfl⟩ : sndCode (v i) ∈ range (sndCode ∘ v)))
  let g : Ground := ⟨M,P,B,U⟩
  obtain ⟨nodes,D,mn,rangeT,md,edge,mc,bad,ab,rk⟩ :=
    analytic_code (g := g) sep rep mt tr en cv
  have no := fun t => stop (ab.mp t)
  have ok := fun l => no (bad.mp l)
  obtain ⟨q,r,s,w,_⟩ := failure_exact eq cov safe
  exact ⟨v,a,eq,hv,ka,cov,safe,e,en,me,T,mt,tr,nodes,D,mn,rangeT,md,edge,mc,rk stop,
    bad,no,escape_false (g := g) sep rep mt tr en cv stop,(wide_iff eq).mpr ok,
    ⟨q,r,s,w⟩,fun _ _ t h j => ok ((presentation_iff t h).mp j)⟩

end IU13B.Outer
