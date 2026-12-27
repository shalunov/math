import IU13BTCertificate

/-! At the original one-step interface. Only paths whose whole sequence
code is in the supplied ground are excluded by the old-tape safety test. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}
variable {a : Assignment} {e : Enum} {v : ℕ → Second} {T : Z} {k : ℕ} {s : Stem}
variable {g : Ground} {Y : Z}

theorem old_path_exact (l : Inputs g a e v) (sep : Separates g.M) (rep : Replaces g.M)
    (tr : Tree a e v T) (eq : range (sndCode ∘ v) = Y) :
    OldPath g.M T ↔ ¬ Safe g.M a Y :=
  (old_path_iff sep rep tr).trans (old_exact l sep rep tr eq)

theorem search_tree (A : Assigned g.P) (sep : Separates g.M) (rep : Replaces g.M)
    (ha : graph a ∈ g.P.carrier) (hv : tape (serial v) ∈ g.M)
    (eq : range (sndCode ∘ v) = Y) (cov : Covers a Y) :
    seqCode (sndCode ∘ v) ∈ g.M ∧
      ∃ e, Lists e a ∧ graphSeq e ∈ g.M ∧ ∃ T ∈ g.M, Tree a e v T ∧
        spell [] ∈ T ∧ (∀ l, spell l ∈ T → ∀ n, spell (l.take n) ∈ T) ∧
        (OldPath g.M T ↔ ¬ Safe g.M a Y) := by
  have V := read_clauses (P := g.P) g.B sep
  have hc := (Arith.sets A g.B g.U V sep rep (finite_clause (P := g.P) g.B sep)
    (collect_clause (P := g.P) g.B sep) (compare_clause (P := g.P) g.B sep)).1
  have cv (i) : Dom a (v i) := cov (v i)
    (eq ▸ (mem_range.mpr ⟨i,rfl⟩ : sndCode (v i) ∈ range (sndCode ∘ v)))
  have mv := entries_mem g sep rep hc (a := a) ha cv hv
  obtain ⟨ma,enum,_⟩ := (A.carrier _).mp ha
  obtain ⟨e,en,me⟩ := listed enum
  have l : Inputs g a e v := ⟨ma,me,mv,en,cv⟩
  obtain ⟨T,m,tr⟩ := tree_mem l sep rep
  exact ⟨mv,e,en,me,T,m,tr,(tr _).mpr (.inl rfl),prefix_closed tr,
    old_path_exact l sep rep tr eq⟩

theorem stage_search (A : Assigned P) (B : ModelsGround M) (U : SequenceFragment M)
    (sep : Separates M) (rep : Replaces M) {K : Set P.Conditions} {F : C → C}
    (hg : Generic P K) (u : Align P K F) (hy : Y ∈ extension P K)
    (anti : Anti (extension P K) F Y) (pred : Predense (extension P K) F Y) :
    ∃ v a, range (sndCode ∘ v) = Y ∧ tape (serial v) ∈ M ∧
      Carries P K a ∧ Covers a Y ∧ Safe M a Y ∧
      ∃ e, Lists e a ∧ graphSeq e ∈ M ∧ ∃ T ∈ M, Tree a e v T ∧
        (∀ l, spell l ∈ T → ∀ n, spell (l.take n) ∈ T) ∧ ¬ OldPath M T := by
  have V := read_clauses (P := P) B sep
  obtain ⟨hc,ho⟩ := Arith.sets A B U V sep rep (finite_clause (P := P) B sep)
    (collect_clause (P := P) B sep) (compare_clause (P := P) B sep)
  obtain ⟨_,v,eq,_,hv,_,a,ka,cov,safe,_⟩ :=
    maximal hc ho (decision_clauses (P := P) B sep) sep rep hg u hy anti pred
  obtain ⟨_,e,en,me,T,mt,tr,_,cl,h⟩ :=
    search_tree (g := ⟨M,P,B,U⟩) A sep rep (a := a) ka.choose hv eq cov
  exact ⟨v,a,eq,hv,ka,cov,safe,e,en,me,T,mt,tr,cl,fun p => h.mp p safe⟩

end IU13B.Search
