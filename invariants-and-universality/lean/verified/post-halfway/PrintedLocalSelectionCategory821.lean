import PrintedLocalSelectionCategoryGeometry821

open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.LocalSelection
noncomputable section

instance : Countable NonemptyWord := inferInstanceAs (Countable {w : Word // 0<w.length})

def enumerateNonemptyWord (n : ℕ) : NonemptyWord :=
  letI : Encodable NonemptyWord := Encodable.ofCountable _
  (Encodable.decode (α:=NonemptyWord) n).getD oneFalseBlock

theorem enumerateNonemptyWord_surj : Surjective enumerateNonemptyWord := by
  let _ : Encodable NonemptyWord := Encodable.ofCountable _
  exact fun v=>⟨Encodable.encode v,by simp [enumerateNonemptyWord]⟩

def CategoryPrefixSystem.index {σ J : Type*} (C : CategoryPrefixSystem σ J) (x : Tape) (s : σ) (j : J) : ℕ :=
  firstIndex (fun y i=>y∈rawCylinder (C.word (C.next s j i))) x

theorem CategoryPrefixSystem.index_measurable {σ J : Type*} [Countable σ] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] (C : CategoryPrefixSystem σ J) (H : Tape→σ) (hH : Measurable H) (j : J) :
    Measurable (fun x=>C.index x (H x) j) := by
  let F : σ×Tape→ℕ := fun p=>C.index p.2 p.1 j
  have hF : Measurable F := by
    intro B mB
    have e : F ⁻¹' B=⋃ s : σ,{s}×ˢ((fun r=>C.index r s j) ⁻¹' B) := by
      ext x
      simp only [preimage,mem_ofPred_eq,mem_iUnion,mem_prod,mem_singleton_iff,F]
      exact ⟨fun h=>⟨x.1,rfl,h⟩,fun ⟨s,eq,h⟩=>eq.symm ▸ h⟩
    rw [e]
    exact MeasurableSet.iUnion fun s=>(measurableSet_singleton s).prod
      (firstIndex_measurable _ (fun _=>(rawCylinder_open' _).measurableSet) mB)
  exact hF.comp (hH.prodMk measurable_id)

def CategoryPrefixSystem.greedy {σ J : Type*} (C : CategoryPrefixSystem σ J)
    (s : σ) (j : ℕ→J) (x : Tape) : ℕ→σ
  | 0 => s
  | n+1 => let p := C.greedy s j x n; C.next p (j n) (C.index x p (j n))

theorem CategoryPrefixSystem.greedy_measurable {σ J : Type*} [Countable σ] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] (C : CategoryPrefixSystem σ J) (s : σ) (j : ℕ→J) (n : ℕ) :
    Measurable (fun x=>C.greedy s j x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let f : σ×ℕ→σ := fun p=>C.next p.1 (j n) p.2
    exact (measurable_of_countable f).comp (ih.prodMk (C.index_measurable _ ih _))

theorem CategoryPrefixSystem.greedy_correct {σ J : Type*} (C : CategoryPrefixSystem σ J)
    (s : σ) (j : ℕ→J) (x : Tape) (hg : x∈C.generic) (init : x∈rawCylinder (C.word s))
    (n : ℕ) : x∈rawCylinder (C.word (C.greedy s j x n)) := by
  induction n with
  | zero => exact init
  | succ n ih =>
    exact firstIndex_spec (fun y i=>y∈rawCylinder (C.word (C.next (C.greedy s j x n) (j n) i)))
      x (C.generic_step hg ih (j n))

abbrev CatI := List (NonemptyWord×Bool)→NonemptyWord
abbrev CatII := List NonemptyWord→NonemptyWord×Bool

def moveHistory {α : Type*} (f : ℕ→α) : ℕ→List α
  | 0 => []
  | n+1 => f n :: moveHistory f n

def catIWord (s : CatI) : List (NonemptyWord×Bool)→Word
  | [] => (s []).val
  | a::H => catIWord s H++a.1.val++(s (a::H)).val

def catIIWord (s : CatII) : List NonemptyWord→Word
  | [] => []
  | a::H => catIIWord s H++a.val++(s (a::H)).1.val

def iCategorySystem (s : CatI) : CategoryPrefixSystem (List (NonemptyWord×Bool)) Bool where
  word := catIWord s
  next H b i := (enumerateNonemptyWord i,b)::H
  grows H b i := by
    rw [catIWord,List.length_append,List.length_append]
    have p : 0<(enumerateNonemptyWord i,b).1.val.length := (enumerateNonemptyWord i).property
    omega
  opens H b O hO ex := by
    obtain ⟨w,hw⟩ := rawExtension_covers_open _ O hO ex.choose ex.choose_spec
    obtain ⟨i,rfl⟩ := enumerateNonemptyWord_surj w
    exact ⟨i,(tail_prefix_forces_cylinder ⟨(s ((enumerateNonemptyWord i,b)::H)).val,rfl⟩).trans hw⟩

def iiCategorySystem (s : CatII) : CategoryPrefixSystem (List NonemptyWord) Unit where
  word := catIIWord s
  next H _ i := enumerateNonemptyWord i::H
  grows H _ i := by
    rw [catIIWord,List.length_append,List.length_append]
    have p := (enumerateNonemptyWord i).property
    omega
  opens H _ O hO ex := by
    obtain ⟨w,hw⟩ := rawExtension_covers_open _ O hO ex.choose ex.choose_spec
    obtain ⟨i,rfl⟩ := enumerateNonemptyWord_surj w
    exact ⟨i,(tail_prefix_forces_cylinder ⟨(s (enumerateNonemptyWord i::H)).1.val,rfl⟩).trans hw⟩

def CategoryWinningI (R : Tape→Tape→Prop) (s : CatI) : Prop :=
  ∀ (f : ℕ→NonemptyWord×Bool) (r : Tape),
    (∀ n,r∈rawCylinder (catIWord s (moveHistory f n)))→¬R r (fun n=>(f n).2)

def CategoryWinningII (R : Tape→Tape→Prop) (s : CatII) : Prop :=
  ∀ (f : ℕ→NonemptyWord) (r : Tape),
    (∀ n,r∈rawCylinder (catIIWord s (moveHistory f n)))→
      R r (fun n=>(s (moveHistory f (n+1))).2)

def CategorySelectionGameDetermined (R : Tape→Tape→Prop) : Prop :=
  (∃ s,CategoryWinningI R s) ∨ (∃ s,CategoryWinningII R s)

theorem no_category_I {R : Tape→Tape→Prop} (total : ∀ r,∃ t,R r t) (s : CatI) :
    ¬CategoryWinningI R s := by
  intro win
  let C := iCategorySystem s
  have dense := dense_of_mem_residual C.generic_residual
  obtain ⟨x,hx,hg⟩ := dense.inter_open_nonempty (rawCylinder (C.word []))
    (rawCylinder_open' _) (rawCylinders_nonempty _)
  obtain ⟨t,ht⟩ := total x
  let f (n : ℕ) : NonemptyWord×Bool :=
    (enumerateNonemptyWord (C.index x (C.greedy [] t x n) (t n)),t n)
  have e (n : ℕ) : moveHistory f n=C.greedy [] t x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (f n)::moveHistory f n=(f n)::C.greedy [] t x n
      rw [ih]
  exact win f x (fun n=>e n ▸ C.greedy_correct [] t x hg hx n) ht

theorem category_II_gives_selector {R : Tape→Tape→Prop} (s : CatII) (win : CategoryWinningII R s) :
    ∃ g : Tape→Tape,Measurable g ∧ ∀ᶠ r in residual Tape,R r (g r) := by
  let C := iiCategorySystem s
  let H (x : Tape) (n : ℕ) := C.greedy [] (fun _=>()) x n
  let g (x : Tape) (n : ℕ) : Bool := (s (H x (n+1))).2
  refine ⟨g,?_ ,?_⟩
  · apply measurable_pi_iff.mpr
    intro n
    let _ : MeasurableSpace (List NonemptyWord) := ⊤
    let _ : MeasurableSingletonClass (List NonemptyWord) := ⟨fun _=>trivial⟩
    exact (measurable_of_countable (fun U : List NonemptyWord=>(s U).2)).comp
      (C.greedy_measurable [] (fun _=>()) (n+1))
  · filter_upwards [C.generic_residual] with x hx
    let f (n : ℕ) := enumerateNonemptyWord (C.index x (H x n) ())
    have e (n : ℕ) : moveHistory f n=H x n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change (f n)::moveHistory f n=(f n)::H x n
        rw [ih]
    have hinit : x∈rawCylinder (C.word []) := by change x∈rawCylinder []; simp
    have correct : ∀ n,x∈rawCylinder (catIIWord s (moveHistory f n)) := fun n=>by
      rw [e]
      exact C.greedy_correct [] (fun _=>()) x hx hinit n
    have words := win f x correct
    simpa only [e,g] using words

theorem local_selection_category (R : Tape→Tape→Prop) (total : ∀ r,∃ t,R r t)
    (det : CategorySelectionGameDetermined R) :
    ∃ g : Tape→Tape,Measurable g ∧ ∀ᶠ r in residual Tape,R r (g r) := by
  rcases det with ⟨s,h⟩|⟨s,h⟩
  · exact ((no_category_I total s) h).elim
  · exact category_II_gives_selector s h

#print axioms local_selection_category
end
end InvariantsUniversality.Chapter8.LocalSelection
