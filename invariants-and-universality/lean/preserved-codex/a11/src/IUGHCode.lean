import IUGHSigma

/-! Well-founded Borel codes. Zero denotes the complement of the union
of the children. A successor denotes a member of a fixed countable
generating family. Every node, including a node below a leaf, must be
well founded. A complete truth assignment witnesses either answer. -/
open Set MeasureTheory MeasurableSpace
namespace IUA11
noncomputable section
open scoped Classical

abbrev Code := List ℕ → ℕ
abbrev Truth := List ℕ → Prop

def Step (c : Code) (q p : List ℕ) := c p = 0 ∧ ∃ n, q = p ++ [n]
def Valid (c : Code) : Prop := WellFounded (Step c)

variable (X : Type) [MeasurableSpace X] [StandardBorelSpace X]

def Rule (c : Code) (x : X) (s : Truth) : Prop :=
  ∀ p, s p ↔ (c p = 0 ∧ ∀ n, ¬s (p ++ [n])) ∨
    ∃ n, c p = n+1 ∧ x ∈ natGeneratingSequence X n

def Eval (c : Code) (x : X) (b : Bool) : Prop :=
  ∃ s, Rule X c x s ∧ (s [] ↔ b = true)

def read (c : Code) := {x : X | Eval X c x true}

variable {X} {c : Code} {x : X}

private def op (x : X) (p : List ℕ) (rec : ∀ q, Step c q p → Prop) : Prop :=
  (∃ h : c p = 0, ∀ n, ¬rec (p ++ [n]) ⟨h,n,rfl⟩) ∨
    ∃ n, c p = n+1 ∧ x ∈ natGeneratingSequence X n

theorem assignment (hc : Valid c) (x : X) : ∃ s, Rule X c x s := by
  let h : WellFounded (Step c) := hc
  refine ⟨h.fix (C := fun _ => Prop) (op x), ?_⟩
  intro p
  rw [h.fix_eq]
  simp only [op, exists_prop]

theorem unique_rule (hc : Valid c) {s t : Truth} (hs : Rule X c x s) (ht : Rule X c x t) :
    s = t := by
  funext p
  apply propext
  induction p using (show WellFounded (Step c) from hc).induction with
  | h p ih =>
    rw [hs,ht]
    by_cases h : c p = 0
    · have eq (n : ℕ) : s (p ++ [n]) ↔ t (p ++ [n]) := ih _ ⟨h,n,rfl⟩
      simp only [eq]
    · simp [h]

theorem eval_true (hc : Valid c) : Eval X c x true ↔ x ∈ read X c := by
  obtain ⟨s,_⟩ := assignment hc x
  exact Iff.rfl

theorem eval_false (hc : Valid c) : Eval X c x false ↔ x ∉ read X c := by
  constructor
  · rintro ⟨s,hs,hf⟩ ⟨t,ht,h⟩
    rw [unique_rule hc hs ht] at hf
    exact Bool.false_ne_true (hf.mp (h.mpr rfl))
  · intro h
    obtain ⟨s,hs⟩ := assignment hc x
    exact ⟨s,hs,⟨fun e => False.elim (h ⟨s,hs,iff_of_true e rfl⟩),
      fun e => False.elim (Bool.false_ne_true e)⟩⟩

theorem analytic_project {T W : Type} [TopologicalSpace T] [MeasurableSpace T]
    [PolishSpace T] [BorelSpace T] [MeasurableSpace W] [StandardBorelSpace W]
    {P : T → W → Prop} (h : Measurable (fun p : T × W => P p.1 p.2)) :
    AnalyticSet {t | ∃ w, P t w} := by
  have hs := (measurableSet_setOfPred.mpr h).analyticSet_image measurable_fst
  convert hs using 1
  ext t
  simp

theorem eval_analytic (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] (b : Bool) : AnalyticSet {p : Code × X | Eval X p.1 p.2 b} := by
  unfold Eval
  apply analytic_project
  refine Measurable.and ?_ (Measurable.iff measurable_snd.eval measurable_const)
  apply Measurable.forall
  intro p
  refine Measurable.iff measurable_snd.eval (Measurable.or
    (Measurable.and (Measurable.eq measurable_fst.fst.eval measurable_const)
      (Measurable.forall fun _ => measurable_snd.eval.not)) ?_)
  exact Measurable.exists fun n => Measurable.and (Measurable.eq measurable_fst.fst.eval
    measurable_const) (measurableSet_setOfPred.mp ((measurableSet_natGeneratingSequence n).preimage
      measurable_fst.snd))

theorem invalid_analytic : AnalyticSet {c | ¬ Valid c} := by
  let : MeasurableSpace (List ℕ) := ⊤
  have eq : {c | ¬ Valid c} = {c | ∃ f : ℕ → List ℕ, ∀ n, Step c (f (n+1)) (f n)} := by
    ext c
    simp only [mem_ofPred, Valid,wellFounded_iff_isEmpty_descending_chain,
      not_isEmpty_iff,nonempty_subtype]
  rw [eq]
  apply analytic_project
  apply Measurable.forall
  intro n
  have em : Measurable (fun p : Code × (ℕ → List ℕ) => p.1 (p.2 n) = 0) := by
    have e : (fun p : Code × (ℕ → List ℕ) => p.1 (p.2 n) = 0) =
        (fun p => ∃ l : List ℕ, p.2 n = l ∧ p.1 l = 0) := by
      funext p; simp
    rw [e]
    exact Measurable.exists fun _ => (measurable_snd.eval.eq measurable_const).and
      (measurable_fst.eval.eq measurable_const)
  exact Measurable.and em (Measurable.exists fun i =>
    Measurable.eq measurable_snd.eval
      ((measurable_of_countable (fun l : List ℕ => l ++ [i])).comp measurable_snd.eval))


theorem read_rule (hc : Valid c) {s : Truth} (hs : Rule X c x s) :
    x ∈ read X c ↔ s [] := by
  constructor
  · rintro ⟨t,ht,h⟩
    rw [unique_rule hc hs ht]
    exact h.mpr rfl
  exact fun h => ⟨s,hs,iff_of_true h rfl⟩

def atom (n : ℕ) : Code := fun _ => n+1

theorem valid_atom (n : ℕ) : Valid (atom n) :=
  ⟨fun _ => Acc.intro _ fun _ h => False.elim (Nat.succ_ne_zero n h.1)⟩

theorem read_atom (n : ℕ) : read X (atom n) = natGeneratingSequence X n := by
  ext x
  obtain ⟨s,hs⟩ := assignment (valid_atom n) x
  rw [read_rule (valid_atom n) hs,hs]
  simp [atom]

def branch (f : ℕ → Code) : Code
  | [] => 0
  | n :: p => f n p

theorem branch_valid {f : ℕ → Code} (hf : ∀ n, Valid (f n)) : Valid (branch f) := by
  have acc (n : ℕ) (p : List ℕ) : Acc (Step (branch f)) (n :: p) := by
    induction p using (show WellFounded (Step (f n)) from hf n).induction with
    | h p ih =>
      apply Acc.intro
      rintro q ⟨hp,m,rfl⟩
      exact ih _ ⟨hp,m,rfl⟩
  refine ⟨?_⟩
  rintro (_|⟨n,p⟩)
  · apply Acc.intro
    rintro q ⟨_,n,rfl⟩
    exact acc n []
  exact acc n p

theorem read_branch {f : ℕ → Code} (hf : ∀ n, Valid (f n)) :
    read X (branch f) = (⋃ n, read X (f n))ᶜ := by
  ext x
  obtain ⟨s,hs⟩ := assignment (branch_valid hf) x
  have he (n : ℕ) : x ∈ read X (f n) ↔ s [n] := by
    apply read_rule (hf n) (s := fun l => s (n::l))
    exact fun p => hs (n::p)
  rw [read_rule (branch_valid hf) hs,hs]
  simp [branch,he]

private theorem empty_code (X : Type) [MeasurableSpace X] [StandardBorelSpace X] :
    ∃ c : Code, Valid c ∧ read X c = ∅ := by
  have e : (∅ : Set X) ∈ range (natGeneratingSequence X) := by
    rw [natGeneratingSequence,range_enumerateCountable_of_mem _ empty_mem_countableGeneratingSet]
    exact empty_mem_countableGeneratingSet
  obtain ⟨n,hn⟩ := e
  exact ⟨_,valid_atom n,(read_atom n).trans hn⟩

private theorem exists_generated {S : Set X} (h : GenerateMeasurable
    (range (natGeneratingSequence X)) S) : ∃ c : Code, Valid c ∧ read X c = S := by
  induction h with
  | basic s h =>
    obtain ⟨n,rfl⟩ := h
    exact ⟨_,valid_atom n,read_atom n⟩
  | empty => exact empty_code X
  | compl _ _ ih =>
    obtain ⟨c,hc,rfl⟩ := ih
    exact ⟨_,branch_valid (fun _ => hc),by rw [read_branch (fun _ => hc),iUnion_const]⟩
  | iUnion s _ ih =>
    choose f hf he using ih
    exact ⟨_,branch_valid (fun _ => branch_valid hf),by
      rw [read_branch (fun _ => branch_valid hf),iUnion_const,read_branch hf,
        compl_compl,funext he]⟩

theorem codeExists {S : Set X} (h : MeasurableSet S) :
    ∃ c : Code, Valid c ∧ read X c = S := by
  apply exists_generated
  change @MeasurableSet X (generateFrom _) S
  rwa [generateFrom_natGeneratingSequence]

variable {T : Type} [MeasurableSpace T]

theorem measurable_branch {f : T → ℕ → Code} (hf : ∀ n, Measurable fun t => f t n) :
    Measurable fun t => branch (f t) := by
  apply Measurable.of_eval
  rintro (_|⟨n,p⟩)
  · exact measurable_const
  exact (hf n).eval

private theorem sections_generated {S : Set (T × X)} (h : GenerateMeasurable
    (image2 (· ×ˢ ·) {s | MeasurableSet s} {t | MeasurableSet t}) S) :
    ∃ f : T → Code, Measurable f ∧ (∀ t, Valid (f t)) ∧ ∀ t x, x ∈ read X (f t) ↔ (t,x) ∈ S := by
  induction h with
  | basic s h =>
    obtain ⟨u,hu,v,hv,rfl⟩ := h
    obtain ⟨c,hc,he⟩ := codeExists hv
    obtain ⟨d,hd,hz⟩ := empty_code X
    refine ⟨fun t => if t ∈ u then c else d,Measurable.ite hu measurable_const measurable_const,
      fun t => by dsimp only; split <;> assumption,?_⟩
    intro t x
    by_cases ht : t ∈ u <;> simp [ht,he,hz]
  | empty =>
    obtain ⟨c,hc,he⟩ := empty_code X
    exact ⟨fun _ => c,measurable_const,fun _ => hc,fun _ _ => by simp [he]⟩
  | compl _ _ ih =>
    obtain ⟨f,hf,hv,he⟩ := ih
    refine ⟨fun t => branch fun _ => f t,measurable_branch fun _ => hf,
      fun t => branch_valid fun _ => hv t, ?_⟩
    intro t x
    rw [read_branch (fun _ => hv t),iUnion_const,mem_compl_iff,he,mem_compl_iff]
  | iUnion s _ ih =>
    choose f hf hv he using ih
    have h (t : T) := branch_valid (fun n => hv n t)
    refine ⟨fun t => branch fun _ => branch fun n => f n t,
      measurable_branch fun _ => measurable_branch hf,
      fun t => branch_valid fun _ => h t,?_⟩
    intro t x
    rw [read_branch (fun _ => h t),iUnion_const,read_branch (fun n => hv n t),compl_compl]
    simp only [mem_iUnion,he]

/-- One measurable choice of section codes for the entire product set. -/
theorem sectionCodes {S : Set (T × X)} (h : MeasurableSet S) :
    ∃ f : T → Code, Measurable f ∧ (∀ t, Valid (f t)) ∧ ∀ t x, x ∈ read X (f t) ↔ (t,x) ∈ S := by
  apply sections_generated
  change @MeasurableSet _ (generateFrom _) S
  rwa [generateFrom_prod]

end
end IUA11
