import RR.Pruning
open MeasureTheory Set
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open RR.Enum RR.Transport RR.Slice
namespace RR.Prune
noncomputable section

variable {J I S : Type} [Fintype J] [Fintype I] [Fintype S]

theorem simultaneous (a : Cube.Point) {f : Tape → Tape} (hf : Measurable f)
    (hi : Invariant f) (T : J → Tape → Tape)
    (m : ∀ j, MeasurePreserving (T j) fairHaar fairHaar)
    (u : ∀ j r, actualDegree r = actualDegree (T j r)) :
    ∃ (A : Set Tape) (F : J → Record → Record), MeasurableSet A ∧ fairHaar.real A ≤ 1/512 ∧
      (∀ j, Operator (F j)) ∧ ∀ j v, v ∉ A → F j (record a f v) = record a f (T j v) := by
  let ε : ℝ := 1/512/((Fintype.card J:ℝ)+1)
  have p : 0 < ε := by unfold ε; positivity
  choose F op bd using fun j => finite_program a hf hi (m j) (u j) p
  let B (j : J) := {v | F j (record a f v) ≠ record a f (T j v)}
  have b : Observable (record a f) := graph_obs (lifted_measurable _ hf)
  have k (j : J) : MeasurableSet (B j) :=
    (equal_obs (b.run (op j)) (graph_obs ((lifted_measurable a hf).comp (m j).measurable))).compl
  refine ⟨⋃ j, B j,F,MeasurableSet.iUnion k,?_,op,fun j v l => by_contra fun h =>
    l (mem_iUnion.mpr ⟨j,h⟩)⟩
  have e (j : J) : fairHaar.real (B j) ≤ ε := by
    have z := ENNReal.toReal_mono ENNReal.ofReal_ne_top (bd j)
    rwa [ENNReal.toReal_ofReal p.le] at z
  refine (measureReal_iUnion_fintype_le B).trans ((Finset.sum_le_sum (fun j _ => e j)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
  have t : ((Fintype.card J:ℝ)+1)*ε = 1/512 := by
    unfold ε
    exact mul_div_cancel₀ _ (by positivity)
  linarith

structure Shifts (S I : Type) [Fintype S] [Fintype I] where
  P : S → Tape → Tape
  R : I → Tape → Tape
  back : S → Tape → Tape
  undo : I → Tape → Tape
  invP : ∀ s v, back s (P s v) = v
  invR : ∀ i v, undo i (R i v) = v
  comm : ∀ s i v, P s (R i v) = R i (P s v)
  p : ∀ s, MeasurePreserving (P s) fairHaar fairHaar
  r : ∀ i, MeasurePreserving (R i) fairHaar fairHaar
  b : ∀ s, MeasurePreserving (back s) fairHaar fairHaar
  t : ∀ i, MeasurePreserving (undo i) fairHaar fairHaar
  sameP : ∀ s v, actualDegree v = actualDegree (P s v)
  sameR : ∀ i v, actualDegree v = actualDegree (R i v)
  sameT : ∀ i v, actualDegree v = actualDegree (undo i v)
  d : Fintype.card S = 2^18
  e : Fintype.card I = 2^36

def walk (P : S → Tape → Tape) : List S → Tape → Tape
  | [], v => v
  | s :: g, v => P s (walk P g v)

/-- The finite tables, one pruned domain, and one indexed c.e. bank.
The two variance inequalities are still required of the actions. -/
theorem common (a : Cube.Point) {f : Tape → Tape} (hf : Measurable f)
    (hi : Invariant f) (T : Shifts S I) (hp : Variance T.P) (hr : Variance T.R) :
    ∃ (B : Set Tape) (F : S → Record → Record) (W : Record → Record),
      MeasurableSet B ∧ fairHaar.real B ≤ 1/256 ∧
      (∀ v, v ∉ B → 8 * count (fun s => T.P s v ∈ B) < Fintype.card S) ∧
      (∀ s, Operator (F s)) ∧
      (∀ s v, v ∉ B → F s (record a f v) = record a f (T.P s v)) ∧
      Listed W ∧ ∀ g v, v ∉ B → walk T.P g v ∉ B → ∀ k,
        Nat.pair (Words.code g) k ∈ W (record a f v) ↔
          k ∈ record a f (walk T.P g v) := by
  let U : S ⊕ I ⊕ (S × I) → Tape → Tape :=
    Sum.elim T.P (Sum.elim T.R (fun z => T.P z.1 ∘ T.undo z.2))
  have m : ∀ j, MeasurePreserving (U j) fairHaar fairHaar := by
    rintro (s|i|⟨s,i⟩)
    · exact T.p s
    · exact T.r i
    exact (T.p s).comp (T.t i)
  have h : ∀ j v, actualDegree v = actualDegree (U j v) := by
    rintro (s|i|⟨s,i⟩) v
    · exact T.sameP s v
    · exact T.sameR i v
    exact (T.sameT i v).trans (T.sameP s _)
  obtain ⟨A,F,u,v,op,ok⟩ := simultaneous a hf hi U m h
  obtain ⟨B,b,l,d,w⟩ := prune T.P T.R T.back (fun s => (T.p s).measurable)
    (fun i => (T.r i).measurable) T.b T.d T.e hp hr u v
  let H : Atlas Tape S I := {
    step := T.P, back := T.back, aux := T.R, undo := T.invP, comm := T.comm
    C := Bᶜ, h := record a f
    enter := fun i => F (.inr (.inl i))
    exit := fun s i => F (.inr (.inr (s,i)))
    readIn := fun i x y => ok _ x (fun g => y (d g))
    readOut := by
      intro s i x y
      have q := ok (.inr (.inr (s,i))) (T.R i x) (fun g => y (d g))
      simpa [U,T.invR] using q
    sparse := by
      intro x y
      simp only [mem_compl_iff,not_not]
      exact lt_of_not_ge fun g => y (w (.inl (.inr g)))
    sparseBack := by
      intro s x y
      simp only [mem_compl_iff,not_not]
      exact lt_of_not_ge fun g => y (w (.inr (mem_iUnion.mpr ⟨s,g⟩))) }
  have e (g : List S) (x : Tape) : H.act g x = walk T.P g x := by
    induction g with
    | nil => rfl
    | cons s g ih => rw [Atlas.act,walk,ih]
  obtain ⟨W,k,y⟩ := Words.uniform_words H (fun i => op (.inr (.inl i)))
    (fun s i => op (.inr (.inr (s,i))))
  refine ⟨B,fun s => F (.inl s),W,b,l,fun x j => lt_of_not_ge
    fun g => j (w (.inl (.inl g))),fun s => op (.inl s),fun s x j =>
      ok (.inl s) x (fun g => j (d g)),k,fun g x j t i => ?_⟩
  have r := y g x j (by rw [e]; exact t) i
  rw [e] at r
  exact r

end
end RR.Prune
