import IUGHCertificate
import IUGHGraphCode

/-! Coanalytic checks on a code and a sequence of proposed Borel covers.
An invalid graph code fails even if its symmetrization would be a graph.
Only positive edge tests are needed to witness long or infinite chains. -/
namespace IUA11
open Set MeasureTheory GH
set_option synthInstance.maxSize 4096

abbrev Covers := ℕ → ℕ → Code

variable (X : Type) [MeasurableSpace X] [StandardBorelSpace X]

theorem adjAP : AP (fun p : Code × X × X => (graph X p.1).Adj p.2.1 p.2.2) :=
  (AP.meas (measurable_snd.fst.eq measurable_snd.snd).not).and
    ((AP.evaluation _ measurable_fst measurable_snd true).and
      (AP.evaluation _ measurable_fst (measurable_snd.snd.prodMk measurable_snd.fst) true))

theorem not_good : AP (fun c => ¬Good X c) := by
  have fail : AP (fun c => ∃ x y : X, Eval (X × X) c (x,y) true ∧
      (x = y ∨ Eval (X × X) c (y,x) false)) :=
    AP.ex (AP.ex ((AP.evaluation _ measurable_fst.fst
      (measurable_fst.snd.prodMk measurable_snd) true).and
        ((AP.meas (measurable_fst.snd.eq measurable_snd)).or
          (AP.evaluation _ measurable_fst.fst (measurable_snd.prodMk measurable_fst.snd) false))))
  refine ((AP.invalid measurable_id).or fail).congr ?_
  intro c
  by_cases h : Valid c
  · rw [Good,and_iff_right h]
    simp only [eval_false h,eval_true h]
    constructor
    · rintro (hn | ⟨x,y,hxy,e⟩) hg
      · exact hn h
      have h' := (hg x y).mp hxy
      exact e.elim h'.ne (fun h => h h'.2.2)
    · intro hn
      right
      by_contra! he
      apply hn
      intro x y
      exact ⟨fun hxy => ⟨(he x y hxy).1,hxy,(he x y hxy).2⟩,fun e => e.2.1⟩
  simp [Good,h]

def Accept (c : Code) (w : Covers) : Prop :=
  Good X c ∧ (∃ D : ℕ, ∀ x, ¬Large (Fin (D+1)) ((graph X c).Adj x)) ∧
    ∃ d : ℕ, ∀ n : ℕ, ∃ b : ℕ,
      Pass (graph X c) univ (n+1) (Fin (b+1)) (fun i : Fin (d+1) => w n i.val)

theorem accept_failure : AP (fun p : Code × Covers => ¬ Accept X p.1 p.2) := by
  let H := fun p : Code × Covers => graph X p.1
  have had : AP (fun p : (Code × Covers) × X × X => (H p.1).Adj p.2.1 p.2.2) :=
    (adjAP X).pre (measurable_fst.fst.prodMk measurable_snd)
  simp only [Accept,not_and_or,not_exists,not_forall,not_not]
  refine ((not_good X).pre measurable_fst).or (AP.or ?_ ?_)
  · refine AP.all fun D => AP.ex (AP.large (Fin (D+1)) ?_)
    exact had.pre (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  · refine AP.all fun d => AP.some fun n => AP.all fun b => ?_
    exact failPass (B := fun _ => univ)
      (s := fun p : Code × Covers => fun i : Fin (d+1) => p.2 n i.val)
      (Fin (b+1)) had (AP.meas measurable_const)
      (Measurable.of_eval fun _ => measurable_snd.eval.eval) (n+1)
end IUA11
