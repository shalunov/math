import RelativeCodes922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


namespace RealTests
open JPCube.Effective (Ar Fn RealVar)
open Computable
open IU923 (tape_fn tape_surj)
open Encodable (encode)
open TypicalConstantSelection (decodeD decodeD_encode pr_decodeD)

noncomputable section

open Compact (paths represents)
open TypicalConstantSelection (Tree Duo Rules Allowed Viable InTree RankIndex)

variable (c : Catalogue) {P : X → X → Prop}

def untrimmed (x : X) (n : ℕ) := ∃ t, c.yes x (n,t) ∧
    ((∃ j, c.no x (n,t.take j)) ∨ ∀ j, c.no x (n,t ++ [j]))

theorem untrimmed_A : A (untrimmed c) := by
  unfold untrimmed
  apply A.ex
  apply c.pos.and
  apply A.or
  · apply A.ex
    exact c.neg.sub ((fst.comp fst).pair (Primrec.list_take.to_comp.comp snd (snd.comp fst)))
  apply A.all
  exact c.neg.sub ((fst.comp fst).pair
    (list_append.comp (snd.comp fst) (list_cons.comp snd (const []))))

theorem untrimmed_iff {x n} (h : c.ok x n) :
    untrimmed c x n ↔ ¬Trim (c.tree x n) := by
  simp only [untrimmed,c.dual _ _ h,Trim,Catalogue.tree,not_and_or,not_forall,exists_prop,not_exists]
  simp only [and_or_left,exists_or]

theorem unbounded_A : A (fun x n => ¬Bounded (c.tree x n)) := by
  unfold Bounded
  simp only [not_forall,not_exists,exists_prop,not_le]
  apply A.ex
  apply A.all
  apply A.ex
  apply A.and
  · exact A.ar (Ar.eq (list_length.comp snd) (succ.comp (snd.comp (fst.comp fst))))
  apply (c.pos.sub ((fst.comp (fst.comp fst)).pair snd)).and
  exact A.ar (Ar.lt (snd.comp fst) ((Primrec.list_getD 0).to_comp.comp snd (snd.comp (fst.comp fst))))

theorem outside_A (h : an (fun x y => ¬P x y)) :
    A (fun x n => ¬ paths (c.tree x n) ⊆ {y | P x y}) := by
  have a : A (fun x n => ∃ y, ¬P x y ∧ y ∈ paths (c.tree x n)) := by
    apply A.witness
    apply A.and (an_simple (read_pair h))
    apply A.all
    exact c.pos.pull (f := fun x _ => left ∘ x)
      (i := fun x (z : ℕ × ℕ) => (z.1,pref (right ∘ x) z.2))
      (((tape_fn 0).map pl.to_comp).sub snd)
      ((Fn.lift fst).pair (Numerical.fn_word (f := fun r (_ : ℕ × ℕ) => right ∘ data r)
        (((tape_fn 0).map pr.to_comp).sub snd) snd))
  exact a.iff fun _ _ => (exists_congr fun _ => and_comm).trans Set.not_subset.symm

theorem no_roof (h : an (fun x y => ¬P x y)) :
    an (fun x y => ¬roof x {z | P x z} y) := by
  obtain ⟨d⟩ := catalogue
  let fail := fun x n => ¬d.ok x n ∨ untrimmed d x n ∨ ¬Bounded (d.tree x n) ∨
      ¬ paths (d.tree x n) ⊆ {y | P x y}
  have f : A fail := d.bad.or ((untrimmed_A d).or ((unbounded_A d).or (outside_A d h)))
  let miss := fun z n => fail (left ∘ z) n ∨ ∃ k, d.no (left ∘ z) (n,pref (right ∘ z) k)
  have g : A miss := by
    apply A.or
    · exact f.pull (f := fun x _ => left ∘ x) (i := fun _ n => n)
        (((tape_fn 0).map pl.to_comp).sub snd) (.lift Computable.id)
    apply A.ex
    exact d.neg.pull (f := fun x _ => left ∘ x)
      (i := fun x (z : ℕ × ℕ) => (z.1,pref (right ∘ x) z.2))
      (((tape_fn 0).map pl.to_comp).sub snd)
      ((Fn.lift fst).pair (Numerical.fn_word (f := fun r (_ : ℕ × ℕ) => right ∘ data r)
        (((tape_fn 0).map pr.to_comp).sub snd) snd))
  apply A.iso
  refine (A.all (s := fun z (_ : ℕ) n => miss z n) (g.sub snd)).iff fun z _ => ?_
  have m (n) : miss z n ↔ ¬ (d.ok (left ∘ z) n ∧
      compactAt {y | P (left ∘ z) y} (right ∘ z) (d.tree (left ∘ z) n)) := by
    by_cases e : d.ok (left ∘ z) n
    · simp only [miss,fail,untrimmed_iff d e,d.dual _ _ e,e,not_true_eq_false,
        false_or,true_and,compactAt,paths,Set.mem_ofPred_eq,not_and_or,not_forall,
        Catalogue.tree,or_assoc]
    simp [miss,fail,e]
  simp only [m]
  constructor
  · rintro w ⟨B,hb,b⟩
    obtain ⟨n,t,e⟩ := d.full _ _ hb
    change d.tree _ n = B at e
    exact w n ⟨t,by rw [e]; exact b⟩
  rintro u n ⟨e,v⟩
  exact u ⟨_,d.rel _ _ e,v⟩

end
end RealTests
end IU922
