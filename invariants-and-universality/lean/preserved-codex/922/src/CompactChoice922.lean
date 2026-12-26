import Digits922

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

open TypicalConstantSelection (Tree Duo RankIndex Rules Allowed Viable Next Digit Least rules_exist
  rules_unique choose_path safe_allowed avoid_complement digit_spec both_digit bit_encoding)
open Compact (represents inhabitedTest loss lossAr rulesAr nonempty_test)

def regular (T : X → Tree) := ∀ f : RealVar → X, Fn f → Ar (fun r => T (f r))

theorem section_tree {P : X → X → Prop} (h : an P) :
    ∃ U : X → Tree, regular U ∧ ∀ x, represents (U x) {y | P x y} := by
  obtain ⟨t,c,e⟩ := h
  refine ⟨fun x a => t (pref x a.1.length,a),?_,?_⟩
  · intro f hf
    simp only [pref_word]
    exact (((IU923.word_fn hf).sub (list_length.comp fst)).pair (.lift Computable.id)).subst (.atom c)
  intro x y
  refine (e x y).trans (exists_congr fun w => forall_congr' fun n => ?_)
  change _ ↔ t (pref x (pref y n).length,pref y n,pref w n)
  rw [len]

variable {U V : X → Tree}

def admits (T N : Tree) (a : Duo) := WellFounded (Next T N a.1 a.2) ∧
  ∀ R, Rules T N a.1 a.2 R → Viable (Allowed R) []

theorem misses (T N : Tree) (a : Duo) : (∃ y, loss T N y a) ↔ ¬admits T N a := by
  constructor
  · rintro ⟨y,h|⟨g,d⟩⟩ ⟨wf,hv⟩
    · rw [wellFounded_iff_isEmpty_descending_chain] at wf
      exact wf.false ⟨fun i => decodeD (y i),h⟩
    exact d (hv _ g)
  intro h
  by_cases wf : WellFounded (Next T N a.1 a.2)
  · have nh : ¬∀ R, Rules T N a.1 a.2 R → Viable (Allowed R) [] := fun k => h ⟨wf,k⟩
    obtain ⟨R,g⟩ := not_forall.mp nh
    obtain ⟨s,rfl⟩ := bit_encoding R
    exact ⟨s,.inr (not_imp.mp g)⟩
  rw [wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff] at wf
  obtain ⟨⟨f,hf⟩⟩ := wf
  exact ⟨fun i => encode (f i),.inl fun i => by simp only [decodeD_encode]; exact hf i⟩

theorem index_viable (ht : regular U) (hv : regular V) (hn : ∀ x, inhabitedTest (U x) (V x)) :
    ∃ f : X → ℕ, A (fun x n => f x = n) ∧ ∀ x, admits (U x) (V x) (decodeD (f x)) := by
  have a : A (fun x i => ∃ y, loss (U x) (V x) y i) :=
    A.tape (f := fun x => loss (U x) (V x)) (lossAr (ht _ (tape_fn 0)) (hv _ (tape_fn 0)))
  refine choose_index ((a.sub pr_decodeD.to_comp).iff fun _ _ => misses _ _ _) ?_
  intro x
  obtain ⟨u,v,h⟩ := hn x
  exact ⟨encode (u,v),by rw [decodeD_encode]; exact h⟩

def states (U V : X → Tree) (x : X) (a : Duo) (R : RankIndex → Prop) :=
  Rules (U x) (V x) a.1 a.2 R

theorem state_test (ht : regular U) (hv : regular V) :
    A (fun x (a : (ℕ × ℕ) × ℕ) => ∃ y, states U V x (decodeD a.2)
      (TypicalConstantSelection.bit y) ∧ Digit (TypicalConstantSelection.bit y) a.1) := by
  apply A.witness
  have f := (tape_fn 0).map pl.to_comp
  have hr : Ar (fun r => TypicalConstantSelection.bit (right ∘ data r)) :=
    (((tape_fn 0).map pr.to_comp).sub Computable.encode).eq (.lift (const 0))
  apply A.and
  · exact A.ar ((rulesAr (ht _ f) (hv _ f) hr).sub (pr_decodeD.to_comp.comp snd))
  exact (A.cert both_digit.1).pull (f := fun x _ => right ∘ x) (i := fun _ (a : (ℕ × ℕ) × ℕ) => a.1)
    (((tape_fn 0).map pr.to_comp).sub snd) (.lift fst)

theorem compact_selector {P : X → X → Prop} (h : delta P)
    (g : ∀ x, {y | P x y}.Nonempty ∧ IsSigmaCompact {y | P x y}) :
    ∃ s : X → X, delta (fun x y => s x = y) ∧ ∀ x, P x (s x) := by
  obtain ⟨U,hu,eu⟩ := section_tree h.1
  obtain ⟨V,hv,ev⟩ := section_tree h.2
  obtain ⟨f,hf,d⟩ := index_viable hu hv
    (fun x => (nonempty_test (eu x) (ev x) (g x).2).mp (g x).1)
  choose R hr using fun x => rules_exist (d x).1
  have t (x) := safe_allowed (d x).1 (hr x)
  choose s hs hh using fun x => choose_path (t x) ((d x).2 _ (hr x))
  refine ⟨s,graph_delta ?_,fun x => avoid_complement (S := {y | P x y}) (ev x) (t x) (hs x)⟩
  have a := A.eval hf (s := fun x i n => ∃ y, states U V x (decodeD n)
    (TypicalConstantSelection.bit y) ∧ Digit (TypicalConstantSelection.bit y) i) (state_test hu hv)
  refine a.iff fun x i => Iff.trans ?_ (digit_spec (hh x) i)
  constructor
  · rintro ⟨y,p,q⟩
    rw [rules_unique (d x).1 p (hr x)] at q
    exact q
  intro k
  obtain ⟨y,e⟩ := bit_encoding (R x)
  exact ⟨y,by rw [e]; exact ⟨hr x,k⟩⟩

end
end RealTests
end IU922
