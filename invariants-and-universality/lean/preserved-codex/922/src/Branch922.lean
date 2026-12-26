import MassChoice922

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

variable {V : X → S → Prop}

def Leftmost (V : X → S → Prop) (x z : X) :=
  ∀ n, V x (pref z n ++ [z n]) ∧ ∀ j, z n ≤ j ∨ ¬V x (pref z n ++ [j])

theorem branch_exists (x : X) (h : V x []) (step : ∀ s, V x s → ∃ d, V x (s ++ [d])) :
    ∃ z, (∀ n, V x (pref z n)) ∧ Leftmost V x z := by
  classical
  let r := fun s t => ∃ d, (V x (s ++ [d]) ∧ ∀ j, d ≤ j ∨ ¬V x (s ++ [j])) ∧ t = s ++ [d]
  have g (s) (e : V x s) : ∃ t, V x t ∧ r s t := by
    have a := step _ e
    exact ⟨_,Nat.find_spec a,Nat.find a,⟨Nat.find_spec a,fun j =>
      or_iff_not_imp_left.mpr fun z => Nat.find_min a (lt_of_not_ge z)⟩,rfl⟩
  obtain ⟨f,hf,m,l⟩ := TypicalConstantSelection.follow h g
  choose z hz eq using l
  have e (n) : f n = pref z n := by
    induction n with
    | zero => exact hf
    | succ n ih => rw [eq,ih]; simp [pref,List.range_succ]
  exact ⟨z,fun n => e n ▸ m n,fun n => e n ▸ hz n⟩

theorem branch_unique {x y z} (h : Leftmost V x y) (g : Leftmost V x z) : y = z := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have a : pref y n = pref z n := TypicalConstantSelection.pref_eq.mpr ih
    have f := h n
    rw [a] at f
    exact le_antisymm ((f.2 _).resolve_right (not_not.mpr (g n).1))
      (((g n).2 _).resolve_right (not_not.mpr f.1))

theorem branch_test (h : Dual V) : Simple (fun u => Leftmost V (left ∘ u) (right ∘ u)) := by
  have y := (tape_fn 0).map pr.to_comp
  have m {α : Type} [Primcodable α] {n : α → ℕ} (hn : Computable n)
      {j : X → α → ℕ} (hj : Fn (fun r => j (data r))) :
      Fn (fun r i => pref (right ∘ data r) (n i) ++ [j (data r) i]) := by
    simp only [pref_word]
    exact ((IU923.word_fn y).sub hn).map₂ (hj.map
      (list_cons.comp Computable.id (const []))) list_append
  apply A.all
  apply A.and
  · exact h.1.pull (f := fun u _ => left ∘ u)
      (i := fun u (i : ℕ × ℕ) => pref (right ∘ u) i.2 ++ [right (u i.2)])
      (((tape_fn 0).map pl.to_comp).sub snd)
      (m snd (j := fun u (i : ℕ × ℕ) => right (u i.2)) (y.sub snd))
  apply A.all
  apply A.or
  · exact A.ar (Numerical.fn_le (y.sub (snd.comp fst)) (.lift snd))
  exact h.2.pull (f := fun u _ => left ∘ u)
    (i := fun u (i : (ℕ × ℕ) × ℕ) => pref (right ∘ u) i.1.2 ++ [i.2])
    (((tape_fn 0).map pl.to_comp).sub snd)
    (m (snd.comp fst) (j := fun _ (i : (ℕ × ℕ) × ℕ) => i.2) (.lift snd))

def output (z : X) := right ∘ left ∘ z

theorem branch_delta (h : Dual V) {f : X → X} (hf : ∀ x, Leftmost V x (f x)) :
    delta (fun x y => output (f x) = y) := by
  have g : A (fun x (p : ℕ × ℕ) => ∃ z, Leftmost V x z ∧ output z p.1 = p.2) := by
    apply A.witness
    apply (A.sub (branch_test h) (const 0)).and
    exact A.ar ((((((tape_fn 0).map pr.to_comp).map pl.to_comp).map pr.to_comp).sub fst).eq
      (.lift snd))
  exact graph_delta (s := fun x => output (f x)) (g.iff fun x i =>
    ⟨fun ⟨_,v,e⟩ => by rw [branch_unique (hf x) v]; exact e,fun e => ⟨_,hf x,e⟩⟩)

end
end RealTests
end IU922
