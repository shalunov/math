import Query922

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

open IU923.Support (accept)

theorem large_selector {T : Set X → Prop} (hq : Quantifier T)
    (hm : ∀ A B, A ⊆ B → T A → T B)
    (hn : ∀ A, T A → A.Nonempty)
    (hu : ∀ A : ℕ → Set X, T (⋃ i, A i) → ∃ i, T (A i))
    {P : X → X → Prop} (h : delta P) (g : ∀ x, T {y | P x y}) :
    ∃ s : X → X, delta (fun x y => s x = y) ∧ ∀ x, P x (s x) := by
  let L := {z : X | P (left ∘ z) (right ∘ z)}
  have p : IU923.light id (fun z => z ∈ L) :=
    ⟨Simple.proj (an_simple (read_pair h.1)),Simple.proj (an_simple (read_pair h.2))⟩
  obtain ⟨G,c,pg,ug,e⟩ := IU923.unique_full_graph (A := L) p
  let V := fun x s => T (nodeSet G x s)
  have d : Dual V := node_dual hq pg ug
  have start (x) : V x [] := by
    apply hm _ _ _ (g x)
    intro y hy
    obtain ⟨w,hw⟩ := (ug (zip x y)).exists
    refine node_iff.mpr ⟨w,hw,(e _ _ hw).mp ?_,rfl⟩
    simpa only [L,Set.mem_ofPred_eq,Function.comp_def,left,right,zip,unpair_pair] using hy
  have step (x s) (a : V x s) : ∃ i, V x (s ++ [i]) :=
    hu _ (hm _ _ (node_children _ _ _) a)
  choose z hz hf using fun x => branch_exists x (start x) (step x)
  refine ⟨fun x => output (z x),branch_delta d hf,fun x => ?_⟩
  obtain ⟨b,f⟩ := node_path (G := G) (x := x) (z := z x) c (fun n => hn _ (hz x n))
  have l : P (left ∘ left ∘ z x) (output (z x)) := (e _ _ b.1).mpr b.2
  rw [f] at l
  exact l

theorem ordinary_selector {P : X → X → Prop} (h : delta P) (g : good P) :
    ∃ s : X → X, delta (fun x y => s x = y) ∧ ∀ x, P x (s x) := by
  rcases g with ⟨μ,hμ,a⟩|a|a
  · apply large_selector (measure_quantifier hμ) (fun _ _ k b => b.trans_le (measure_mono k))
      (fun _ b => nonempty_of_measure_ne_zero b.ne') _ h a
    intro S b
    by_contra u
    exact b.ne' (measure_iUnion_null fun i => not_ne_iff.mp fun v => u ⟨i,pos_iff_ne_zero.mpr v⟩)
  · apply large_selector category_quantifier (fun _ _ k b m => b (m.mono k))
      (fun _ => nonempty_of_not_isMeagre) _ h a
    exact fun S b => by_contra fun u => b (isMeagre_iUnion fun i =>
      of_not_not fun v => u ⟨i,v⟩)
  exact compact_selector h a

end
end RealTests
end IU922
