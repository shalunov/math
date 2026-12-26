import TensorChartUnique1636

/-! Bitwise measurability for variable real names and finite products.
Tests use the original named Borel operations, with countable unions
and intersections, and allow arbitrary Borel substitutions. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary.Chart
open Steps IU1632 IU1633 RealCount
open scoped Classical
abbrev Args (A U : Type) := U → RealName A
variable {A U I M : Type} [CompleteBooleanAlgebra A] {p q : A}
  {s : Sheet} {x : Args A U → Page A I} {y : Args A U → Page A M}

def BR (z : Args A U → RealName A) : Prop := ∀ n, Borel fun w => z w n
def BP (x : Args A U → Page A I) : Prop := ∀ i d, BR fun w => x w i d

theorem substitute {T : IU1633.Test A I} (ht : Borel T)
    (f : Args A U → Args A I) (hf : ∀ i, BR fun w => f w i) :
    Borel (fun w => T (f w)) := by
  induction ht with
  | const => exact Borel.const _
  | coord i n => exact hf i n
  | neg _ ih => exact ih.neg
  | union _ _ ih => exact Borel.union _ ih

theorem borel_join {f g : IU1633.Test A U} (hf : Borel f) (hg : Borel g) :
    Borel (fun w => f w ⊔ g w) := by
  simpa only [compl_inf,compl_compl] using (hf.neg.inf hg.neg).neg

theorem borel_holds {z : Args A U → RealName A} (hz : BR z) (c : Cell) :
    Borel (fun w => holds (z w) c) := by
  refine Borel.inter (fun a : c => fun w => lit (z w a.val.1) a.val.2) fun a => ?_
  unfold lit
  split
  · exact hz _
  exact (hz _).neg

theorem BP.inside_test (hx : BP x) (i : I) (n : ℕ) :
    Borel (fun w => inside (x w i) n) :=
  (borel_holds (hx i 0) _).inf (borel_holds (hx i 1) _)

theorem BP.alone_test [Countable I] (hx : BP x) (i : I) (n : ℕ) :
    Borel (fun w => alone (x w) i n) :=
  (hx.inside_test i n).inf (Borel.inter (fun j : {j : I // j ≠ i} =>
    fun w => (inside (x w j) n)ᶜ) fun j => (hx.inside_test j n).neg)

theorem BP.domain_test {x : Args A U → Page A s} (hx : BP x) :
    Borel (fun w => domain (x w)) :=
  Borel.inter (fun i : s => fun w => first (x w) i i.val) fun i =>
    (hx.alone_test i i.val).inf (Borel.inter (fun j : Fin i.val =>
      fun w => (alone (x w) i j)ᶜ) fun j => (hx.alone_test i j).neg)

theorem imp_bits {x y : A} : p ≤ (x ⊓ yᶜ)ᶜ ↔ p ⊓ x ≤ y := by
  rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le,← inf_assoc,
    ← disjoint_iff_inf_le,← le_compl_iff_disjoint_right,compl_compl]

theorem real_bits (x y : RealName A) :
    coincide x y = ⨅ n, (x n ⊓ (y n)ᶜ)ᶜ ⊓ (y n ⊓ (x n)ᶜ)ᶜ := by
  refine eq_of_forall_le_iff fun b => ?_
  rw [below,le_iInf_iff]
  apply forall_congr'
  intro n
  rw [le_inf_iff,imp_bits,imp_bits]
  exact ⟨fun e => ⟨e.le.trans inf_le_right,e.ge.trans inf_le_right⟩,
    fun h => le_antisymm (le_inf inf_le_left h.1) (le_inf inf_le_left h.2)⟩

theorem borel_coincide {z w : Args A U → RealName A} (hz : BR z) (hw : BR w) :
    Borel (fun t => coincide (z t) (w t)) := by
  simp only [real_bits]
  exact Borel.inter _ fun n => ((hz n).inf (hw n).neg).neg.inf ((hw n).inf (hz n).neg).neg

def BY (v : Args A U → Y A) : Prop := BR fun w => bits (v w)
theorem BY.add {a b : Args A U → Y A} (ha : BY a) (hb : BY b) :
    BY (fun t => a t + b t) := by
  intro n
  simp only [bits,Pi.add_apply,ofBoolRing_add,symmDiff_eq]
  exact borel_join ((ha n).inf (hb n).neg) ((hb n).inf (ha n).neg)

theorem sum_bits [Fintype I] {f : Args A U → I → Y A}
    (hf : ∀ i, BY (fun t => f t i)) : BY (fun t => ∑ i, f t i) := by
  suffices ∀ s : Finset I, BY (fun t => ∑ i ∈ s, f t i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ => Borel.const ⊥
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

def tensor [Fintype I] [Fintype M] (F : Operation A (Fin 2))
    (a : Page A I) (b : Page A M) : Y A :=
  ∑ i, ∑ j, asY (F.run (duo (a i 1) (b j 1)))

theorem borel_tensor [Fintype I] [Fintype M] (F : Operation A (Fin 2)) (hx : BP x) (hy : BP y) :
    BY (fun t => tensor F (x t) (y t)) := by
  unfold tensor
  refine sum_bits (fun i => sum_bits fun j n => ?_)
  exact substitute (F.borel n) (fun t => duo (x t i 1) (y t j 1)) (by
    intro k
    fin_cases k
    · exact hx i 1
    exact hy j 1)

theorem borel_output {a b : Args A U → RealName A} (ha : BR a) (hb : BR b) :
    BY (fun t => asY (a t) + asY (b t)) :=
  BY.add (a := fun t => asY (a t)) (b := fun t => asY (b t)) ha hb

end IU.Model1636.Hosts.Binary.Chart
