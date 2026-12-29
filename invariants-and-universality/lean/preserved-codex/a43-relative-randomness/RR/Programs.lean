import RR.Enumeration

open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport Finset
namespace RR.Enum
noncomputable section
open scoped Classical
variable {O : Set (ℕ →. ℕ)} {I : Type}

theorem semi_const (P : Prop) : Semi O (fun _ => P) :=
  semi_check (ActualTotalRecursiveIn.const (flag P))

theorem semi_disj (s : Finset I) (P : I → ℕ → Prop) (h : ∀ i, Semi O (P i)) :
    Semi O (fun n => ∃ i ∈ s, P i n) := by
  induction s using Finset.induction_on with
  | empty => simpa using (semi_const (O:=O) False)
  | insert a s _ ih => simpa using (h a).or ih

theorem semi_conj (s : Finset I) (P : I → ℕ → Prop) (h : ∀ i, Semi O (P i)) :
    Semi O (fun n => ∀ i ∈ s, P i n) := by
  induction s using Finset.induction_on with
  | empty => simpa using (semi_const (O:=O) True)
  | insert a s _ ih => simpa using (h a).and ih

variable [Fintype I]
theorem vote_op {L : I → Record → Record} (h : ∀ i, Operator (L i)) (p : ℕ → Prop)
    (mono : ∀ {a b}, a ≤ b → p a → p b) :
    Operator (fun x => {k | p (votes (fun i => L i x) k)}) := by
  constructor
  · intro k x hx
    let s := univ.filter (fun i => k ∈ L i x)
    obtain ⟨w,hw,hw'⟩ := finite_witness (P:=fun i y => k ∈ L i y) s
      (fun i => (h i).1 k) x (fun _ hi => (mem_filter.mp hi).2)
    exact ⟨w,hw,fun y hy => mono (card_le_card (s:=s)
      (t:=univ.filter (fun i => k ∈ L i y)) (fun j hj =>
        mem_filter.mpr ⟨mem_univ _,hw' y hy j hj⟩)) hx⟩
  intro O A u
  let P (i : I) (n : ℕ) := n.unpair.2 ∈ L i (A n.unpair.1)
  have g (i : I) : Semi O (P i) := (h i).2 O _ u
  let s := univ.powerset.filter (fun w : Finset I => p w.card)
  apply (semi_disj s (fun w n => ∀ i ∈ w, P i n) (fun w => semi_conj w P g)).congr
  intro n
  let B := univ.filter (fun i => P i n)
  change (∃ w ∈ s, ∀ i ∈ w, P i n) ↔ p B.card
  constructor
  · rintro ⟨w,hw,t⟩
    exact mono (card_le_card (show w ⊆ B from
      fun i hi => mem_filter.mpr ⟨mem_univ _,t i hi⟩)) (mem_filter.mp hw).2
  intro t
  exact ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ B),t⟩,fun _ hi => (mem_filter.mp hi).2⟩

theorem threshold_op {L : I → Record → Record} (h : ∀ i, Operator (L i)) (m j : ℕ) :
    Operator (fun x => threshold m j (fun i => L i x)) :=
  vote_op h (fun n => 5*m+j < n) fun le lt => lt_of_lt_of_le lt le

variable {X S : Type}
theorem word_op (a : Atlas X S I)
    (enter : ∀ i, Operator (a.enter i)) (exit : ∀ s i, Operator (a.exit s i))
    (g : List S) : Operator (a.transport g) := by
  induction g with
  | nil =>
    change Operator (fun x : Record => x)
    exact ⟨fun k _ h => ⟨{k},by simpa using h,fun _ u => u (by simp)⟩,fun _ _ h => h⟩
  | cons s g ih =>
    exact vote_op (fun i => (exit s i).comp (ih.comp (enter i)))
      (fun n => Fintype.card I < 2*n) (by intro u v h t; omega)

/-- For each word one list works at every pair of good endpoints. -/
theorem word_list (a : Atlas X S I)
    (enter : ∀ i, Operator (a.enter i)) (exit : ∀ s i, Operator (a.exit s i))
    (g : List S) : ∃ F, Listed F ∧ ∀ x ∈ a.C, a.act g x ∈ a.C → F (a.h x) = a.h (a.act g x) :=
  ⟨_,(listed_iff _).mpr (word_op a enter exit g),a.two_endpoints g⟩

end
end RR.Enum
