import IU841Selection
open FirstOrder IU841
universe u
set_option maxHeartbeats 900000

/-- Audit of argument packaging, with the conjunction of first-order
axioms expanded. This is an equivalence of statements only. -/
theorem literalScope {M : Type u} [Nonempty M] [Language.graph.Structure M]
    (z o b w C Y q κ O I : M) :
    let d : Data M := ⟨z,o,b,w,C,Y,q,O,I⟩
    let U := (Set.univ : Set M)
    let ZF :=
      (∀ a b : M, (∀ x, E x a ↔ E x b) → a = b) ∧
      spec z (fun _ => False) ∧ sc z o ∧ sc o b ∧
      (∀ x y : M, ∃ a, up x y a) ∧
      (∀ a : M, ∃ b, spec b (fun x => ∃ t, E t a ∧ E x t)) ∧
      (∀ a : M, ∃ b, spec b (fun x => sub x a)) ∧
      d.indSet w ∧ (∀ a, d.indSet a → sub w a) ∧
      (∀ a : M, (∃ x, E x a) →
        ∃ x, E x a ∧ ∀ t, E t x → ¬ E t a) ∧
      (∀ P : Set M, U.Definable₁ Language.graph P →
        ∀ a, ∃ b, spec b (fun x => E x a ∧ x ∈ P)) ∧
      (∀ P : Set (M × M), U.Definable₂ Language.graph P →
        ∀ a, (∀ x, E x a → ∃! y, (x,y) ∈ P) →
          ∃ b, spec b (fun y => ∃ x, E x a ∧ (x,y) ∈ P))
    Statement z o b w C Y q κ O I ↔
    (ZF → d.AD → spec C (fn d.N (el b)) →
      d.num O → (∀ n, d.N n → ap O n z) → d.eps z I →
      fn (el C) (el Y) q →
      (∀ y, E y Y → (∃ x, ap q x y) ∧
        ∃ f, fn (fun x => ap q x y) d.N f ∧
          ∀ x t n, ap f x n → ap f t n → x = t) →
      d.prob Y κ →
      ∃ L T D Z, d.fair L ∧ d.test L T ∧ sub D Y ∧ d.bor Z ∧ ap L Z O ∧
        d.result L T D Z κ ∧
        ∀ η, d.prob Y η → (∀ a, ap κ a O → ap η a O) → d.result L T D Z η) := by
  intro d U ZF
  constructor
  · rintro h ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂⟩ ad c o' hd unit' hq f hk
    exact h ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂⟩,ad,c,o',hd,unit',hq,f,hk⟩
  · rintro h ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂⟩,ad,c,o',hd,unit',hq,f,hk⟩
    exact h ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂⟩ ad c o' hd unit' hq f hk

#print axioms literalScope
