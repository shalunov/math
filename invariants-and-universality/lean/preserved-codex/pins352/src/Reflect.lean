import Global

open Set Filter Function Cardinal
open scoped Classical
namespace Pins
universe u x

/-- Countably many witnesses per ordered pair suffice to retain a
product test when both factors are restricted to the same suborder. -/
theorem square_trace {P : Type u} [Preorder P] {g : Path (P × P) → Prop}
    (hg : ∀ᶠ a in gen (P × P), g a) :
    ∃ d : P → P → Set P, (∀ p q, (d p q).Countable) ∧
      ∀ M : Set P, (∀ p ∈ M, ∀ q ∈ M, d p q ⊆ M) →
      ∀ᶠ a in gen (M × M), g (a.fst.up.pair a.snd.up) := by
  obtain ⟨D,hD,hd⟩ := gen_iff.mp hg
  choose w hw hw' using fun i => (hD i).2
  let d (p q : P) :=
    range (fun i => (w i (p,q)).1) ∪ range (fun i => (w i (p,q)).2)
  refine ⟨d,fun _ _ => (countable_range _).union (countable_range _),?_⟩
  intro M closed
  let e (z : M × M) := (z.1.val,z.2.val)
  refine gen_iff.mpr ⟨fun i => e ⁻¹' D i,?_,fun a ha => hd _ ha⟩
  intro i
  refine ⟨fun _ _ le mem => (hD i).1 le mem,?_⟩
  rintro ⟨p,q⟩
  have keep := closed p.val p.property q.val q.property
  exact ⟨(⟨_,keep (Or.inl (mem_range_self i))⟩,⟨_,keep (Or.inr (mem_range_self i))⟩),
    hw i (p.val,q.val),hw' i (p.val,q.val)⟩

variable {X : Type x} [MeasurableSpace X] [StandardBorelSpace X] {F : Setoid X}

/-- An excluded presentation can be shrunk to size μ and still be
excluded from every member of a μ-sized family of small presentations. -/
theorem reflect_avoiding (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    {I : Type u} (s : I → Virtual.{u,x} F)
    {μ : Cardinal.{u}} (hk : ℵ₀ ≤ μ) (hi : #I ≤ μ) (size : ∀ i, #(s i).P ≤ μ)
    (a : Virtual.{u,x} F) (avoid : ∀ i, ¬ Eqv F a.t (s i).t) :
    ∃ b : Virtual.{u,x} F, #b.P ≤ μ ∧ ∀ i, ¬ Eqv F b.t (s i).t := by
  obtain ⟨d,sd,td⟩ := a.name.trace
  obtain ⟨e,se,te⟩ := square_trace a.stable
  choose f sf tf using fun i => product_trace hk (size i)
    (virtual_disjoint mF (a := a) (b := s i) (avoid i))
  let bank (p q : a.P) := (d p ∪ e p q) ∪ ⋃ i, f i p
  have small (p q : a.P) : #(bank p q) ≤ μ := by
    have left := (le_aleph0_iff_set_countable.mpr ((sd p).union (se p q))).trans hk
    have right := small_union hk (fun i => f i p) (Cardinal.lift_le.mpr hi) (fun i => sf i p)
    exact (mk_union_le _ _).trans ((add_le_add left right).trans_eq (add_eq_self hk))
  obtain ⟨M,ne,hM,cl⟩ := close_small μ hk bank small
  let b : Virtual.{u,x} F :=
    { P := M
      ne := ne.to_subtype
      t := fun z => a.t z.up
      name := td M fun p hp _ h => cl p hp p hp (Or.inl (Or.inl h))
      stable := te M fun p hp q hq _ h => cl p hp q hq (Or.inl (Or.inr h)) }
  refine ⟨b,hM,?_⟩
  intro i equ
  have h := tf i M fun p hp _ hx => cl p hp p hp (Or.inr (mem_iUnion.mpr ⟨i,hx⟩))
  let _ : Nonempty M := ne.to_subtype
  obtain ⟨_,match',bad⟩ := (equ.and h).exists
  exact bad match'

/-- A μ-sized list covering the virtual classes need not itself consist
of small presentations. Use one small presentation of each listed class
that has one, and reflect any purported exception against this family. -/
theorem support_reflect (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    {I : Type u} (s : I → Virtual.{u,x} F) (total : ∀ a : Virtual.{u,x} F, ∃ i, Eqv F a.t (s i).t)
    {μ : Cardinal.{u}} (hk : ℵ₀ ≤ μ) (hi : #I ≤ μ) : Supports μ F := by
  let J : Set I := {i | ∃ b : Virtual.{u,x} F, #b.P ≤ μ ∧ Eqv F b.t (s i).t}
  have small : #J ≤ μ := (mk_le_of_injective (@Subtype.val_injective I J)).trans hi
  choose r card er using fun i : J =>
    (show ∃ b : Virtual.{u,x} F, #b.P ≤ μ ∧ Eqv F b.t (s i.val).t from i.property)
  intro P inst ne t ht h
  let a : Virtual.{u,x} F := ⟨P,t,ht,h⟩
  by_cases hit : ∃ i, Eqv F a.t (r i).t
  · obtain ⟨i,e⟩ := hit
    exact ⟨(r i).P,(r i).ord,(r i).ne,card i,(r i).t,(r i).name,(r i).stable,e⟩
  obtain ⟨b,sb,avoid⟩ := reflect_avoiding mF r hk small card a
    (fun i h => hit ⟨i,h⟩)
  obtain ⟨i,eq⟩ := total b
  let j : J := ⟨i,b,sb,eq⟩
  exact (avoid j (virtual_trans mF (a := b) (b := s i) (c := r j) eq (er j).flip)).elim

end Pins
#print axioms Pins.square_trace
#print axioms Pins.reflect_avoiding
#print axioms Pins.support_reflect
