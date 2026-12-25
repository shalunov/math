import HostApprox
import HostUniformRank
import HostBackForth

open Set Function MeasureTheory
open scoped Classical

namespace InvariantsUniversality.HomogeneousHost.Scott

private theorem fair_cons {a : Node} (f : Fair a) {i j : ℕ}
    (next : if a.length % 2 = 0 then a.length / 2 = i else a.length / 2 = j) :
    Fair ((i,j)::a) := by
  intro n hn
  simp only [List.length_cons] at hn
  rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | rfl
  · specialize f n h
    simp only [List.map_cons, List.mem_cons]
    by_cases he : n % 2 = 0 <;> simp only [he, ite_true, ite_false] at f ⊢ <;> exact Or.inr f
  · simp only [List.map_cons, List.mem_cons]
    by_cases he : a.length % 2 = 0 <;> simp only [he, ite_true, ite_false] at next ⊢ <;> exact Or.inl next

private theorem extend {I : Type*} [LinearOrder I] [WellFoundedLT I]
    {M N : Diagram} {a : Node} {i j : I} (lt : j < i) (f : Fair a)
    (h : Approx i M (a.map Prod.fst) N (a.map Prod.snd)) :
    ∃ b : Node, Step M N b a ∧ Fair b ∧ Approx j M (b.map Prod.fst) N (b.map Prod.snd) := by
  rw [approx_eq] at h
  suffices ∃ x y : ℕ, Fair ((x,y)::a) ∧ Approx j M (x::a.map Prod.fst) N (y::a.map Prod.snd) by
    obtain ⟨x,y,hf,hxy⟩ := this
    exact ⟨_, ⟨x,y,rfl,hf,by rw [approx_eq] at hxy; exact hxy.1⟩, hf, hxy⟩
  by_cases even : a.length % 2 = 0
  · obtain ⟨y,hy⟩ := (h.2 ⟨j,lt⟩).1 (a.length/2)
    exact ⟨a.length/2, y, fair_cons f (by simp [even]), hy⟩
  · obtain ⟨x,hx⟩ := (h.2 ⟨j,lt⟩).2 (a.length/2)
    exact ⟨x, a.length/2, fair_cons f (by simp [even]), hx⟩

/-- At a nonisomorphic pair no approximation above the rank of a fair node
    can hold at it. The next approximation uses the parent's rank. -/
private theorem rank_obstruction {I : Type*} [LinearOrder I] [WellFoundedLT I]
    {M N : Diagram} (r : Node → I) (hr : ∀ a b, Step M N a b → r a < r b)
    (i : I) (a : Node) (lo : r a < i) (f : Fair a) :
    ¬ Approx i M (a.map Prod.fst) N (a.map Prod.snd) := by
  induction i using WellFoundedLT.induction generalizing a with
  | ind i ih =>
    intro h
    obtain ⟨b,hb,fb,ab⟩ := extend lo f h
    exact ih (r a) lo b (hr b a hb) fb ab

variable {X : Type*} [MeasurableSpace X]

theorem step_borel {M N : X → Diagram} (m : Measurable M) (n : Measurable N)
    (a b : Node) : MeasurableSet {x | Step (M x) (N x) a b} :=
  exB fun i => exB fun j => (constB (Y:=X) (a = (i,j)::b)).inter
    ((constB (Y:=X) (Fair a)).inter (atomic_borel m n _ _))

private theorem topWF {J : Type*} [LinearOrder J] [WellFoundedLT J] :
    WellFoundedLT (WithTop J) := by
  have aux (a : J) : Acc (· < ·) (a : WithTop J) := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      constructor
      intro b hb
      obtain ⟨c,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_lt_of_le hb le_top))
      exact ih c (WithTop.coe_lt_coe.mp hb)
  refine ⟨fun a => ?_⟩
  constructor
  intro b hb
  obtain ⟨c,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_lt_of_le hb le_top))
  exact aux c

/-- Borelness bounds the search simultaneously at every inequivalent pair.
    A last index above all ranks also deals with a rank-zero root. -/
theorem layers [StandardBorelSpace X] (E : Setoid X)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
    {M : X → Diagram} (m : Measurable M)
    (c : ∀ x y, E.r x y ↔ Isomorphic (M x) (M y)) :
    ∃ κ : Set Ordinal.{0}, ∃ _ : Countable κ, ∃ _ : WellFoundedLT (WithTop κ),
      ∀ x y, E.r x y ↔ ∀ i : WithTop κ, leLayer M i x y ∧ leLayer M i y x := by
  let Y := {p : X × X | E.r p.1 p.2}ᶜ
  let : StandardBorelSpace Y := mE.compl.standardBorel
  let R (p : Y) := Step (M p.val.1) (M p.val.2)
  have mr (a b : Node) : MeasurableSet {p : Y | R p a b} :=
    step_borel (m.comp (measurable_fst.comp measurable_subtype_coe))
      (m.comp (measurable_snd.comp measurable_subtype_coe)) a b
  have wf (p : Y) : WellFounded (R p) := step_wf (fun h => p.property ((c _ _).mpr h))
  obtain ⟨κ, hk, rank⟩ := countable_uniform_rank R mr wf List.length
    (by rintro p a b ⟨i,j,rfl,_⟩; rfl)
  let : Countable κ := hk.to_subtype
  let : WellFoundedLT (WithTop κ) := topWF
  refine ⟨κ, inferInstance, inferInstance, fun x y => ⟨fun h i => ?_, fun h => ?_⟩⟩
  · obtain ⟨e,he⟩ := (c _ _).mp h
    obtain ⟨d,hd⟩ := (c _ _).mp (E.symm h)
    exact ⟨fun u => ⟨_, approx_iso i e he u⟩, fun v => ⟨_, approx_iso i d hd v⟩⟩
  · by_contra ne
    obtain ⟨r,hr⟩ := rank ⟨(x,y), ne⟩
    obtain ⟨v,hv⟩ := (h ⊤).1 []
    have len : v.length = 0 := by
      rw [approx_eq] at hv
      exact (hv.1 (.inl 0)).mp rfl
    have eq := List.length_eq_zero_iff.mp len
    subst v
    exact rank_obstruction (M:=M x) (N:=M y) (fun a => (r a : WithTop κ))
      (fun a b s => WithTop.coe_lt_coe.mpr (hr a b s)) ⊤ [] (WithTop.coe_lt_top _)
      (by simp [Fair]) hv

#print axioms layers

end InvariantsUniversality.HomogeneousHost.Scott
