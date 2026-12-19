module
public import Boxes
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {n k : ℕ} {V : Set (Point n)} {R : Point n → Prop}

/-- The entire additive curve is allowed (k = 0), as are additional
character constraints after specialization. -/
def Modeled (V : Set (Point n)) : Prop :=
  ∃ (k : ℕ) (A : Rows k n) (v : Vec k) (X : Type) (_ : TopologicalSpace X),
    CompactSpace X ∧ T1Space X ∧ PreconnectedSpace X ∧ Nonempty (LaurentModel X V A v)

def Abundant (V : Set (Point n)) (E : Point n → Prop) :=
  Modeled V ∧ ∀ (k : ℕ) (A : Rows k n) (v : Vec k) (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T1Space X] [PreconnectedSpace X] (L : LaurentModel X V A v),
    ∃ (M : ℕ) (δ : ℝ), 0 < M ∧ 0 < δ ∧ ∀ H : ℝ, ∃ B : ℝ, H ≤ B ∧
      ∃ s : Finset (Vec n), δ*B ≤ s.card ∧
        ∀ x ∈ s, InBox L.row M B x ∧ graph x ∈ V ∧ addMap A x = v ∧ E (graph x)

theorem abundant_of_all {E : Point n → Prop} (hm : Modeled V)
    (h : ∀ x, graph x ∈ V → E (graph x)) : Abundant V E := by
  refine ⟨hm,?_⟩
  intro k A v X _ _ _ _ L
  obtain ⟨M,δ,hM,hδ,hb⟩ := L.boxes
  refine ⟨M,δ,hM,hδ,fun H => ?_⟩
  obtain ⟨B,hl,s,hs,he⟩ := hb H
  exact ⟨B,hl,s,hs,fun x hx => ⟨(he x hx).1,(he x hx).2.1,
    (he x hx).2.2,h x (he x hx).2.1⟩⟩

theorem Abundant.witness {E : Point n → Prop} (h : Abundant V E) :
    ∃ x, graph x ∈ V ∧ E (graph x) := by
  obtain ⟨k,A,v,X,t,hc,h₁,h₂,⟨L⟩⟩ := h.1
  obtain ⟨M,δ,_,hp,hb⟩ := h.2 k A v X L
  obtain ⟨B,hB,s,hs,he⟩ := hb 1
  have hp' : 0 < (s.card : ℝ) := (mul_pos hp (zero_lt_one.trans_le hB)).trans_le hs
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by exact_mod_cast hp')
  exact ⟨x,(he x hx).2.1,(he x hx).2.2.2⟩

theorem Modeled.hit (hm : Modeled V) : Hit V := by
  obtain ⟨x,hx,_⟩ := (abundant_of_all (E := fun _ => True) hm (fun _ _ => trivial)).witness
  exact ⟨x,hx⟩

def above (V : Set (Point n)) (A : Rows k n) (p : Point k) :=
  {q ∈ V | pairMap A q = p}

def Excluded (R : Point n → Prop) (f : (Coord n → ℂ) → ℂ) (p : Point n) :=
  ¬ R p ∧ f (coords p) = 0

theorem excluded_all {f : (Coord n → ℂ) → ℂ} (hf : Principal V R f)
    (h : ¬Served V R) (x : Vec n) (hx : graph x ∈ V) : Excluded R f (graph x) := by
  have hn : ¬R (graph x) := fun he => h ⟨x,hx,he⟩
  exact ⟨hn,by_contra fun he => hn (hf.2.2 _ hx he)⟩

/-- The specialized rows can include long accidental relations.
The first alternative is failure of the base model, the second
counts failures of specialization, and the last counts exclusions
in an actual fiber over a graph point. -/
def RelativeBlock (V : Set (Point n)) (A : Rows k n) (R : Point n → Prop)
    (f : (Coord n → ℂ) → ℂ) :=
  ¬Modeled (imageClosure V A) ∨
    Abundant (imageClosure V A) (fun p => ¬Modeled (above V A p)) ∨
    ∃ u : Vec k, graph u ∈ imageClosure V A ∧
      Abundant (above V A (graph u)) (Excluded R f)

theorem relative_block (A : Rows k n) {f : (Coord n → ℂ) → ℂ} (hf : Principal V R f)
    (h : ¬Served V R) : RelativeBlock V A R f := by
  by_cases hm : Modeled (imageClosure V A)
  · right
    by_cases hs : ∃ u : Vec k, graph u ∈ imageClosure V A ∧ Modeled (above V A (graph u))
    · obtain ⟨u,hu,ht⟩ := hs
      exact Or.inr ⟨u,hu,abundant_of_all ht fun x hx => excluded_all hf h x hx.1⟩
    · exact Or.inl (abundant_of_all hm fun u hu h' => hs ⟨u,hu,h'⟩)
  · exact Or.inl hm

theorem root_curve_gap (h : ¬Hit V) : ¬Modeled V := fun hm => h hm.hit

theorem root_relative_gap (A : Rows k n) (h : ¬Hit V) (hm : Modeled (imageClosure V A)) :
    Abundant (imageClosure V A) (fun p => ¬Modeled (above V A p)) := by
  apply abundant_of_all hm
  intro u _ h'
  obtain ⟨x,hx⟩ := h'.hit
  exact h ⟨x,hx.1⟩
end EAC.ResultI
end
