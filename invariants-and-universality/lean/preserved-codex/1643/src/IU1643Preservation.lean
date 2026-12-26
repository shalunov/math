import IU1643Raw

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL
variable {D : Book} {M : Set V} {G : Set P} {n : ℕ}

def entry (x : L n) (y : L (n+1)) := ZFSet.pair (encode _ x) (encode _ y)
def Conflict (D : Book) (R : V) (n : ℕ) (p : P) :=
  ∃ (x : L n) (y z : L (n+1)), y ≠ z ∧ On D R (entry x y) p ∧ On D R (entry x z) p
def Safe (D : Book) (R : V) (n : ℕ) (p : P) :=
  ∀ q, Ext D ⊤ q p → ¬Conflict D R n q
def Resolve (D : Book) (R : V) (n : ℕ) : Set P :=
  {p | Conflict D R n p ∨ Safe D R n p}

theorem resolve_dense (D : Book) (R : V) (n : ℕ) (p : P) :
    ∃ q, Ext D ⊤ q p ∧ q ∈ Resolve D R n := by
  by_cases h : Safe D R n p
  · exact ⟨p,refl ..,Or.inr h⟩
  unfold Safe at h
  push Not at h
  obtain ⟨q,e,w⟩ := h
  exact ⟨q,e,Or.inl w⟩

theorem missing {p : P} {R : V} (h : Safe D R n p) :
    ∃ y : L (n+1), ∀ x : L n, ¬Can D R (entry x y) p := by
  let B (x : L n) : Set (L (n+1)) := {y | Can D R (entry x y) p}
  have small (x : L n) : #(B x) ≤ ℵ₀ := by
    have poss (y : B x) : ∃ q, Ext D ⊤ q p ∧ On D R (entry x y.val) q := y.property
    choose r a b using poss
    have diff (y z : B x) (c : Compatible D (r y) (r z)) : y = z := by
      obtain ⟨s,hy,hz⟩ := c
      obtain ⟨u,e,w⟩ := b y
      obtain ⟨v,f,t⟩ := b z
      exact Subtype.ext (by
        by_contra ne
        exact h s (trans hy (a y)) ⟨x,_,_,ne,⟨u,trans hy e,w⟩,⟨v,trans hz f,t⟩⟩)
    have inj : Function.Injective r := fun y z e => diff y z ⟨r y,refl ..,by rw [e]; exact refl ..⟩
    have hc : (Set.range r).Countable := by
      apply ccc D
      rintro _ ⟨y,rfl⟩ _ ⟨z,rfl⟩ ne c
      exact ne (congrArg r (diff y z c))
    rw [← mk_range_eq r inj]
    exact mk_le_aleph0_iff.mpr hc.to_subtype
  have count := (mk_iUnion_le B).trans (mul_le_mul' le_rfl (ciSup_le' small))
  rw [mul_eq_max (infiniteL n) le_rfl,max_eq_left (infiniteL n)] at count
  by_contra! cover
  have e : (⋃ x, B x) = Set.univ := Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr (cover y)
  rw [e,mk_univ] at count
  exact (jump n).not_ge count

def evidence (D : Book) (R : V) (n : ℕ) (p : P) : Set V :=
  if h : Conflict D R n p then
    {encode _ h.choose, encode _ h.choose_spec.choose, encode _ h.choose_spec.choose_spec.choose}
  else if e : Safe D R n p then {encode _ (missing e).choose} else ∅

def mapRule (D : Book) (l : List V) : Set V :=
  ⋃ n : ℕ, insert (codes (Resolve D (l.getD 0 ∅) n))
    (evidence D (l.getD 0 ∅) n (decode P (l.getD 1 ∅)))

theorem small_mapRule (D : Book) : FiniteArity (mapRule D) := by
  intro l
  apply Set.countable_iUnion
  intro n
  apply Set.Countable.insert
  unfold evidence
  split
  · exact ((Set.countable_singleton _).insert _).insert _
  · split
    · exact Set.countable_singleton _
    · exact Set.countable_empty

def AllMaps (M : Set V) (G : Set P) :=
  ∀ n : ℕ, ∀ R ∈ M, (∀ x ∈ Trace M (L n), ∀ y ∈ Trace M (L (n+1)),
    ∀ z ∈ Trace M (L (n+1)), Holds G R (entry x y) → Holds G R (entry x z) → y = z) →
    ∃ y ∈ Trace M (L (n+1)), ∀ x ∈ Trace M (L n), ¬ Holds G R (entry x y)

theorem all_maps (g : Ground D M G) (c : ClosedUnder M (rawRule D))
    (cl : ClosedUnder M (mapRule D)) : AllMaps M G := by
  intro n R hR uniq
  have step (l) (hl : elem M l) := Set.iUnion_subset_iff.mp (cl l hl) n
  obtain ⟨p,hp,e⟩ := g.meets (step [R] (by simp [elem,hR]) (Or.inl rfl)) (resolve_dense D R n)
  have a : encode P p ∈ M := g.generic.sub hp
  have b := step [R,encode P p] (by simp [elem,hR,a])
  simp only [List.getD_cons_succ,List.getD_cons_zero,decode_encode] at b
  have inc : evidence D R n p ⊆ M := fun _ hx => b (Or.inr hx)
  by_cases bad : Conflict D R n p
  · rw [evidence,dite_eq_left bad] at inc
    have hx := inc (Or.inl rfl)
    have hy := inc (Or.inr (Or.inl rfl))
    have hz := inc (Or.inr (Or.inr rfl))
    obtain ⟨ne,y,z⟩ := bad.choose_spec.choose_spec.choose_spec
    exact False.elim (ne (uniq _ hx _ hy _ hz
      (on_holds g c hR (pair_in g hx hy) hp y) (on_holds g c hR (pair_in g hx hz) hp z)))
  have safe : Safe D R n p := e.resolve_left bad
  rw [evidence,dite_eq_right bad,dite_eq_left safe] at inc
  refine ⟨(missing safe).choose,inc rfl,?_⟩
  rintro x _ ⟨q,hq,w⟩
  obtain ⟨r,_,u,v⟩ := g.generic.directed _ hp _ hq
  exact (missing safe).choose_spec x ⟨r,u,q,v,w⟩

end
end InvariantsUniversality.FixedMoving.Iteration
