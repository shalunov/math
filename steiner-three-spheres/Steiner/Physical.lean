module
public import Steiner.Keys
public import Steiner.Unordered

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner

open scoped Classical

namespace Frame
variable (T : Frame)

/-- Exactly three face contacts, or at least three if the insphere is allowed. -/
def strictBall (b : Ball) := ∃ i, T.atCorner i b ∧ ¬ T.contact i b
def inclusiveBall (b : Ball) := ∃ i, T.atCorner i b

abbrev Strict := {S : Finset Ball // Trio T.strictBall S}
abbrev Inclusive := {S : Finset Ball // Trio T.inclusiveBall S}

lemma strict_pos (b : Ball) (h : T.strictBall b) : 0 < b.radius := by
  obtain ⟨_,hb,_⟩ := h
  exact hb.1.1

lemma inclusive_pos (b : Ball) (h : T.inclusiveBall b) : 0 < b.radius := by
  obtain ⟨_,hb⟩ := h
  exact hb.1.1

lemma strict_corner (i : I) {x : ℝ} (hx : UnitOpen x) : T.strictBall (T.corner i x) :=
  ⟨i,(T.strict_iff i _).mpr ⟨x,hx,rfl⟩⟩

lemma strict_rep {b : Ball} (h : T.strictBall b) : ∃ i x, UnitOpen x ∧ b = T.corner i x := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,(T.strict_iff i _).mp hi⟩

lemma exclusive {b : Ball} (h : T.strictBall b) : b ≠ insphere := by
  obtain ⟨_,_,hb⟩ := h
  rintro rfl
  exact hb (by simp [contact,insphere])

lemma inc_iff (b : Ball) : T.inclusiveBall b ↔ T.strictBall b ∨ b = insphere := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨x,hx,hx',rfl⟩ := (T.corner_iff _ _).mp hi
    rcases hx.eq_or_lt with h|h
    · right; simp [corner, ← h,insphere]
    exact Or.inl (T.strict_corner _ ⟨h,hx'⟩)
  · rintro (⟨i,hi,_⟩|h)
    · exact ⟨i,hi⟩
    exact ⟨0,(T.corner_iff _ _).mpr ⟨0,le_refl _,zero_lt_one, by rw [h]; simp [corner,insphere]⟩⟩

lemma corner_unique {i j : I} {x y : ℝ} (hx : UnitOpen x) (hy : UnitOpen y)
    (h : T.corner i x = T.corner j y) : i = j ∧ x = y := by
  have hi := (T.strict_iff i (T.corner i x)).mpr ⟨x,hx,rfl⟩
  have hj := (T.strict_iff j (T.corner j y)).mpr ⟨y,hy,rfl⟩
  constructor
  · by_contra hn
    rw [h] at hi
    exact hi.2 (hj.1.2 i hn)
  have hr := congrArg Ball.radius h
  simp only [corner] at hr
  linarith

/-- Canonical ordering for unordered triples: distinct corners ascending;
when a corner occurs twice, its two balls come first in decreasing radius. -/
def canon (p : Index) (u : XYZ) :=
  Sorted p ∨ (Doubled p ∧ u.1 < u.2.1)

def valid (p : Index) (u : XYZ) :=
  canon p u ∧ T.distinct p.1 p.2.1 p.2.2 u

def place (p : Index) (u : XYZ) : Finset Ball :=
  {T.corner p.1 u.1, T.corner p.2.1 u.2.1, T.corner p.2.2 u.2.2}

lemma valid_census (p : Index) : Census (T.valid p) (T.enabled p) := by
  rcases p with ⟨i,j,k⟩
  by_cases h : Sorted (i,j,k)
  · have hs : i < j ∧ j < k := h
    have hn : ¬Doubled (i,j,k) := fun d => hs.1.ne d.1
    have hv : T.valid (i,j,k) = T.distinct i j k := by
      funext u
      simp only [valid, canon, h, true_or, true_and]
    rw [hv]
    simpa only [enabled,h,hn,true_and,false_and,or_false] using
      (T.three_corners hs.1.ne (hs.1.trans hs.2).ne hs.2.ne)
  by_cases g : Doubled (i,j,k)
  · have he : i = j := g.1
    subst j
    have h1 : i ≠ k := g.2
    have heq : T.valid (i,i,k) = twice (T.A i) (T.A k) (T.c i k) := by
      funext u
      simp only [valid, canon, distinct, h,g, false_or, true_and, twice,T.c_diag]
    rw [heq]
    simpa only [enabled,h,g,false_and,false_or,true_and] using T.twice_corners h1
  have hv : ∀ u, ¬T.valid (i,j,k) u := by simp [valid,canon,h,g]
  exact ⟨by simp [enabled,h,g,hv], fun u _ hu _ => (hv u hu).elim⟩

lemma good_eligible {i j k : I} {x y z : ℝ} (h : T.distinct i j k (x,y,z)) :
    Eligible T.strictBall (T.corner i x) (T.corner j y) (T.corner k z) := by
  rcases h with ⟨hx,hy,hz,h1,h2,h3⟩
  exact ⟨T.strict_corner i hx,T.strict_corner j hy,T.strict_corner k hz,
    (T.corner_contact hx.2.le hy.2.le).mpr h1, (T.corner_contact hx.2.le hz.2.le).mpr h2,
    (T.corner_contact hy.2.le hz.2.le).mpr h3⟩

lemma eligible_good {i j k : I} {x y z : ℝ} (hx : UnitOpen x) (hy : UnitOpen y)
    (hz : UnitOpen z) (h : Eligible T.strictBall (T.corner i x) (T.corner j y) (T.corner k z)) :
    T.distinct i j k (x,y,z) := by
  rcases h with ⟨_,_,_,h1,h2,h3⟩
  exact ⟨hx,hy,hz,(T.corner_contact hx.2.le hy.2.le).mp h1,
    (T.corner_contact hx.2.le hz.2.le).mp h2, (T.corner_contact hy.2.le hz.2.le).mp h3⟩

lemma valid_trio {p : Index} {u : XYZ} (h : T.valid p u) : Trio T.strictBall (T.place p u) :=
  trio_intro T.strict_pos (T.good_eligible h.2)

def choice (p : T.Key) : XYZ := ((T.valid_census p.1).exists_iff.mpr p.2).choose
theorem choice_spec (p : T.Key) : T.valid p.1 (T.choice p) :=
  ((T.valid_census p.1).exists_iff.mpr p.2).choose_spec

def assign (p : T.Key) : T.Strict :=
  ⟨T.place p.1 (T.choice p), T.valid_trio (T.choice_spec p)⟩

lemma assign_of_valid {p : Index} {u : XYZ} (h : T.valid p u) :
    ∃ k : T.Key, (T.assign k).1 = T.place p u := by
  let k : T.Key := ⟨p,(T.valid_census p).exists_iff.mp ⟨u,h⟩⟩
  have he := (T.valid_census p).unique (T.choice k) u (T.choice_spec k) h
  exact ⟨k,congrArg (T.place p) he⟩

end Frame
end Steiner
