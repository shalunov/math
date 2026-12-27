import DDReflection

/-! A path is a one-tape property. It records the actual local parent
label, the neighboring copies, and the cell carrying its child.
There are no comparisons, actions or inter-tape phase requirements. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances)

def centered (x : Tape Letter) (w : List Letter) (Q : ℕ) :=
  ∃ a : ℤ, a ≤ 0 ∧ 0 < a+Q ∧ occurs x (a-Q) w ∧ occurs x a w ∧ occurs x (a+Q) w

def linkAt (x : Tape Letter) (j : ∀ n, Row T n) (n : ℕ) :=
  centered x (twisted T e (n+1) (j (n+1))) (widthAt T e (n+1)) ∧
  ∃ (c : Fin (number T e n)) (i : (DualGauge.actual T e n).Time),
    nearOrigin T e x (j (n+1)) c ∧
    older T e n (j (n+1)) (finProdFinEquiv (c,i)) = j n

def paths (x : Tape Letter) := ∃ j, ∀ᶠ n in atTop, linkAt T e x j n

variable {x y : Tape Letter} {n t : ℕ}

theorem pair_links {j k : ∀ n, Row T n} (hx : linkAt T e x j n) (hy : linkAt T e y k n) :
    parentPair T e x y n (j (n+1)) (k (n+1)) := by
  obtain ⟨a,ha,ha',_,hj,_⟩ := hx.1
  obtain ⟨b,hb,hb',hp,hk,hf⟩ := hy.1
  have hw : (twisted T e (n+1) (k (n+1))).length = widthAt T e (n+1) :=
    size_twisted T e _ _
  by_cases h : b ≤ 1-a-widthAt T e (n+1)
  · refine ⟨a,b,ha,ha',by unfold cover; omega,hj,hk,?_⟩
    rwa [hw]
  refine ⟨a,b-widthAt T e (n+1),ha,ha',by unfold cover; omega,hj,hp,?_⟩
  rwa [hw,sub_add_cancel]

def locked (n t : ℕ) (j k : ∀ n, Row T n) :=
  ∃ (h : t+1 ≤ Variable.rank T n) (g : Branch.Vector),
    present T n t g ∧ parity g = 1 ∧ responds T h (j (n+1)) (k (n+1)) g ∧
    ∀ f, present T n t f → π T h (k n) = move T h f (π T h (j n)) → g = f

set_option maxHeartbeats 1400000 in
theorem lock_at {δ : ℝ} {C : Code Letter} {j k : ∀ n, Row T n}
    (hd : 0 < δ) (hu : unambiguous T e t δ)
    (hn : max 2 (born T (t+1)) ≤ n) (h : t+1 ≤ Variable.rank T n)
    (hs : short C (widthAt T e n)) (hf : forecasts C x y (δ/1152))
    (hx : linkAt T e x j n) (hy : linkAt T e y k n)
    (hl : 24 ≤ (ticksAt T e n:ℝ)*δ) : locked T n t j k := by
  obtain ⟨a,b,ha,ha',hc,hj,hk⟩ := pair_links T e hx hy
  obtain ⟨g,hg,hp,he⟩ := one_period T e hd hu hn h hs _ _ hj hk hc hl (at_origin hf ha ha')
  refine ⟨h,g,hg,hp,he,?_⟩
  obtain ⟨c,i,hu',hi⟩ := hx.2
  obtain ⟨d,r,hv',hr⟩ := hy.2
  have ha' := score_at_origin T e hd hu hn h hs hf _ _ c d hu' hv'
  have hh := congrArg (expose T (h.trans (inc T n))) he
  rw [move_view,expose_row,expose_row] at hh
  have hm := Dual.matched T (DualGauge.actual T e n) (t:=t) h hg hp hh ha'
  subst d
  intro f hF h₁
  apply Dual.forced_same T e h hg hF hp he c i r
  rwa [hi,hr]

end ToralAbC.Nested.Descent.Shift.Paired
