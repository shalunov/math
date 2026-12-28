import MedianShift

/-
Tie the finite window estimate to the actual (possibly infinite)
halfspace system. All definitions of the shift, test and net for y
are independent of the comparison center x.
-/
namespace MedianCore.Cube.Rows
noncomputable section
open Finset
open scoped Classical

variable {X H : Type*} [PartialOrder H] {G : Cube X H} (A : G.Rows)

/-- Outside h this score can be negative. Its comparison to 1 is unchanged.
All positive terms when inside h have side depth strictly below 2B. -/
def test (y : X) (h : H) : ℝ :=
  G.nd y h - (125 * G.δ) *
    ∑ k ∈ (G.sides y G.T).filter (fun k => h ≤ k), weight (G.nd y k) (A.mass y k)

def admissible (y u : X) : Prop :=
  ∀ h, G.inside u h → A.mass u h < 1/4 → 1 ≤ A.test y h

lemma test_le (y : X) (h : H) : A.test y h ≤ G.nd y h :=
  sub_le_self _ (mul_nonneg (by have := G.δpos; positivity)
    (sum_nonneg fun k _ => (weight_mem _ _).1))

lemma low_transfer {x u : X} (hxu : G.S.d x u ≤ G.R) {h : H}
    (hl : A.mass u h < 1/4) : A.mass x h ≤ 2/5 := by
  linarith [abs_le.mp (A.close hxu h), G.small]

lemma admissible_pivot (y : X) : A.admissible y (A.pivot y) := by
  intro h hp hl
  have hd : G.S.d y (A.pivot y) ≤ G.R :=
    (A.displacement y).trans ((Nat.le_add_right _ _).trans G.reach)
  have hq := A.low_transfer hd hl
  have hy := A.started_inside hp hq
  have hdeep : G.T < G.depth y h :=
    lt_of_not_ge (fun hle => A.exit hy hle hq hp)
  have he : (G.sides y G.T).filter (fun k => h ≤ k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hs, hle⟩ := mem_filter.mp hk
    exact hdeep.not_ge ((G.depth_mono y hle).trans ((G.mem_sides _ _ _).mp hs).2)
  have hnd : 3 < G.nd y h :=
    lt_of_not_ge (fun hu => hdeep.not_ge ((G.nd_le_three _ _).mp hu))
  rw [test, he, sum_empty, mul_zero, sub_zero]
  linarith

def observers (G : Cube X H) (x : X) := G.ball x G.S.r
def candidates (x : X) := G.ball (A.pivot x) G.M

lemma obs_dist {x y : X} (hy : y ∈ observers G x) : G.S.d x y ≤ G.S.r :=
  (G.mem_ball _ _ _).mp hy

lemma cand_dist {x u : X} (hu : u ∈ A.candidates x) : G.S.d x u ≤ G.R :=
  (G.S.tri x (A.pivot x) u).trans
    ((Nat.add_le_add (A.displacement x) ((G.mem_ball _ _ _).mp hu)).trans G.reach)

def walls (x : X) :=
  (observers G x).biUnion (fun y => G.sides y G.T) ∪
  (A.candidates x).biUnion (fun u => (A.support u).biUnion (fun t => G.sep u u t))

lemma wall_shallow {x y : X} (hy : y ∈ observers G x) {h : H}
    (hh : h ∈ G.sides y G.T) : h ∈ A.walls x :=
  mem_union_left _ (mem_biUnion.mpr ⟨y,hy,hh⟩)

lemma wall_low {x u : X} (hu : u ∈ A.candidates x) {h : H}
    (hin : G.inside u h) (hl : A.mass u h < 1/4) : h ∈ A.walls x := by
  obtain ⟨t, ht, hout⟩ := A.low_omits (h := h) (x := u) (by linarith)
  exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr
    ⟨t,ht,(G.mem_sep _ _ _ _).mpr ⟨hin,fun he => hout (he.mp hin)⟩⟩⟩)

/-- Instantiate each input of the finite pattern lemma. -/
def window (x : X) : Window X H where
  walls := A.walls x
  observers := observers G x
  candidates := A.candidates x
  inside := G.inside
  base := x
  pivot := A.pivot x
  depth := G.nd
  mass := A.mass
  M := G.M
  D := G.D
  δ := G.δ
  pos := G.δpos
  small := G.small
  budget := G.budget
  upward := G.up
  mono := G.nd_mono x
  depthClose := fun y hy h => G.nd_close ((G.S.symm y x).trans_le (obs_dist hy)) h
  massClose := fun y hy h => A.close
    ((G.S.symm y x).trans_le ((obs_dist hy).trans G.rR)) h
  candClose := fun u hu h => A.close ((G.S.symm u x).trans_le (A.cand_dist hu)) h
  exit := fun h hp hb hq => A.exit (G.nd_pos.mp hp) ((G.nd_le_three _ _).mp hb) hq
  count := by
    intro u hu
    have hs : (A.walls x).filter (fun k => G.inside u k ∧ ¬ G.inside (A.pivot x) k)
        ⊆ G.sep u (A.pivot x) u := by
      intro k hk
      obtain ⟨_,hi,ho⟩ := mem_filter.mp hk
      exact (G.mem_sep _ _ _ _).mpr ⟨hi, fun he => ho (he.mpr hi)⟩
    have hc := card_le_card hs
    rw [G.sep_card] at hc
    exact hc.trans ((G.mem_ball _ _ _).mp hu)
  rank := by
    intro F hf ha
    exact A.minority_rank x F
      (fun h hh => ⟨G.nd_pos.mp (hf h hh).1, by linarith [(hf h hh).2]⟩) ha


lemma score_eq {x y : X} (hy : y ∈ observers G x) {h : H} (hin : G.inside y h) :
    A.test y h = (A.window x).score y h := by
  have hs : (G.sides y G.T).filter (fun k => h ≤ k) ⊆ (A.window x).upper h := by
    intro k hk
    obtain ⟨hk, hle⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨A.wall_shallow hy hk, hle⟩
  have he : ∑ k ∈ (G.sides y G.T).filter (fun k => h ≤ k), weight (G.nd y k) (A.mass y k) =
      (A.window x).total y h := by
    refine sum_subset hs ?_
    intro k hk hn
    by_contra hne
    have hd := (weight_ne hne).1
    have hle := (mem_filter.mp hk).2
    apply hn
    exact mem_filter.mpr ⟨(G.mem_sides _ _ _).mpr
      ⟨G.up hin hle, (G.nd_le_three _ _).mp (by linarith)⟩, hle⟩
  rw [test, he]
  rfl

lemma test_iff {x y : X} (hy : y ∈ observers G x) (h : H) :
    1 ≤ A.test y h ↔ 1 ≤ (A.window x).score y h := by
  by_cases hin : G.inside y h
  · rw [A.score_eq hy hin]
  have hz := not_lt.mp (G.nd_pos.not.mpr hin)
  have h1 := A.test_le y h
  have h2 : (A.window x).score y h ≤ G.nd y h := (A.window x).score_le y h
  exact iff_of_false (by linarith) (by linarith)

lemma fit {x y u : X} (hy : y ∈ observers G x) (hu : u ∈ A.candidates x) :
    A.admissible y u ↔ (A.window x).admit y u := by
  constructor
  · intro ha h _ hl
    exact (A.test_iff hy h).mp (ha h hl.1 hl.2)
  · intro hw h hin hl
    exact (A.test_iff hy h).mpr (hw h (A.wall_low hu hin hl) ⟨hin,hl⟩)

/-- At every observer an anchor can be any point in the final net within
distance r of the shifted vertex. The estimates hold for every such choice. -/
def Anchors (a : X → X) : Prop :=
  ∀ y, G.S.net (A.admissible y) G.m (a y) ∧ G.S.d (A.pivot y) (a y) ≤ G.S.r

lemma anchors_exist : ∃ a, A.Anchors a := by
  have hp (y : X) := G.S.covers (P := A.admissible y) (A.admissible_pivot y)
    (G.colored (A.pivot y))
  exact ⟨fun y => (hp y).choose, fun y => (hp y).choose_spec⟩

lemma anchor_motion {a : X → X} (ha : A.Anchors a) (x : X) :
    G.S.d x (a x) ≤ G.D*G.T + G.S.r :=
  (G.S.tri x (A.pivot x) (a x)).trans (Nat.add_le_add (A.displacement x) (ha x).2)

lemma anchor_radius {a : X → X} (ha : A.Anchors a) {x y : X} (hy : y ∈ observers G x) :
    G.S.d (A.pivot x) (a y) ≤ G.L + G.S.r :=
  (G.S.tri _ (A.pivot y) _).trans
    (Nat.add_le_add (A.pivots_close (obs_dist hy)) (ha y).2)

lemma anchor_reach {a : X → X} (ha : A.Anchors a) {x y u : X}
    (hy : y ∈ observers G x) (hu : G.S.d (a y) u ≤ G.m*G.S.r) : u ∈ A.candidates x := by
  apply (G.mem_ball _ _ _).mpr
  refine ((G.S.tri _ (a y) _).trans (Nat.add_le_add (A.anchor_radius ha hy) hu)).trans ?_
  rw [M, Nat.add_mul]
  omega

end
end MedianCore.Cube.Rows

