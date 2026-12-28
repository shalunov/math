import MedianWindow

/-
Finite local multiplicity on an arbitrary component. See local_partition
and for_every_choice at the end. The only choices in the construction
are realizations of principal orientations and one of finitely many
nearby net points. The estimates work for every anchor choice.
-/
namespace MedianCore.Cube.Rows
noncomputable section
open Finset
open scoped Classical

variable {X H : Type*} [PartialOrder H] {G : Cube X H} (A : G.Rows)

/-- We can pack in the larger set of all admissible candidates in the
window, provided separation is imposed for each fixed view. -/
def points (x : X) :=
  (A.candidates x).filter (fun v => ∃ y ∈ observers G x, A.admissible y v)

def family (x : X) := (A.points x).biUnion (fun v => G.sep v x v)

lemma pivot_in (x : X) : A.pivot x ∈ A.points x := by
  have self (v : X) (n : ℕ) : v ∈ G.ball v n :=
    (G.mem_ball _ _ _).mpr (by rw [G.S.diag]; omega)
  exact mem_filter.mpr ⟨self _ _, x, self _ _, A.admissible_pivot x⟩

lemma anchor_in {a : X → X} (ha : A.Anchors a) {x y : X} (hy : y ∈ observers G x) :
    a y ∈ A.points x := by
  refine mem_filter.mpr ⟨A.anchor_reach ha hy ?_, y, hy, G.S.subset (ha y).1⟩
  rw [G.S.diag]
  exact Nat.zero_le _

lemma family_iff {x : X} {h : H} :
    h ∈ A.family x ↔ ¬G.inside x h ∧ ∃ v ∈ A.points x, G.inside v h := by
  constructor
  · intro hh
    obtain ⟨v, hv, hs⟩ := mem_biUnion.mp hh
    obtain ⟨hin, hd⟩ := (G.mem_sep _ _ _ _).mp hs
    exact ⟨fun hx => hd ⟨fun _ => hin, fun _ => hx⟩, v, hv, hin⟩
  · rintro ⟨hout, v, hv, hin⟩
    exact mem_biUnion.mpr ⟨v, hv,
      (G.mem_sep _ _ _ _).mpr ⟨hin, fun he => hout (he.mpr hin)⟩⟩

lemma family_width (x : X) : Chains.Width (A.family x) (5*G.D) := by
  apply A.heavy_width x _ (fun _ hh => (A.family_iff.mp hh).1)
  intro h hh
  obtain ⟨hout, v, hv, hin⟩ := A.family_iff.mp hh
  obtain ⟨hw, y, hy, ha⟩ := mem_filter.mp hv
  have hnd : G.nd y h ≤ G.δ := by
    have hyx := (G.S.symm y x).trans_le (obs_dist hy)
    have h0 := not_lt.mp (G.nd_pos.not.mpr hout)
    linarith [abs_le.mp (G.nd_close hyx h)]
  have hm : 1/4 ≤ A.mass v h := by
    by_contra! hlow
    linarith [ha h hin hlow, A.test_le y h, G.small]
  linarith [abs_le.mp (A.close (A.cand_dist hw) h), G.small]

/-- Count separating walls oriented away from x. Both sides of every
separating wall occur in the first union below. Counting the other
orientation at x removes precisely one copy of each wall. -/
lemma family_distance {x v w : X} (hv : v ∈ A.points x) (hw : w ∈ A.points x) :
    (Chains.cuts (A.family x) (G.inside v) (G.inside w)).card = G.S.d v w := by
  let J := Chains.cuts (A.family x) (G.inside v) (G.inside w)
  have hj (h : H) : h ∈ J ↔ ¬ G.inside x h ∧ ¬(G.inside v h ↔ G.inside w h) := by
    constructor
    · intro hh
      obtain ⟨hf, hn⟩ := mem_filter.mp hh
      exact ⟨(A.family_iff.mp hf).1, hn⟩
    · rintro ⟨hx, hn⟩
      refine mem_filter.mpr ⟨A.family_iff.mpr ⟨hx,?_⟩, hn⟩
      by_cases hi : G.inside v h
      · exact ⟨v, hv, hi⟩
      · exact ⟨w, hw, by by_contra h'; exact hn (iff_of_false hi h')⟩
  have hd1 : Disjoint (G.sep v v w) (G.sep w v w) := by
    rw [disjoint_left]
    intro h hh hk
    obtain ⟨hi, hn⟩ := (G.mem_sep _ _ _ _).mp hh
    have hw' := ((G.mem_sep _ _ _ _).mp hk).1
    exact hn ⟨fun _ => hw', fun _ => hi⟩
  have hd2 : Disjoint J (G.sep x v w) := by
    rw [disjoint_left]
    intro h hh hk
    exact ((hj h).mp hh).1 ((G.mem_sep _ _ _ _).mp hk).1
  have he : G.sep v v w ∪ G.sep w v w = J ∪ G.sep x v w := by
    ext h
    simp only [mem_union, G.mem_sep, hj]
    by_cases hx : G.inside x h <;> by_cases hv' : G.inside v h <;>
      by_cases hw' : G.inside w h <;> simp [hx,hv',hw']
  have hh := congrArg Finset.card he
  rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, G.sep_card,
    G.sep_card, G.sep_card] at hh
  exact Nat.add_right_cancel hh.symm


lemma point_coords (x : X) :
    ∃ c : X → Fin (5*G.D) → ℕ, ∀ v ∈ A.points x, ∀ w ∈ A.points x,
      G.S.d v w = ∑ i, Nat.dist (c v i) (c w i) := by
  have hd : 0 < 5*G.D := by have := G.Dpos; omega
  obtain ⟨c, hc⟩ := Chains.coordinates (A.family_width x) hd G.inside G.up
  refine ⟨c, ?_⟩
  intro v hv w hw
  exact (A.family_distance hv hw).symm.trans (hc v w)

def multiplicity (D : ℕ) := 2^D * (5*D * (2 * (4*D + 2)) + 1)^(5*D)

theorem local_count {a : X → X} (ha : A.Anchors a) (x : X) :
    ((G.ball x G.S.r).image a).card ≤ multiplicity G.D := by
  obtain ⟨c,hc⟩ := A.point_coords x
  refine anchor_bound (A.window x) G.S (P := A.admissible) (a := a)
    (m := G.m) (C := 4*G.D+2) (N := 5*G.D) (by have := G.Dpos; omega)
    G.rpos (fun _ hy _ hu => A.fit hy hu) (fun _ hy _ hu => A.anchor_reach ha hy hu)
    (fun y _ => (ha y).1) c ?_ ?_
  · intro y hy i
    change Nat.dist (c (a y) i) (c (A.pivot x) i) ≤ (4*G.D+2)*G.S.r
    have hdist := hc (a y) (A.anchor_in ha hy) _ (A.pivot_in x)
    have hr := A.anchor_radius ha hy
    rw [G.S.symm] at hr
    rw [hdist] at hr
    refine (single_le_sum (f := fun j => Nat.dist (c (a y) j) (c (A.pivot x) j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hr.trans ?_)
    unfold L
    exact le_of_eq (by ring)
  · exact fun _ hy _ hz => (hc _ (A.anchor_in ha hy) _ (A.anchor_in ha hz)).le

/-- The finite multiplicity is independent of the scale, coloring size,
row supports, component and choice of net points. -/
theorem for_every_choice {a : X → X} (ha : A.Anchors a) :
    (∀ y z, a y = a z → G.S.d y z ≤ 2 * (G.D*G.T + G.S.r)) ∧
    (∀ x, ((G.ball x G.S.r).image a).card ≤ multiplicity G.D) := by
  refine ⟨?_, A.local_count ha⟩
  intro y z he
  have h1 := A.anchor_motion ha y
  have h2 := A.anchor_motion ha z
  rw [G.S.symm, ← he] at h2
  have ht := G.S.tri y (a y) z
  omega

theorem local_partition (G : Cube X H) (A : G.Rows) :
    ∃ a : X → X, A.Anchors a ∧
      (∀ y z, a y = a z → G.S.d y z ≤ 2 * (G.D*G.T + G.S.r)) ∧
      (∀ x, ((G.ball x G.S.r).image a).card ≤ multiplicity G.D) := by
  obtain ⟨a, ha⟩ := A.anchors_exist
  exact ⟨a, ha, A.for_every_choice ha⟩

end
end MedianCore.Cube.Rows

