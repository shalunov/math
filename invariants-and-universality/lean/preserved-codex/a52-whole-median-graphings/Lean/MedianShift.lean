import MedianData

/- Truncated majority displacement and its stability (Lemma 3). -/
namespace MedianCore.Cube.Rows
noncomputable section
open Finset
open scoped Classical

variable {X H : Type*} [PartialOrder H] {G : Cube X H} (A : G.Rows)

def force (x : X) (h : H) : ℝ := (G.T : ℝ) * clip (5 - 10 * A.mass x h)
def gain (x : X) (h : H) : ℝ := A.force x h - G.depth x h

def reversals (x : X) := (G.sides x G.T).filter (fun h => 0 ≤ A.gain x h)

lemma force_le (x : X) (h : H) : A.force x h ≤ G.T :=
  (mul_le_mul_of_nonneg_left (clip_mem _).2 (Nat.cast_nonneg _)).trans (by simp)

lemma force_max {x : X} {h : H} (hlo : A.mass x h ≤ 2/5) : A.force x h = G.T := by
  rw [force, clip_high (show 1 ≤ 5 - 10 * A.mass x h by linarith), mul_one]

lemma gain_gap {x : X} {h k : H} (hin : G.inside x h) (hlt : h < k) :
    A.gain x k + 1 ≤ A.gain x h := by
  have hq := A.mass_mono x hlt.le
  have h1 : A.force x k ≤ A.force x h :=
    mul_le_mul_of_nonneg_left (clip_mono (by linarith)) (Nat.cast_nonneg _)
  have h2 : (G.depth x h : ℝ) + 1 ≤ G.depth x k := by exact_mod_cast G.strict hin hlt
  unfold gain
  linarith

lemma mem_rev (x : X) (h : H) :
    h ∈ A.reversals x ↔ G.inside x h ∧ 0 ≤ A.gain x h := by
  rw [reversals, mem_filter, G.mem_sides]
  refine ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1, ?_⟩, hh.2⟩⟩
  have hd : (G.depth x h : ℝ) ≤ A.force x h := sub_nonneg.mp hh.2
  exact_mod_cast hd.trans (A.force_le x h)

lemma rev_small {x : X} {h : H} (hh : h ∈ A.reversals x) :
    G.inside x h ∧ A.mass x h < 1/2 := by
  obtain ⟨hin, hg⟩ := (A.mem_rev x h).mp hh
  refine ⟨hin, ?_⟩
  by_contra! hq
  rw [gain, force, clip_low (show 5 - 10 * A.mass x h ≤ 0 by linarith), mul_zero] at hg
  linarith [G.raw_pos.mpr hin]

lemma rev_down {x : X} {h k : H} (hh : h ∈ A.reversals x) (hk : G.inside x k)
    (hle : k ≤ h) : k ∈ A.reversals x := by
  rcases hle.eq_or_lt with rfl|hlt
  · exact hh
  exact (A.mem_rev x k).mpr ⟨hk, by linarith [(A.mem_rev x h).mp hh, A.gain_gap hk hlt]⟩

lemma rev_count (x : X) : (A.reversals x).card ≤ G.D * G.T := by
  rw [Nat.mul_comm]
  apply A.layer_count x _ (A.gain x)
  · exact fun _ hh => A.rev_small hh
  · intro h hh
    obtain ⟨hin, hg⟩ := (A.mem_rev x h).mp hh
    refine ⟨hg, ?_⟩
    unfold gain
    linarith [G.raw_pos.mpr hin, A.force_le x h]
  · exact fun _ hh _ _ => A.gain_gap (A.rev_small hh).1

lemma realized (x : X) :
    ∃ p, ∀ h, G.inside x h → (G.inside p h ↔ h ∉ A.reversals x) :=
  G.realize x _ (fun _ hh => (A.rev_small hh).1)
    (fun _ hh _ hk hle => A.rev_down hh hk hle)
    (fun _ hh _ hk => A.joint (A.rev_small hh).2 (A.rev_small hk).2)

def pivot (x : X) : X := (A.realized x).choose

lemma pivot_spec {x : X} {h : H} (hx : G.inside x h) :
    G.inside (A.pivot x) h ↔ h ∉ A.reversals x :=
  (A.realized x).choose_spec h hx

lemma displacement (x : X) : G.S.d x (A.pivot x) ≤ G.D * G.T := by
  have he : G.sep x x (A.pivot x) = A.reversals x := by
    ext h
    rw [G.mem_sep]
    by_cases hh : G.inside x h
    · simp [hh, A.pivot_spec hh]
    · simp [hh, A.mem_rev]
  rw [← G.sep_card x, he]
  exact A.rev_count x

lemma exit {x : X} {h : H} (hin : G.inside x h) (hd : G.depth x h ≤ G.T)
    (hq : A.mass x h ≤ 2/5) : ¬ G.inside (A.pivot x) h := by
  intro hp
  apply (A.pivot_spec hin).mp hp
  rw [A.mem_rev, gain, A.force_max hq]
  exact ⟨hin, sub_nonneg.mpr (by exact_mod_cast hd)⟩

lemma started_inside {x : X} {h : H} (hp : G.inside (A.pivot x) h)
    (hq : A.mass x h ≤ 2/5) : G.inside x h := by
  by_contra hout
  have hop := (G.opposite x h).mpr hout
  have hr : G.opp h ∈ A.reversals x := by
    by_contra hn
    exact (G.opposite _ _).mp ((A.pivot_spec hop).mpr hn) hp
  linarith [(A.rev_small hr).2, A.mass_opp x h]


lemma force_close {x y : X} (hxy : G.S.d x y ≤ G.S.r) (h : H) :
    |A.force x h - A.force y h| ≤ 3/10 := by
  have hq : |A.mass x h - A.mass y h| ≤ G.ε := A.near x y (hxy.trans G.rR) h
  have hclip := clip_dist (5 - 10 * A.mass x h) (5 - 10 * A.mass y h)
  rw [show 5 - 10 * A.mass x h - (5 - 10 * A.mass y h) =
        -(10 * (A.mass x h - A.mass y h)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10)] at hclip
  rw [force, force, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hclip (Nat.cast_nonneg _)).trans ?_
  rw [← G.scale_error, mul_left_comm (G.T : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

def oneSide (x y : X) :=
  (A.reversals x).filter (fun h => G.inside y h ∧ h ∉ A.reversals y)

lemma one_side_count {x y : X} (hxy : G.S.d x y ≤ G.S.r) :
    (A.oneSide x y).card ≤ (G.S.r + 1) * G.D := by
  apply A.layer_count x _ (A.gain x)
  · exact fun _ hh => A.rev_small (mem_filter.mp hh).1
  · intro h hh
    obtain ⟨hr, hy, hn⟩ := mem_filter.mp hh
    have hbad : A.gain y h < 0 := lt_of_not_ge
      (fun hb => hn ((A.mem_rev _ _).mpr ⟨hy,hb⟩))
    refine ⟨((A.mem_rev x h).mp hr).2, ?_⟩
    have hf := abs_le.mp (A.force_close hxy h)
    have hd := abs_le.mp (G.raw_close hxy h)
    unfold gain at *
    push_cast
    linarith
  · exact fun _ hh _ _ => A.gain_gap (A.rev_small (mem_filter.mp hh).1).1

theorem pivots_close {x y : X} (hxy : G.S.d x y ≤ G.S.r) :
    G.S.d (A.pivot x) (A.pivot y) ≤ G.L := by
  have sub : G.sep x (A.pivot x) (A.pivot y) ⊆
      G.sep x x y ∪ (A.oneSide x y ∪ A.oneSide y x) := by
    intro h hh
    obtain ⟨hx, hdiff⟩ := (G.mem_sep _ _ _ _).mp hh
    by_cases hy : G.inside y h
    · rw [A.pivot_spec hx, A.pivot_spec hy] at hdiff
      apply mem_union_right
      by_cases hrx : h ∈ A.reversals x
      · have hry : h ∉ A.reversals y := fun hy' => hdiff (by simp [hrx,hy'])
        exact mem_union_left _ (mem_filter.mpr ⟨hrx,hy,hry⟩)
      · have hry : h ∈ A.reversals y := by
          by_contra hy'
          exact hdiff (by simp [hrx,hy'])
        exact mem_union_right _ (mem_filter.mpr ⟨hry,hx,hrx⟩)
    · exact mem_union_left _ ((G.mem_sep _ _ _ _).mpr ⟨hx, fun he => hy (he.mp hx)⟩)
  have hle := (card_le_card sub).trans (card_union_le _ _)
  rw [G.sep_card, G.sep_card] at hle
  have hyx : G.S.d y x ≤ G.S.r := by rw [G.S.symm]; exact hxy
  have hbound := (card_union_le _ _).trans
    (Nat.add_le_add (A.one_side_count hxy) (A.one_side_count hyx))
  refine hle.trans ((Nat.add_le_add hxy hbound).trans ?_)
  have hh := Nat.mul_le_mul_left G.D G.rpos
  unfold L
  nlinarith

end
end MedianCore.Cube.Rows

