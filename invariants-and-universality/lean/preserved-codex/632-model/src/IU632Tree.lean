import IU632TraceP

/-! Fact 9.1. Realization of a ternary trace in a block tree on the model's omega. -/
namespace IU823FO.TraceP
open Classical
universe u
variable {M : Model.{u}} {s d p : Fn M} {x y z : Real M}
set_option maxHeartbeats 600000

/-- An internal selector r chooses one of two strings on each common interval. -/
def BlockBranch (s : Fn M) (u v r x : Real M) : Prop :=
  (∀ j, j < s 0 → bit x j = bit u j) ∧
  ∀ i j, s i ≤ j → j < s (S i) →
    bit x j = if bit r i = 0 then bit u j else bit v j

/-- The initial stem is shared, and each pair of blocks splits at its first bit. -/
def ContainsTree (A : M.obj) : Prop :=
  ∃ (s : Fn M) (u v : Real M), Inside s ∧ (∀ i, s i < s (S i)) ∧
    (∀ j, j < s 0 → bit u j = bit v j) ∧ (∀ i, bit u (s i) ≠ bit v (s i)) ∧
    ∀ r : Real M, ∃ x : Real M, M.mem x.v A ∧ BlockBranch s u v r x

private theorem at_starts (hs : Inside s) (up : ∀ i, s i < s (S i))
    (hd : Inside d) (first : ∀ j, j < s 0 → d j = skip M)
    (start : ∀ i, d (s i) = p i) (good : ∀ i, p i ≠ skip M)
    (hn : ∀ i, p i ≠ p (S i))
    (run : ∀ i j, s i ≤ j → j < s (S i) → d j = skip M ∨ d j = p i)
    (n : N M) : times d n = s n := by
  apply D.ind (r:=fun i => times d i = s i) _ _ _ n
  · rw [← (insideTimes hd).graph.fun_eq, ← hs.graph.fun_eq]; fd
  · rw [times, iter_zero _ (step_def hd)]
    have ne := (start 0).symm ▸ good 0
    exact seek_eq ⟨⟨zle _, ne, ne⟩, fun j h hj => hj.2.1 (first j h)⟩
  intro i ih
  have e : times d (S i) = seek d (S (times d i)) (d (times d i)) :=
    iter_succ _ (step_def hd) i
  rw [e, ih, start]
  apply seek_eq
  refine ⟨⟨Sle.mpr (up i), ?_, ?_⟩, ?_⟩
  · rw [start]; exact good _
  · rw [start]; exact (hn i).symm
  · intro j hj h
    exact (run i j (.inr (Sle.mp h.1)) hj).elim h.2.1 h.2.2

private theorem separated (hs : Inside s) (up : ∀ i, s i < s (S i))
    (start : ∀ i, disc x y z (s i) = p i) (good : ∀ i, p i ≠ skip M)
    (hn : ∀ i, p i ≠ p (S i)) : Apart x y z := by
  have grows' (i) : i ≤ s i := by
    apply D.ind (r:=fun j => j ≤ s j) _ (zle _) _ i
    · rw [← hs.graph.fun_eq]; fd
    · exact fun j h => Sle.mpr (llt h (up j))
  have diff (k a : N M) (h : ∀ j, k ≤ j →
      disc x y z j = skip M ∨ disc x y z j = a) : False := by
    have e (i) (hi : k ≤ i) : p i = a := by
      have u := h (s i) (ll hi (grows' i))
      rw [start] at u
      exact u.resolve_left (good i)
    exact hn k ((e k (refl _)).trans (e (S k) (.inr (next k))).symm)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, h⟩
    exact diff k 0 fun j hj => (disc_spec x y z j).2.1.mp (h j hj)
  · rintro ⟨k, h⟩
    exact diff k 1 fun j hj => (disc_spec x y z j).2.2.1.mp (h j hj)
  · rintro ⟨k, h⟩
    exact diff k (S 1) fun j hj => (disc_spec x y z j).2.2.2.mp (h j hj)

/-- The branch taking the second block is the one outside the agreeing pair. -/
theorem tree_realize {A : M.obj} (ht : ContainsTree (M:=M) A) (hp : Inside p)
    (ha : ∀ i, p i = 0 ∨ p i = 1 ∨ p i = S 1) (hn : ∀ i, p i ≠ p (S i)) :
    ∃ x y z : Real M, M.mem x.v A ∧ M.mem y.v A ∧ M.mem z.v A ∧
      Apart x y z ∧ P x y z = p := by
  obtain ⟨s, u, v, hs, up, _, split, branch⟩ := ht
  have select (a : N M) : ∃ x : Real M, M.mem x.v A ∧
      (∀ j, j < s 0 → bit x j = bit u j) ∧
      ∀ i j, s i ≤ j → j < s (S i) →
        bit x j = if p i = a then bit v j else bit u j := by
    let f : Fn M := fun i => if p i = a then 1 else 0
    have h : Inside f := by
      unfold f
      rw [← hp.graph.fun_eq]
      apply graph_exists
      fd
    obtain ⟨x, hx, stem, bits⟩ := branch (tape f)
    refine ⟨x, hx, stem, fun i j h₁ h₂ => ?_⟩
    rw [bits i j h₁ h₂, h.bit_tape]
    by_cases e : p i = a <;> simp [f, e, nz]
  obtain ⟨x, hx, x₀, bx⟩ := select (S 1)
  obtain ⟨y, hy, y₀, by'⟩ := select 1
  obtain ⟨z, hz, z₀, bz⟩ := select 0
  have good (i) : p i ≠ skip M := by
    rcases ha i with h|h|h <;> rw [h]
    · exact (sn _).symm
    · exact ne_of_lt (trans (next _) (next _))
    · exact ne_of_lt (next _)
  have first (j) (h : j < s 0) : disc x y z j = skip M :=
    (disc_spec _ _ _ _).1.mpr
      ⟨(x₀ j h).trans (y₀ j h).symm, (x₀ j h).trans (z₀ j h).symm⟩
  have block (i j) (h : s i ≤ j) (k : j < s (S i)) :
      disc x y z j = if bit u j = bit v j then skip M else p i := by
    rw [disc, bx i j h k, by' i j h k, bz i j h k]
    by_cases e : bit u j = bit v j
    · simp [e]
    have t : S (1 : N M) ≠ 1 := (ne_of_lt (next _)).symm
    rcases ha i with r|r|r <;>
      simp [r, e, Ne.symm e, nz, nz.symm, sn, Ne.symm (sn _), t, t.symm]
  have start (i) : disc x y z (s i) = p i := by
    rw [block i _ (refl _) (up i), ite_eq_right (split i)]
  have run (i j) (h : s i ≤ j) (k : j < s (S i)) :
      disc x y z j = skip M ∨ disc x y z j = p i := by
    rw [block i j h k]
    split <;> simp
  refine ⟨x, y, z, hx, hy, hz, separated hs up start good hn, ?_⟩
  funext i
  rw [P, L, at_starts hs up (insideDisc _ _ _) first start good hn run i, start]

end IU823FO.TraceP
