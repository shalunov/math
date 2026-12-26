import IU632TraceP

/-! The two generators of the permutations of the inputs preserve the
equality pattern of the compressed trace. -/
namespace IU823FO.TraceP
universe u
variable {M : Model.{u}}

def Matches (p q : Fn M) := ∀ i j, p i = p j ↔ q i = q j

/-- A label is determined by the three pairwise agreements, including
the all-equal case. -/
private theorem disc_iff (x y z : Real M) (i j : N M) :
    disc x y z i = disc x y z j ↔
      (bit x i = bit y i ↔ bit x j = bit y j) ∧
      (bit x i = bit z i ↔ bit x j = bit z j) ∧
      (bit y i = bit z i ↔ bit y j = bit z j) := by
  constructor
  · intro e
    obtain ⟨_, a, b, c⟩ := disc_spec x y z i
    obtain ⟨_, a', b', c'⟩ := disc_spec x y z j
    rw [a, b, c, a', b', c', e]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · rintro ⟨a, b, _⟩
    classical
    unfold disc
    apply ite_congr (propext a) <;> intro _ <;> apply ite_congr (propext b) <;> intro _ <;> rfl

/-- The initial search and the entire transition function are unchanged.
This also covers a failed search, without a liveness assumption. -/
private theorem same_times {d e : Fn M}
    (hs : ∀ i, d i = skip M ↔ e i = skip M) (hm : Matches d e) :
    times d = times e := by
  have first : Hit d 0 (skip M) = Hit e 0 (skip M) := by
    funext j
    exact propext (and_congr Iff.rfl (and_congr (not_congr (hs j)) (not_congr (hs j))))
  have next : step d = step e := by
    funext n i
    have hh : Hit d (S i) (d i) = Hit e (S i) (e i) := by
      funext j
      exact propext (and_congr Iff.rfl (and_congr (not_congr (hs j)) (not_congr (hm j i))))
    unfold step seek
    rw [hh]
  unfold times seek
  rw [first, next]

private theorem match_p {x y z a b c : Real M}
    (hs : ∀ i, disc x y z i = skip M ↔ disc a b c i = skip M)
    (hm : Matches (disc x y z) (disc a b c)) : Matches (P x y z) (P a b c) := by
  intro i j
  unfold P L
  rw [same_times hs hm]
  exact hm _ _

private theorem flip_eq {a b c d : N M} (h : a = b ↔ c = d) : b = a ↔ d = c :=
  eq_comm.trans (h.trans eq_comm)

theorem match_swap (x y z : Real M) : Matches (P x y z) (P y x z) := by
  apply match_p
  · intro i
    rw [(disc_spec x y z i).1, (disc_spec y x z i).1]
    exact ⟨fun ⟨a, b⟩ => ⟨a.symm, a.symm.trans b⟩,
      fun ⟨a, b⟩ => ⟨a.symm, a.symm.trans b⟩⟩
  · intro i j
    rw [disc_iff, disc_iff]
    exact ⟨fun ⟨a, b, c⟩ => ⟨flip_eq a, c, b⟩,
      fun ⟨a, b, c⟩ => ⟨flip_eq a, c, b⟩⟩

theorem match_rot (x y z : Real M) : Matches (P x y z) (P y z x) := by
  apply match_p
  · intro i
    rw [(disc_spec x y z i).1, (disc_spec y z x i).1]
    exact ⟨fun ⟨a, b⟩ => ⟨a.symm.trans b, a.symm⟩,
      fun ⟨a, b⟩ => ⟨b.symm, b.symm.trans a⟩⟩
  · intro i j
    rw [disc_iff, disc_iff]
    exact ⟨fun ⟨a, b, c⟩ => ⟨c, flip_eq a, flip_eq b⟩,
      fun ⟨a, b, c⟩ => ⟨flip_eq b, flip_eq c, a⟩⟩

end IU823FO.TraceP
