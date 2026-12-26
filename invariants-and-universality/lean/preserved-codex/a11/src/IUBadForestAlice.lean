import IUBadForestPlay
import IUBadForestRounds

/-! If Alice had a winning strategy in every branch game at one root,
the three simultaneous plays would build a single vertex of no colour. -/
namespace IUA11.Shift
open Game Set
noncomputable section

abbrev AliceRound := (I → ℕ) × ℕ
def branch (i : I) (r : AliceRound) := r.1 i
def common (r : AliceRound) := r.2

def merge (m : I → ℕ) : Word → ℕ
  | [] => 0
  | j :: w => valMove (m j) (j :: w)

def aliceRound (a : I → Strategy) (l : List AliceRound) : AliceRound :=
  let m := fun i => a i (rounds (branch i) common l)
  (m,pack (l.length + 1) (merge m))

theorem alice_stream (a : I → Strategy) :
    ∃ (z : I → Play) (d : Word → ℕ), ∀ i, follows 0 (a i) (z i) ∧ input i (z i) = d := by
  obtain ⟨r,hr⟩ := play (aliceRound a)
  let d : Word → ℕ := fun w => merge (r (w.length - 1)).1 w
  refine ⟨fun i => stream (branch i) common r,d,fun i => ⟨follows_alice ?_,?_⟩⟩
  · intro n
    rw [hr n]
    rfl
  funext w
  cases w with
  | nil => rfl
  | cons j w =>
    change input i (stream (branch i) common r) (j :: w) = merge (r w.length).1 (j :: w)
    by_cases he : j = i
    · subst j
      rw [input,ite_eq_left rfl,stream_even]
      rfl
    rw [input,ite_eq_right he,stream_odd,hr w.length]
    unfold common aliceRound
    simp only [past_length]
    exact valMove_pack _ _ rfl

def victory (p : ℕ) (c : Vertex → I) (x : X) (i : I) :=
  wins p {z | (x,z) ∈ payoff c i}

theorem no_all_alice {c : Vertex → I} {x : X} (hx : Rich x)
    (ha : ∀ i, victory 0 c x i) : False := by
  unfold victory wins at ha
  choose a hw using ha
  obtain ⟨z,d,h⟩ := alice_stream a
  have hne (i : I) : c (build hx d) ≠ i := by
    rw [← (h i).2]
    exact (payoff_iff hx c i _).mp ((hw i _ (h i).1).mpr rfl)
  exact hne _ rfl

end
end IUA11.Shift
