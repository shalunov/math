import VStages

/-! Recovering the tree criterion from eventual commutation of actual
odd quotient permutations. This is a statement about the finite languages. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History


variable (T : Trees) (e : Tolerances)

def Compatible (g : ℕ → Branch.Vector) :=
  ∀ d t (hd : d ≤ t), ∀ᶠ n in atTop, ∀ (ht : t+1 ≤ rank T n) (q : Q T ht),
    lower T (Nat.succ_le_succ hd) ht (move T ht (g t) q) =
      move T ((Nat.succ_le_succ hd).trans ht) (g d) (lower T (Nat.succ_le_succ hd) ht q)

def Reverses (g : ℕ → Branch.Vector) :=
  ∀ t, ∀ᶠ n in atTop, ∀ (ht : t+1 ≤ rank T n) (j : Row T (n+1)),
    ∃ k : Row T (n+1), π T (ht.trans (inc T n)) k =
      move T (ht.trans (inc T n)) (g t) (π T (ht.trans (inc T n)) j) ∧
    ∀ z : Column T e n,
      π T ht (old T e n k z) = move T ht (g t) (π T ht (old T e n j z.rev))

def OddActions := ∃ g : ℕ → Branch.Vector, (∀ t, parity (g t) = 1) ∧
    (∀ t, ∀ᶠ n in atTop, present T n t (g t)) ∧ Compatible T g ∧ Reverses T e g

theorem read_compatible (g : ℕ → Branch.Vector)
    (hp : ∀ t, ∀ᶠ n in atTop, present T n t (g t)) (hc : Compatible T g)
    (d t : ℕ) (hd : d ≤ t) : rho d (g t) = g d := by
  obtain ⟨n,hn,ht,hf,hw⟩ :=
    ((eventual_rank T (t+1)).and ((hp t).and ((hp d).and (hc d t hd)))).exists
  let q := (expose T hn).symm 0
  have he := hw hn q
  rw [predecessor] at he
  exact detect_move T _ (project_group hd ht) hf _ he

theorem odd_actions_iff : OddActions T e ↔ HasBranch T := by
  rw [← odd_iff]
  constructor
  · rintro ⟨g,hg,hp,hc,_⟩
    exact ⟨g,fun t => (eventual_level T _ _).mpr (hp t),read_compatible T g hp hc,hg⟩
  · rintro ⟨g,hl,hc,hp⟩
    have hv := fun t => (eventual_level T _ _).mp (hl t)
    refine ⟨g,hp,hv,?_,?_⟩
    · intro d t hd
      apply Eventually.of_forall
      intro n ht q
      rw [predecessor,hc d t hd]
    · intro t
      filter_upwards [hv t] with n hn
      intro ht j
      obtain ⟨k,hk,ho⟩ := skew_closed T e ht hn j
      refine ⟨k,hk,fun z => ?_⟩
      simpa only [hp t,toggle_one] using ho z

end ToralAbC.Nested.Variable
