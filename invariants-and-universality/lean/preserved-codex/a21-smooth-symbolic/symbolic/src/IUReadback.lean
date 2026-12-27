import IUInduction
import IUBranch

/-! Read the actual finite groups from the words, with no auxiliary tree argument
in the observation. This is a fact about finite languages, not about joinings. -/
noncomputable section
open Function Filter Topology
namespace ToralAbC.Symbolic.Rule
open Branch

variable (e : Tolerances)

def admissible (b : Bool) (N : ℕ) (v : List Decoration.Letter) (n : ℕ) (g : Branch.Vector) :=
  ∃ w j, name e b N w j = v ∧ Visible w n g

theorem read_group (b : Bool) (N : ℕ) (T : Trees) (j : Row e N) (n : ℕ) (g : Branch.Vector) :
    admissible e b N (selected e b N T j) n g ↔ Visible (cut (bits T) N) n g := by
  refine ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
  rintro ⟨w,k,he,hg⟩
  rwa [← (decode e b N he).1]

theorem read_κ (N : ℕ) (w : Word Bits N) (u : language e false N w) (n : ℕ)
    (g : Branch.Vector) :
    admissible e true N (κ e N w u).val n g ↔ admissible e false N u.val n g := by
  obtain ⟨j,rfl⟩ := (indexEquiv e false N w).surjective u
  rw [κ_name]
  change admissible e true N (name e true N w j) n g ↔ admissible e false N (name e false N w j) n g
  constructor
  · rintro ⟨v,k,h,hg⟩
    obtain ⟨rfl,rfl⟩ := decode e true N h
    exact ⟨_,_,rfl,hg⟩
  · rintro ⟨v,k,h,hg⟩
    obtain ⟨rfl,rfl⟩ := decode e false N h
    exact ⟨_,_,rfl,hg⟩

theorem recover (b : Bool) (T : Trees) (n : ℕ) (g : Branch.Vector) :
    Level T n g ↔ ∀ᶠ N in atTop, ∀ j, admissible e b N (selected e b N T j) n g := by
  rw [level_iff]
  constructor
  · rintro ⟨N,hN⟩
    filter_upwards [eventually_ge_atTop N] with M hM j
    exact (read_group ..).mpr (visible_mono T hM hN)
  · intro h
    obtain ⟨N,hN⟩ := h.exists
    let j : Row e N := ⟨0,(phase e N).s.property⟩
    exact ⟨N,(read_group ..).mp (hN j)⟩

def OddOnWords (b : Bool) (v : (N : ℕ) → Row e N → List Decoration.Letter) :=
  ∃ g : ℕ → Branch.Vector, (∀ n, ∀ᶠ N in atTop, ∀ j, admissible e b N (v N j) n (g n)) ∧
    (∀ n m, n ≤ m → rho n (g m) = g n) ∧ ∀ n, parity (g n) = 1

theorem branch_criterion (b : Bool) (T : Trees) :
    OddOnWords e b (fun N => selected e b N T) ↔ HasBranch T := by
  rw [← odd_iff]
  unfold OddOnWords OddThread
  simp_rw [recover e b T]

end ToralAbC.Symbolic.Rule
