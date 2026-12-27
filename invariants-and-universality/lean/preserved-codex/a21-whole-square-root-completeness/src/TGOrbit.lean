import TGUngated

/-! Exact orbits of low prefixes under the actual inherited subgroup.
Representatives serve only as finite codes, independently at each level. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.TraceGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel

abbrev Trace (n d : ℕ) := Fin d → Low n
variable (T : Trees) {d n t : ℕ}

def shiftAt (T : Trees) (n d : ℕ) (g : Branch.Vector) : Trace n d :=
  fun j z => rho j.val g (label T z.val)

theorem shiftAt_zero (n d : ℕ) : shiftAt T n d 0 = 0 := by
  funext i j
  simp [shiftAt,rho]

theorem shiftAt_add (n d : ℕ) (g h : Branch.Vector) :
    shiftAt T n d (g+h) = shiftAt T n d g + shiftAt T n d h := by
  funext i j
  simp [shiftAt,rho_add]

theorem shiftAt_neg (n d : ℕ) (g : Branch.Vector) :
    shiftAt T n d (-g) = -shiftAt T n d g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← shiftAt_add,neg_add_cancel,shiftAt_zero]

def orbit (x : Trace n (t+1)) : Set (Trace n (t+1)) :=
  {y | ∃ g, present T n t g ∧ y = x+shiftAt T n (t+1) g}

theorem orbit_self (x : Trace n (t+1)) : x ∈ orbit T x :=
  ⟨0,(subgroup (cut (bits T) (active T n+1)) t).zero_mem,by rw [shiftAt_zero,add_zero]⟩

theorem orbit_push {x y : Trace n (t+1)} (h : y ∈ orbit T x) : orbit T y ⊆ orbit T x := by
  rintro z ⟨g,hg,rfl⟩
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨f+g,(subgroup (cut (bits T) (active T n+1)) t).add_mem hf hg,
    by rw [shiftAt_add,add_assoc]⟩

theorem orbit_iff {x y : Trace n (t+1)} : orbit T x = orbit T y ↔ y ∈ orbit T x := by
  constructor
  · intro he
    rw [he]; exact orbit_self T y
  · intro h
    refine Set.Subset.antisymm (orbit_push T ?_) (orbit_push T h)
    obtain ⟨f,hf,rfl⟩ := h
    exact ⟨-f,(subgroup (cut (bits T) (active T n+1)) t).neg_mem hf,
      by rw [shiftAt_neg,add_assoc,add_neg_cancel,add_zero]⟩

def orbitRep (x : Trace n (t+1)) : Trace n (t+1) :=
  Classical.choose (show (orbit T x).Nonempty from ⟨x,orbit_self T x⟩)

theorem orbitRep_mem (x : Trace n (t+1)) : orbitRep T x ∈ orbit T x :=
  Classical.choose_spec (show (orbit T x).Nonempty from ⟨x,orbit_self T x⟩)

theorem orbitRep_iff (x y : Trace n (t+1)) :
    orbitRep T x = orbitRep T y ↔ y ∈ orbit T x := by
  rw [← orbit_iff T]
  constructor
  · intro he
    have hx := (orbit_iff T).mpr (orbitRep_mem T x)
    rw [he] at hx
    exact hx.trans ((orbit_iff T).mpr (orbitRep_mem T y)).symm
  · intro he
    unfold orbitRep
    exact congrArg (fun S : {s : Set (Trace n (t+1)) // s.Nonempty} => Classical.choose S.property)
      (Subtype.ext (show (⟨orbit T x,⟨x,orbit_self T x⟩⟩ :
        {s : Set (Trace n (t+1)) // s.Nonempty}).val =
        (⟨orbit T y,⟨y,orbit_self T y⟩⟩ : {s : Set (Trace n (t+1)) // s.Nonempty}).val from he))

def lowPrefix (x : Code (n+1) d) (i : Fin d) : Trace n (i.val+1) :=
  fun j => lo (x (j.castLE i.isLt))

theorem prefix_move (x : Code (n+1) d) (i : Fin d) (g : Branch.Vector) :
    lowPrefix (act T (n+1) d g x) i = lowPrefix x i + shiftAt T n (i.val+1) g := by
  funext j
  exact lo_shift _ _ _

theorem orbit_move (x : Code (n+1) (t+1)) (i : Fin (t+1))
    {g : Branch.Vector} (hg : present T n t g) :
    orbitRep T (lowPrefix (act T (n+1) (t+1) g x) i) = orbitRep T (lowPrefix x i) := by
  symm
  apply (orbitRep_iff T _ _).mpr
  refine ⟨rho i.val g,project_group (Nat.le_of_lt_succ i.isLt) hg,?_⟩
  rw [prefix_move]
  apply congrArg
  funext j z
  exact congrArg (fun u : Branch.Vector => u (label T z.val))
    (rho_comp (Nat.le_of_lt_succ j.isLt) g).symm

end ToralAbC.Nested.TraceGauge
