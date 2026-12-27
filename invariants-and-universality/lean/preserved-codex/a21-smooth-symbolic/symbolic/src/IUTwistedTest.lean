import IUReversing
import IUReadback
import IUClasses

/-! Formula (5.2) on the current letters, tested by actual membership in
each finite twisted language. The inherited lower quotient actions are a
separate requirement and are not inferred from this test. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Symbolic.Rule
open Branch Decoration
variable (e : Tolerances) (T : Trees) (n r : ℕ)

abbrev stageGroup := GroupAt (cut (bits T) (n+1)) r

def relabel (g : stageGroup T n r) : Perm (Row e n) :=
  let p := finCongr (realized n e)
  p.symm.trans ((action _ r g).trans p)

def reflected (b : Bool) (g : stageGroup T n r) (j : Row e (n+1)) :=
  join e b n fun i =>
    selected e b n T (relabel e T n r g (child e T n j i.rev))

theorem reflected_iff (b : Bool) (g : stageGroup T n r) (j k : Row e (n+1)) :
    selected e b (n+1) T k = reflected e T n r b g j ↔
      ∀ i, child e T n k i = relabel e T n r g (child e T n j i.rev) := by
  change join e b n (fun i => selected e b n T (child e T n k i)) =
    join e b n (fun i => selected e b n T (relabel e T n r g (child e T n j i.rev))) ↔ _
  constructor
  · intro he
    have hh := join_inj e b n
      (fun i => name_length e b n (cut (bits T) n) (child e T n k i))
      (fun i => name_length e b n (cut (bits T) n)
        (relabel e T n r g (child e T n j i.rev))) he
    exact fun i => (decode e b n (congrFun hh i)).2
  · exact fun h => congrArg (join e b n) (funext fun i => congrArg (selected e b n T) (h i))

def Appears (b : Bool) (g : stageGroup T n r) :=
  ∀ j, reflected e T n r b g j ∈ language e b (n+1) (cut (bits T) (n+1))

theorem in_language (b : Bool) (g : stageGroup T n r) :
    Appears e T n r b g ↔ Reverses (realized n e) (rule e n) (cut (bits T) (n+1)) r g := by
  let p := finCongr (height_next n e)
  constructor
  · intro h j
    obtain ⟨k,hk⟩ := h (p.symm j)
    have hh := (reflected_iff e T n r b g _ k).mp hk
    refine ⟨p k,fun i => ?_⟩
    let f := (rule e n).letters (cut (bits T) (n+1))
    have eq : f (i,p k) = relabel e T n r g (f (i.rev,p (p.symm j))) := hh i
    rw [p.apply_symm_apply] at eq
    exact eq
  · intro h j
    obtain ⟨k,hk⟩ := h (p j)
    refine ⟨p.symm k,(reflected_iff e T n r b g j (p.symm k)).mpr (fun i => ?_)⟩
    let f := (rule e n).letters (cut (bits T) (n+1))
    change f (i,p (p.symm k)) = relabel e T n r g (f (i.rev,p j))
    rw [p.apply_symm_apply]
    exact hk i

theorem transfer_test (g : stageGroup T n r) :
    Appears e T n r false g ↔ Appears e T n r true g :=
  (in_language e T n r false g).trans (in_language e T n r true g).symm

def ReflectionThread (b : Bool) :=
  ∃ g : ℕ → Branch.Vector, (∀ r t, r ≤ t → rho r (g t) = g r) ∧
    ∀ r, ∀ᶠ n in atTop, ∃ z : stageGroup T n r,
      z.val = g r ∧ Appears e T n r b z

theorem reflected_branch (b : Bool) : ReflectionThread e T b ↔ HasBranch T := by
  rw [← reverses_iff_branch e T]
  unfold ReflectionThread ReversingThread
  simp_rw [in_language]

end ToralAbC.Symbolic.Rule
