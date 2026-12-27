import VBits

/-! The finite-support group translates each prefix through the actual
predecessor map. The newest coordinate detects every nonzero vector. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

variable {T : Trees} {n t : ℕ} {g : Branch.Vector}

theorem rho_same (h : present T n t g) : rho t g = g := by
  unfold rho
  refine (Finsupp.mapDomain_congr (g := id) ?_).trans Finsupp.mapDomain_id
  intro u hu
  have he := ((observed_at T n t _).mp (h hu)).1
  rw [← he,List.take_length]
  rfl

theorem sample_free (h : present T n t g) (he : sample T n g = 0) : g = 0 := by
  ext u
  by_cases hu : u ∈ g.support
  · obtain ⟨_,i,hi,rfl⟩ := (observed_at T n t _).mp (h hu)
    have hh := congrFun he ⟨i,hi.trans (room n)⟩
    simpa only [sample,hi,ite_true,Pi.zero_apply,label,Finsupp.zero_apply] using hh
  · exact Finsupp.notMem_support_iff.mp hu

def mask (T : Trees) (n d : ℕ) (g : Branch.Vector) : Code n d :=
  fun i => sample T n (rho i.val g)

def act (T : Trees) (n d : ℕ) (g : Branch.Vector) : Perm (Code n d) :=
  Equiv.addRight (mask T n d g)

theorem act_zero (T : Trees) (n d : ℕ) (x : Code n d) : act T n d 0 x = x := by
  change x + mask T n d 0 = x
  have hm : mask T n d 0 = 0 := by
    funext i j
    simp [mask,sample,rho]
  rw [hm,add_zero]

theorem act_add (T : Trees) (n d : ℕ) (g h : Branch.Vector) (x : Code n d) :
    act T n d (g+h) x = act T n d g (act T n d h x) := by
  have hm : mask T n d (g+h) = mask T n d g + mask T n d h := by
    funext i j
    simp only [mask,rho_add,sample,Pi.add_apply,Finsupp.add_apply]
    split <;> simp
  change x + mask T n d (g+h) = x + mask T n d h + mask T n d g
  rw [hm,add_assoc,add_comm (mask T n d h)]

theorem act_free (h : present T n t g) (x : Code n (t+1))
    (he : act T n (t+1) g x = x) : g = 0 := by
  have h0 : mask T n (t+1) g = 0 := add_left_cancel (he.trans (add_zero x).symm)
  have hx : sample T n (rho t g) = 0 := congrFun h0 (Fin.last t)
  rw [rho_same h] at hx
  exact sample_free h hx

def trim {n d u : ℕ} (h : d ≤ u) (x : Code n u) : Code n d :=
  fun i => x (i.castLE h)

theorem subordinate (T : Trees) (n d : ℕ) (hd : d+1 ≤ t) (g : Branch.Vector) (x : Code n t) :
    trim hd (act T n t g x) = act T n (d+1) (rho d g) (trim hd x) := by
  funext i
  change x (i.castLE hd) + sample T n (rho i.val g) =
    x (i.castLE hd) + sample T n (rho i.val (rho d g))
  rw [rho_comp (Nat.le_of_lt_succ i.isLt)]

theorem include_old (h : present T n t g) : present T (n+1) t g :=
  visible_mono T (Nat.succ_le_succ ((active_increasing T).monotone (Nat.le_succ n))) h

theorem project_group {d : ℕ} (hd : d ≤ t) (h : present T n t g) :
    present T n d (rho d g) := visible_rho hd h

end ToralAbC.Nested.Variable
