import DGPass

/-! Actual decorated names driven by the changed physical ratio
and column count and by the changed program's denominators. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
open Decoration
variable (T : Trees) (e : Tolerances)
abbrev angleAt (n : ℕ) := (phaseAt T e n).a
abbrev copies (n : ℕ) := ((route T e).ell e n).val

theorem next_q (n : ℕ) : (angleAt T e (n+1)).q =
    (actual T e n).k * copies T e n * (angleAt T e n).q * (angleAt T e n).q := by
  have hc : ((route T e).step e n).k.val = (actual T e n).k :=
    congrArg (fun P : Words Bits n (angleAt T e n) (phaseAt T e n).s =>
      Twist.blocks n (angleAt T e n).q * P.c.val) (actual_entry T e n)
  rw [← hc]
  unfold angleAt phaseAt
  rw [Recipe.recurrence]
  rfl

theorem reuse_lower (n : ℕ) : 4*Scale.R (n+2)^2+2 ≤ copies T e n := by
  have h : ((alternate T).entry e n).lower ≤ copies T e n := ((route T e).parameters e n).1
  rw [actual_entry] at h
  exact (Nat.add_le_add_right (le_max_left _ _) 2).trans h

theorem many_copies (n : ℕ) : 4*Scale.R (n+1) ≤ copies T e n := by
  have h := R_triple (n+1)
  have h' := reuse_lower T e n
  nlinarith

theorem at_least_two (n : ℕ) : 2 ≤ copies T e n := (Nat.le_add_left _ _).trans (reuse_lower T e n)

theorem many_groups (n : ℕ) : 40*Scale.R (n+1) ≤ (actual T e n).F.grid.J := by
  have h : 40*Scale.R (n+1) ≤ (config T n).groups.val := by
    nlinarith [groups_large T n,R_large (n+1)]
  exact h.trans (Nat.le_mul_of_pos_left _ Stage.blocks_pos)

def fromSite (n : ℕ) (j : Row T (n+1)) (z : Fin (actual T e n).k) :=
  finCongr (actual_size T e n) (read T e n j (finCongr (actual T e n).columns z))

theorem old_field (n : ℕ) (j : Row T (n+1)) (z : Fin (actual T e n).k) (i : (actual T e n).Ix) :
    code T n (fromSite T e n j z) i = readDigit T (actual T e n) (code T (n+1) j) i z := by
  rw [fromSite,read_eq]
  rfl

theorem site_inj (n : ℕ) : Injective (fromSite T e n) := by
  intro j k h
  let B := actual T e n
  have he (z : B.Col) : stream T B (code T (n+1) j) z = stream T B (code T (n+1) k) z := by
    obtain ⟨x,rfl⟩ := (finCongr B.columns).surjective z
    have hh := congrFun h x
    rw [fromSite,fromSite,read_eq,read_eq] at hh
    exact (finCongr (actual_size T e n)).injective hh
  apply (code T (n+1)).injective
  apply B.injective
  funext z
  obtain ⟨⟨c,x⟩,rfl⟩ := finProdFinEquiv.surjective z
  erw [B.at_cell,B.at_cell]
  exact (cell_iff T B _ _ c).mp (fun y => he (finProdFinEquiv (c,y))) x

def twisted : (n : ℕ) → Row T n → List Letter
  | 0,j => [Sum.inl (finCongr Scale.initial j)]
  | n+1,j => twist n (angleAt T e n) (actual T e n).c.val (copies T e n)
    fun z => twisted n (fromSite T e n j z)

theorem size_twisted (n : ℕ) (j : Row T n) :
    (twisted T e n j).length = (angleAt T e n).q := by
  induction n with
  | zero => rw [twisted]; rfl
  | succ n ih =>
    rw [twisted]
    exact (twist_length (n:=n) (a:=angleAt T e n) (c:=(actual T e n).c.val)
      (at_least_two T e n) (fun z => ih (fromSite T e n j z))).trans (next_q T e n).symm

def blocksAt (n : ℕ) (j : Row T (n+1)) :
    Replacement.Input n (angleAt T e n) (actual T e n).c.val :=
  ⟨fun z => twisted T e n (fromSite T e n j z),fun _ => size_twisted T e n _⟩

theorem expansion (n : ℕ) (j : Row T (n+1)) :
    twisted T e (n+1) j = twist n (angleAt T e n) (actual T e n).c.val (copies T e n)
      (blocksAt T e n j).w := by rw [twisted]; rfl

end ToralAbC.Nested.DualGauge
