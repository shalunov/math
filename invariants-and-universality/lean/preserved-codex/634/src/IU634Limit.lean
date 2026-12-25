import IU634Stages

/-! # Chapter 6, Lemma 6.3.4 — the limiting array -/

namespace InvariantsUniversality.Chapter6.Thinning

noncomputable section
variable {D : Rows} (T : Schedule D)

def stage : (n : ℕ) → Stage n
  | 0 => ⟨0,le_rfl,fun _ _ _ => false,fun _ => rfl⟩
  | n+1 => (batch_exists T (stage n)).some.next

def step (n : ℕ) : Batch T (stage T n) := (batch_exists T (stage T n)).some

theorem stage_succ (n : ℕ) : stage T (n+1) = (step T n).next := rfl

theorem cut_mono : Monotone (fun n => (stage T n).cut) :=
  monotone_nat_of_le_succ fun n => (step T n).grows.le

theorem fixed {n m j i : ℕ} (hn : n ≤ m) (hj : j < (stage T n).cut)
    (hi : i < (stage T n).cut) (x : Grid) :
    (stage T m).word x j i = (stage T n).word x j i := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    exact ((step T m).preserves x (hj.trans_le (cut_mono T h))
      (hi.trans_le (cut_mono T h))).trans ih

def limitMap (x : Grid) (j i : ℕ) := (stage T (j+i+1)).word x j i

theorem limit_at {n j i : ℕ} (hj : j < (stage T n).cut) (hi : i < (stage T n).cut)
    (x : Grid) : limitMap T x j i = (stage T n).word x j i := by
  rcases le_total n (j+i+1) with h|h
  · exact fixed T h hj hi x
  · have hb := (stage T (j+i+1)).bound
    exact (fixed T h (by omega) (by omega) x).symm

theorem continuous_limit : Continuous (limitMap T) := by
  refine continuous_pi fun j => continuous_pi fun i => continuous_def.mpr fun U _ =>
    isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  let n := j+i+1
  let B := {a : ℕ | a < n}.pi (fun a => PiNat.cylinder (x a) n)
  refine ⟨B,?_,isOpen_set_pi (Set.finite_lt_nat n) (fun a _ =>
    PiNat.isOpen_cylinder (fun _ => Bool) (x a) n), fun a _ => PiNat.self_mem_cylinder (x a) n⟩
  intro y hy
  have he : Agree n y x := fun a ha => PiNat.mem_cylinder_iff.mp (hy a ha)
  change (stage T n).word y j i ∈ U
  rw [(stage T n).known he]
  exact hx

theorem limit_local (self : ∀ j, j ∈ D j) {x y : Grid} {j : ℕ}
    (he : ∀ r ∈ D j, x r = y r) : limitMap T x j = limitMap T y j := by
  have claim (n) : (stage T n).word x j = (stage T n).word y j := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step T n).locality (self j) he ih
  exact funext fun i => congrFun (claim (j+i+1)) i

/-- The entire prefix recorded upon activation, and each subsequent bit,
are recovered at positions independent of the input. -/
theorem recover_bit (j i : ℕ) :
    ∃ k ≥ i, ∀ x, limitMap T x j k = x j i := by
  rcases le_total j i with h|h
  · obtain ⟨k,hk,hk',read⟩ := (step T i).record h
    have hj : j < (stage T (i+1)).cut := Nat.lt_of_lt_of_le (by omega) (stage T _).bound
    exact ⟨k, (stage T i).bound.trans hk, fun x => (limit_at T hj hk' x).trans (read x)⟩
  · let w := step T j
    have hj : j < (stage T (j+1)).cut := Nat.lt_of_lt_of_le (by omega) (stage T _).bound
    have hi : w.m + i < (stage T (j+1)).cut :=
      Nat.lt_succ_of_le (Nat.add_le_add_left h _)
    refine ⟨w.m + i, Nat.le_add_left .., ?_⟩
    intro x
    rw [limit_at T hj hi]
    change w.write x j (w.m + i) = x j i
    simp [Batch.write, Nat.not_lt.mpr (Nat.le_add_right w.m i), h]

theorem limit_injective_row {x y : Grid} {j : ℕ}
    (h : limitMap T x j = limitMap T y j) : x j = y j := by
  funext i
  obtain ⟨k,_,read⟩ := recover_bit T j i
  exact (read x).symm.trans ((congrFun h k).trans (read y))

theorem limit_reflects {x y : Grid} {j : ℕ}
    (h : E0 (limitMap T x j) (limitMap T y j)) : E0 (x j) (y j) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun i hi => ?_⟩
  obtain ⟨k,hk,read⟩ := recover_bit T j i
  exact (read x).symm.trans ((hN k (hi.trans hk)).trans (read y))

/-- Finiteness of D j provides a common time from which the bank addresses
agree. The rest of the two output rows are then identical. -/
theorem limit_preserves (self : ∀ j, j ∈ D j) {x y : Grid} {j : ℕ}
    (h : ∀ r ∈ D j, E0 (x r) (y r)) : E0 (limitMap T x j) (limitMap T y j) := by
  classical
  let b (r : ℕ) := if hr : r ∈ D j then (h r hr).choose else 0
  let N := max (j+1) ((D j).sup b)
  have hj : j < N := Nat.lt_of_succ_le (le_max_left ..)
  have agree (n : ℕ) (hn : N ≤ n) (r) (hr : r ∈ D j) : x r n = y r n := by
    have hle : b r ≤ n := (Finset.le_sup hr).trans ((le_max_right ..).trans hn)
    apply (h r hr).choose_spec
    simpa only [b,dite_eq_left hr] using hle
  refine ⟨(stage T N).cut,fun i hi => ?_⟩
  have claim (n : ℕ) (hn : N ≤ n) (hcut : i < (stage T n).cut) :
      (stage T n).word x j i = (stage T n).word y j i := by
    induction n, hn using Nat.le_induction with
    | base => exact (Nat.not_lt.mpr hi hcut).elim
    | succ n hn ih =>
      rcases lt_or_ge i (stage T n).cut with hl|hl
      · have hj' := (hj.trans_le hn).trans_le (stage T n).bound
        exact ((step T n).preserves x hj' hl).trans
          ((ih hl).trans ((step T n).preserves y hj' hl).symm)
      · exact (step T n).tail (hj.trans_le hn) (agree n hn) (self j) hl
  have hN := (stage T N).bound.trans hi
  have ha : i < (stage T (i+1)).cut := Nat.lt_of_succ_le (stage T _).bound
  have hb := ((hj.trans_le hN).trans ha)
  rw [limit_at T hb ha, limit_at T hb ha]
  exact claim (i+1) (by omega) ha

theorem passes (l : ℕ) (x : Bool → Grid) (hx : (T l).trigger x) :
    (T l).images (limitMap T) x ∈ (T l).U := by
  obtain ⟨n,hn,hs⟩ := Test.late_split hx l
  let w := step T n
  apply w.secure l hn x hs
  intro s hj i hi
  have hm : w.m ≤ (stage T (n+1)).cut :=
    Nat.le_succ_of_le (Nat.le_add_right ..)
  unfold Test.images
  rw [limit_at T (hj.trans_le hm) (hi.trans_le hm)]
  exact (ite_eq_left hi : w.write (x s.val.2) s.val.1 i = _)

end
end InvariantsUniversality.Chapter6.Thinning
