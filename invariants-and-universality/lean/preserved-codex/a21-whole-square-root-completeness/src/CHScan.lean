import CHVaried

/-! Independent crop origins. We pay one cell for the final pair
and at most two additional cells on each side for arbitrary phase. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

variable {s N t : ℕ} {α : Type} {u v : List α} {m : ℕ}

theorem shift_stream (hp : 0 < span s N t) (o x : ℕ) (r : ℕ → Fin N) :
    stream s t (fun d => r (d+o/span s N t)) (o%span s N t+x) = stream s t r (o+x) := by
  let L := span s N t
  have h : o+x = o%L+x + L*(o/L) := by have := Nat.mod_add_div o L; omega
  unfold stream
  conv_rhs => rw [h,Nat.add_mul_div_left _ _ hp,Nat.add_mul_mod_self_left]

theorem shift_cell (o x L : ℕ) (hp : 0 < L) :
    (o%L+x)/L + o/L = (o+x)/L := by
  have h : o+x = o%L+x + L*(o/L) := by have := Nat.mod_add_div o L; omega
  conv_rhs => rw [h,Nat.add_mul_div_left _ _ hp]

def regular (s t : ℕ) (r : ℕ → Fin N) (o : ℕ) (u : List α) (f : α → ℕ) :=
  ∀ i j : Fin u.length, (o+i.val)/span s N t = (o+j.val)/span s N t →
    (stream s t r (o+i.val) = stream s t r (o+j.val) ↔ f (u.get i) = f (u.get j))

theorem scan (hs : 8 ≤ s) (ht : 0 < t) (r q : ℕ → Fin N) (o p : ℕ) (f : α → ℕ)
    (hu : regular s t r o u f) (hv : regular s t q p v f)
    (hd : ∀ (i : Fin u.length) (j : Fin v.length), u.get i = v.get j →
      r ((o+i.val)/span s N t) ≠ q ((p+j.val)/span s N t)) (M : Match u v m) :
    s*m ≤ 2*(u.length+v.length)+5*span s N t := by
  cases m with
  | zero => simp
  | succ m =>
    let L := span s N t
    have hp : 0 < L := Nat.mul_pos (pow_pos (by omega) _) ht
    let x := fun i => o%L+track M.left i
    let y := fun i => p%L+track M.right i
    have hx : StrictMonoOn x (Set.Iic m) :=
      fun _ hi _ hj h => Nat.add_lt_add_left (track_mono M.left hi hj h) _
    have hy : StrictMonoOn y (Set.Iic m) :=
      fun _ hi _ hj h => Nat.add_lt_add_left (track_mono M.right hi hj h) _
    have h := varied hs ht (fun d => r (d+o/L)) (fun d => q (d+p/L)) x y m hx hy
      (by
        intro i _ h₁ h₂
        let a : Fin (m+1) := ⟨min i m,by omega⟩
        let b : Fin (m+1) := ⟨min (i+1) m,by omega⟩
        have hh : (o+(M.left a).val)/L = (o+(M.left b).val)/L := by
          rw [← shift_cell _ _ _ hp,← shift_cell _ (M.left b).val _ hp]
          exact congrArg (· + o/L) h₁
        have hk : (p+(M.right a).val)/L = (p+(M.right b).val)/L := by
          rw [← shift_cell _ _ _ hp,← shift_cell _ (M.right b).val _ hp]
          exact congrArg (· + p/L) h₂
        have ha := hu _ _ hh
        rw [M.letters a,M.letters b] at ha
        unfold x y
        rw [shift_stream hp,shift_stream hp,shift_stream hp,shift_stream hp]
        exact ha.trans (hv _ _ hk).symm)
      (by
        intro i _
        unfold x y
        rw [shift_cell _ _ _ hp,shift_cell _ _ _ hp]
        exact hd _ _ (M.letters ⟨min i m,by omega⟩))
    change s*(m+1) ≤ x m+y m+L*(x m/L+y m/L+1) at h
    rw [Nat.mul_add L,Nat.mul_add L,mul_one] at h
    have hx' : x m < L+u.length := Nat.add_lt_add (Nat.mod_lt o hp) (M.left _).isLt
    have hy' : y m < L+v.length := Nat.add_lt_add (Nat.mod_lt p hp) (M.right _).isLt
    have := Nat.mul_div_le (x m) L
    have := Nat.mul_div_le (y m) L
    change s*(m+1) ≤ 2*(u.length+v.length)+5*L
    omega

end ToralAbC.Nested.Channel
