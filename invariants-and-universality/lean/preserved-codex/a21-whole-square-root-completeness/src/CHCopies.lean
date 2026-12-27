import CHClock

/-! Projected complete old occurrences for arbitrary independent physical
crops, with actual turn and copy arithmetic. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)
variable (j : B.Out) (i : B.Ix)

def readDigit (z : Fin B.k) := B.F.oldCode (B.physical j z) i
def cutProjection (X : Replacement.Input n a B.c.val) (l o t : ℕ) :=
  X.preword (B.readDigit j i) l o t

variable (X : Replacement.Input n a B.c.val) (l o t : ℕ)

def startAt := Replacement.jump a.q (X.offset l o)

theorem read_cut (u : Fin (B.cutProjection j i X l o t).length) :
    (B.cutProjection j i X l o t).get u = B.F.oldCode
      (B.readAt j (l-1) (B.startAt X l o + u.val)) i := by
  obtain ⟨z,hz,he⟩ := DepthTwo.preword_get X (B.readDigit j i) l o t u
  exact he.trans (congrArg (fun y => B.F.oldCode y i) (B.clock_formula z hz j))

def high (x : Vec n) := (split (prior n) x).2.val

theorem reg_cut : regular (radix n) (l-1) (B.extendId j i) (B.startAt X l o)
    (B.cutProjection j i X l o t) high := by
  intro u v h
  rw [B.read_cut,B.read_cut]
  exact B.same_tick _ _ _ j i h

theorem compare_cuts (k : B.Out) (Y : Replacement.Input n a B.c.val)
    (p u : ℕ) (hl : 2 ≤ l)
    (hd : ∀ d f, B.select j d i ≠ B.select k f i) {m : ℕ}
    (M : Match (B.cutProjection j i X l o t) (B.cutProjection k i Y l p u) m) :
    radix n*m ≤ 2*((B.cutProjection j i X l o t).length +
      (B.cutProjection k i Y l p u).length)+5*(B.L*(l-1)) := by
  rw [← B.span_eq]
  refine scan ((by decide : 8 ≤ 4096).trans (big n)) (by omega) _ _ _ _ _
    (B.reg_cut j i X l o t) (B.reg_cut k i Y l p u) ?_ M
  intro x y he
  rw [B.read_cut,B.read_cut] at he
  rw [B.span_eq]
  exact B.rank_ne j k _ _ i _ _ (hd _ _) he

theorem cut_distance (k : B.Out) (Y : Replacement.Input n a B.c.val)
    (p u : ℕ) (hl : 2 ≤ l) (hd : ∀ d f, B.select j d i ≠ B.select k f i)
    (long : 5*(B.L*(l-1)) ≤ (B.cutProjection j i X l o t).length +
      (B.cutProjection k i Y l p u).length) :
    1-6/(radix n:ℝ) ≤ fbar (B.cutProjection j i X l o t) (B.cutProjection k i Y l p u) := by
  obtain ⟨M⟩ := attained (B.cutProjection j i X l o t) (B.cutProjection k i Y l p u)
  have hc := B.compare_cuts j i X l o t k Y p u hl hd M
  have h₀ : 0 < radix n := (by decide : 0 < 4096).trans_le (big n)
  generalize B.cutProjection j i X l o t = A, B.cutProjection k i Y l p u = C at long hc ⊢
  have hp : 0 < A.length + C.length :=
    lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.mul_pos B.Lpos (by omega))) long
  have hm : radix n * best A C ≤ 3*(A.length+C.length) := by omega
  have hv : (radix n:ℝ) * best A C ≤ 3 * ↑(A.length+C.length) := by exact_mod_cast hm
  rw [fbar_eq hp]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end Bank

end ToralAbC.Nested.Channel
