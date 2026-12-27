import DGGap

/-! Independent arbitrary partial crop starts and end lengths. The
candidate rank sequence is taken on the actual absolute copy clock. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)
variable (j : B.Out) (i : B.Ix)

def scaleAt (m : ℕ) :=
  let c : B.Cell := ⟨m%B.cells,Nat.mod_lt _ B.cells_pos⟩
  B.idAt (localRow T B j c) c i

theorem clock_mode {c x : ℕ} (z : Fin B.k) (hz : z.val = x/c%B.k) :
    physical T B j z = B.readAt (localRow T B j (B.clock c x)) c x := by
  let y := finCongr B.columns z
  have hy : y.val = x/c%(B.cells*B.L) := hz.trans (by rw [B.columns])
  have h₁ : y.divNat = B.clock c x := by
    apply Fin.ext
    change y.val/B.L = x/(B.L*c)%B.cells
    rw [hy,Nat.mod_mul_left_div_self,Nat.div_div_eq_div_mul,mul_comm c]
  change B.emit (localRow T B j y.divNat) y = _
  rw [h₁]
  exact (B.ordered _ z).symm.trans (B.clock_formula z hz _)

theorem at_tick (c x : ℕ) :
    Channel.stream (radix n) c (scaleAt T B j i) x =
      Channel.stream (radix n) c (B.extendId (localRow T B j (B.clock c x)) i) x := by
  rw [Channel.stream,Channel.stream,B.span_eq]
  rfl

def readDigit (z : Fin B.k) := B.F.oldCode (physical T B j z) i
def projection (X : Replacement.Input n a B.c.val) (l o t : ℕ) :=
  X.preword (readDigit T B j i) l o t

variable (X : Replacement.Input n a B.c.val) (l o t : ℕ)
theorem projected_get (u : Fin (projection T B j i X l o t).length) :
    let x := B.startAt X l o + u.val
    (projection T B j i X l o t).get u = B.F.oldCode
      (B.readAt (localRow T B j (B.clock (l-1) x)) (l-1) x) i := by
  obtain ⟨z,hz,he⟩ := DepthTwo.preword_get X (readDigit T B j i) l o t u
  exact he.trans (congrArg (fun y => B.F.oldCode y i) (clock_mode T B j z hz))

theorem phased :
    regular (radix n) (l-1) (scaleAt T B j i) (B.startAt X l o)
      (projection T B j i X l o t) Bank.high := by
  intro u v h
  have hh := h
  rw [B.span_eq] at hh
  have hc : B.clock (l-1) (B.startAt X l o + u.val) =
      B.clock (l-1) (B.startAt X l o + v.val) := Fin.ext (congrArg (·%B.cells) hh)
  rw [projected_get,projected_get,at_tick,at_tick]
  rw [hc]
  exact B.same_tick _ _ _ _ i h

theorem projection_distance (k : B.Out) (Y : Replacement.Input n a B.c.val)
    (p u : ℕ) (hl : 2 ≤ l) (hd : firstGap B j k i)
    (long : 5*(B.L*(l-1)) ≤ (projection T B j i X l o t).length +
      (projection T B k i Y l p u).length) :
    1-6/(radix n:ℝ) ≤ fbar (projection T B j i X l o t) (projection T B k i Y l p u) := by
  obtain ⟨M⟩ := attained (projection T B j i X l o t) (projection T B k i Y l p u)
  have hh := scan ((by decide : 8 ≤ 4096).trans (big n)) (by omega : 0 < l-1) _ _ _ _ _
    (phased T B j i X l o t) (phased T B k i Y l p u) (by
      intro x y he
      rw [projected_get,projected_get] at he
      rw [B.span_eq]
      exact disjoint T B j k i hd (B.clock (l-1) (B.startAt X l o+x.val))
        (B.clock (l-1) (B.startAt Y l p+y.val)) _ _ he) M
  rw [B.span_eq] at hh
  have h₀ : 0 < radix n := (by decide : 0 < 4096).trans_le (big n)
  generalize projection T B j i X l o t = A, projection T B k i Y l p u = C at long hh ⊢
  have hp : 0 < A.length + C.length :=
    lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.mul_pos B.Lpos (by omega))) long
  have hm : radix n * best A C ≤ 3*(A.length+C.length) := by omega
  have hv : (radix n:ℝ) * best A C ≤ 3 * ↑(A.length+C.length) := by exact_mod_cast hm
  rw [fbar_eq hp]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end ToralAbC.Nested.DualGauge
