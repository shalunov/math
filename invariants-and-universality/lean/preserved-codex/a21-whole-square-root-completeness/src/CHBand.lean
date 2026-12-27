import CHCursor

/-! A long band crosses the periodic join of two margins. The
opposite crop need not be aligned to any join or period. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)
variable {l : ℕ}

def beginAt (r : ℕ) := r*B.period 1+(B.period 1-B.edgeLen 1)
def band (l : ℕ) := 2*B.edgeLen 1*(l-1)*a.q

theorem edge_le (c : ℕ) : 2*B.edgeLen c ≤ B.period c := by
  rw [B.period_eq]
  exact Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) B.F.grid.hp)

theorem edge_clock {r x : ℕ} (hl : 2 ≤ l) (hx : x < 2*B.edgeLen 1*(l-1)) :
    ¬ B.F.grid.middle (B.block (B.clock (l-1) (B.beginAt r*(l-1)+x))) := by
  have hp : B.period (l-1) = B.period 1*(l-1) := by unfold period unitLen; ring
  have hh : B.edgeLen (l-1) = B.edgeLen 1*(l-1) := by unfold edgeLen unitLen; ring
  have hf : B.beginAt r*(l-1) =
      r*B.period (l-1)+(B.period (l-1)-B.edgeLen (l-1)) := by
    rw [beginAt,Nat.add_mul,Nat.sub_mul,hp,hh,Nat.mul_assoc]
  rw [B.middle_clock (by omega),hf]
  apply edge_pass (r:=r) (by have := B.edge_le (l-1); omega) (Nat.le_add_right _ _)
  rw [hh]
  exact Nat.add_lt_add_left (by rwa [← Nat.mul_assoc]) _

theorem band_guard (hl : 2 ≤ l) (hp : 64 ≤ B.F.grid.p) :
    40*a.q*(B.L*l) ≤ B.band l := by
  have hs := Nat.mul_pos s.property s.property
  have hm : B.L ≤ B.unitLen 1 := by
    rw [unitLen,mul_one]
    exact Nat.le_mul_of_pos_left _ hs
  have h₁ : l ≤ 2*(l-1) := by omega
  have h₂ : 64*B.L*l ≤ B.edgeLen 1*(2*(l-1)) := Nat.mul_le_mul (Nat.mul_le_mul hp hm) h₁
  unfold band
  linarith [Nat.mul_le_mul_right a.q h₂,Nat.zero_le (B.L*l*a.q)]

theorem band_cost (j k : B.Out) (i : B.Ix) (X Y : Replacement.Input n a B.c.val)
    (hl : 2 ≤ l) (hd : ∀ d f, ¬B.F.grid.middle (B.block d) → B.select j d i ≠ B.select k f i)
    (r p u : ℕ)
    (hx : B.beginAt r*(l*a.q)+B.band l ≤ (Decoration.twist n a B.c.val l X.w).length)
    {m : ℕ} (M : Match (B.cutProjection j i X l (B.beginAt r*(l*a.q)) (B.band l))
      (B.cutProjection k i Y l p u) m) :
    radix n*m ≤ 2*((B.cutProjection j i X l (B.beginAt r*(l*a.q)) (B.band l)).length +
      (B.cutProjection k i Y l p u).length)+5*(B.L*(l-1)) := by
  rw [← B.span_eq]
  refine scan ((by decide : 8 ≤ 4096).trans (big n)) (by omega) _ _ _ _ _
    (B.reg_cut j i X l _ _) (B.reg_cut k i Y l p u) ?_ M
  intro x y he
  rw [B.read_cut,B.read_cut] at he
  rw [B.span_eq]
  refine B.rank_ne j k _ _ i _ _ (hd _ _ ?_) he
  rw [B.aligned_start X hl (le_trans (Nat.le_add_right _ _) hx)]
  exact B.edge_clock hl (x.isLt.trans_le (B.upper_complete X hl j i))

theorem band_distance (j k : B.Out) (i : B.Ix) (X Y : Replacement.Input n a B.c.val)
    (hl : 2 ≤ l) (hp : 64 ≤ B.F.grid.p)
    (hd : ∀ d f, ¬B.F.grid.middle (B.block d) → B.select j d i ≠ B.select k f i)
    (r p u : ℕ)
    (hx : B.beginAt r*(l*a.q)+B.band l ≤ (Decoration.twist n a B.c.val l X.w).length) :
    7/8 ≤ fbar (B.cutProjection j i X l (B.beginAt r*(l*a.q)) (B.band l))
      (B.cutProjection k i Y l p u) := by
  let U := B.cutProjection j i X l (B.beginAt r*(l*a.q)) (B.band l)
  let V := B.cutProjection k i Y l p u
  obtain ⟨M⟩ := attained U V
  have hc : radix n * best U V ≤ 2*(U.length+V.length)+5*(B.L*(l-1)) :=
    B.band_cost j k i X Y hl hd r p u hx M
  have hh : 5*(B.L*(l-1)) ≤ U.length :=
    cut_big X (B.readDigit j i) hl B.Lpos (B.band_guard hl hp) hx
  have ht : 0 < U.length :=
    lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.mul_pos B.Lpos (by omega))) hh
  exact central_metric (u:=U) (v:=V) ht (by
    have := Nat.mul_le_mul_right (best U V) (big n)
    omega)

end Bank

end ToralAbC.Nested.Channel
