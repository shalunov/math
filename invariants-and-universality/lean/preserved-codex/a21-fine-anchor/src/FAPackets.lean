import DAAnchor

/-! Physical and column coordinates of one color. The finer grid
is computed before any endpoints are rounded. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne.Fine
open Spacer Replacement Feldman Finset Rule
open scoped Classical

variable {m k T U l L : ℕ} (X : Track m T) (Y : Track m U)

def subtrack (r : Fin k ↪o Fin m) : Track k T where
  x i := X.x (r i)
  inc := X.inc.comp r.strictMono
  base := X.base
  lo i := X.lo (r i)
  hi i := X.hi (r i)

theorem double_floor (hl : 0 < l) (hL : 0 < L) (r : Fin k ↪o Fin m)
    (hr : StrictMono (fun i => X.bin hl (r i))) {i j : Fin k}
    (he : (subtrack X r).bin (Nat.mul_pos hl hL) i =
      (subtrack X r).bin (Nat.mul_pos hl hL) j) :
    (X.floorStream hl r hr).bin hL i = (X.floorStream hl r hr).bin hL j := by
  apply Fin.ext
  change X.x (r i) / l / L - X.base / l / L = X.x (r j) / l / L - X.base / l / L
  simp only [Nat.div_div_eq_div_mul]
  exact congrArg Fin.val he

theorem subgrid (hl : 0 < l) (hL : 0 < L) (r : Fin k ↪o Fin m)
    (hr : StrictMono (fun i => X.bin hl (r i)))
    (hs : StrictMono (fun i => Y.bin hl (r i))) :
    let G := (subtrack X r).grid (subtrack Y r) (Nat.mul_pos hl hL)
    let P := X.floorStream hl r hr
    let Q := Y.floorStream hl r hs
    ∀ i j, G.cell i = G.cell j →
      P.bin hL i = P.bin hL j ∧ Q.bin hL i = Q.bin hL j := by
  intro G P Q i j he
  exact ⟨double_floor X hl hL r hr (congrArg (fun a : G.Used => a.val.1) he),
    double_floor Y hl hL r hs (congrArg (fun a : G.Used => a.val.2) he)⟩

theorem exposure (hl : 0 < l) (hL : 0 < L) (r : Fin k ↪o Fin m) :
    let G := (subtrack X r).grid (subtrack Y r) (Nat.mul_pos hl hL)
    Fintype.card G.Used * (l*L) ≤ T + U + 3*(l*L) := by
  intro G
  have hc : Fintype.card G.Used ≤ T/(l*L) + U/(l*L) + 3 := by
    refine G.count.trans ?_
    change T/(l*L) + 2 + (U/(l*L) + 2) - 1 ≤ _
    have := Nat.zero_le (T/(l*L))
    have := Nat.zero_le (U/(l*L))
    omega
  have hm := Nat.mul_le_mul_right (l*L) hc
  rw [Nat.add_mul, Nat.add_mul] at hm
  have ht := Nat.div_mul_le_self T (l*L)
  have hu := Nat.div_mul_le_self U (l*L)
  omega
end ToralAbC.Symbolic.DepthOne.Fine
