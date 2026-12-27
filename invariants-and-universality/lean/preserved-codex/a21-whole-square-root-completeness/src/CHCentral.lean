import CHMargins

/-! Quantitative comparison at a new level. The two terminal letters
may coincide on either margin of any group. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

theorem central_cost {s p L A D a b m : ℕ} (hs : 4096 ≤ s) (hp : 64 ≤ p)
    (hL : 5*L ≤ A+D) (ha : p*a ≤ 2*A) (hb : p*b ≤ 2*D)
    (h : s*m ≤ 2*(A+D)+5*L+s*(a+b)) : 16*m ≤ A+D := by
  have h₀ : 32*(a+b) ≤ A+D := by
    linarith [Nat.mul_le_mul_right a hp,Nat.mul_le_mul_right b hp]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < s)
  linarith [Nat.mul_le_mul_left s h₀,Nat.mul_le_mul_right (A+D) hs]

theorem central_metric {A : Type} {u v : List A} (hp : 0 < u.length)
    (hm : 16 * best u v ≤ u.length + v.length) : 7/8 ≤ fbar u v := by
  have ht : 0 < u.length+v.length := Nat.add_pos_left hp _
  have hh : (16:ℝ)*best u v ≤ ↑(u.length+v.length) := by exact_mod_cast hm
  rw [fbar_eq ht,le_sub_comm,div_le_iff₀ (by positivity)]
  linarith

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

theorem central_distance (j k : B.Out) (i : B.Ix)
    (X Y : Replacement.Input n a B.c.val) (l o t p u : ℕ) (hl : 2 ≤ l)
    (hp : 64 ≤ B.F.grid.p)
    (hd : j (i.castLE B.F.grid.wide) ≠ k (i.castLE B.F.grid.wide))
    (h₁ : 2*B.period (l-1) ≤ (B.cutProjection j i X l o t).length)
    (h₂ : 2*B.period (l-1) ≤ (B.cutProjection k i Y l p u).length) :
    7/8 ≤ fbar (B.cutProjection j i X l o t) (B.cutProjection k i Y l p u) := by
  classical
  let c := l-1
  let G := B.period c
  let H := B.edgeLen c
  let A := B.cutProjection j i X l o t
  let D := B.cutProjection k i Y l p u
  let x := B.startAt X l o
  let y := B.startAt Y l p
  have hc : 0 < c := by unfold c; omega
  have hg : 0 < G := Nat.mul_pos B.npos (B.unitLen_pos hc)
  have hh : G = B.F.grid.p*(2*H) := B.period_eq _
  have hL : 5*(B.L*c) ≤ A.length + D.length := by
    have hss : B.L*c ≤ B.unitLen c := Nat.le_mul_of_pos_left _ (Nat.mul_pos s.property s.property)
    have hn := B.F.grid.gap
    have he := Nat.mul_le_mul (show 5 ≤ B.F.grid.N by omega) hss
    exact (he.trans ((Nat.le_mul_of_pos_left G (by decide : 0 < 2)).trans h₁)).trans
      (Nat.le_add_right _ _)
  refine central_metric ((Nat.mul_pos (by decide) hg).trans_le h₁)
    (central_cost (big n) hp hL (edge_fraction hg hh h₁ x) (edge_fraction hg hh h₂ y) ?_)
  rw [← B.span_eq]
  refine masked_scan ((by decide : 8 ≤ 4096).trans (big n)) hc _ _ _ _ _
    (B.reg_cut j i X l o t) (B.reg_cut k i Y l p u)
    (edges H G x A.length) (edges H G y D.length) ?_
  intro r q hr hq he
  have hs : interior H G (x+r.val) := by
    by_contra hn
    exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have ht : interior H G (y+q.val) := by
    by_contra hn
    exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  rw [B.read_cut,B.read_cut] at he
  rw [B.span_eq]
  refine B.rank_ne j k _ _ i _ _ ?_ he
  have ha := (B.middle_clock hc _).mpr hs
  have hb := (B.middle_clock hc _).mpr ht
  erw [select,select,B.F.grid.central_visible _ ha,B.F.grid.central_visible _ hb]
  exact hd

end Bank

end ToralAbC.Nested.Channel
