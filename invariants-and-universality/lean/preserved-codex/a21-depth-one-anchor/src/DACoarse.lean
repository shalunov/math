import DARate

/-! Exact span accounting over the visited stripe cells of a single color. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Spacer Replacement Feldman Finset
open scoped Classical

variable {k s D K T U : ℕ} {a b : Fin K} (X : Track k T) (Y : Track k U)

theorem cell_rate (hs : 8 ≤ s) (hne : a ≠ b)
    (hB : 0 < span s (K*D) 1)
    (hx : ∀ i, X.x i < D * span s (K*D) 1)
    (hy : ∀ i, Y.x i < D * span s (K*D) 1)
    (he : ∀ i, raw s 1 D a (X.x i) = raw s 1 D b (Y.x i))
    (c : (X.grid Y hB).Used) :
    let G := X.grid Y hB
    s*(G.group c).card ≤ G.width X.localIndex c + G.width Y.localIndex c +
      span s (K*D) 1 := by
  intro G
  let e := G.enum c
  have mem (i) : e i ∈ G.group c := G.enum_mem c i
  have hn : 0 < (G.group c).card := card_pos.mpr (G.occupied c)
  have hc (i j) : G.cell (e i) = G.cell (e j) :=
    ((G.mem_group _ _).mp (mem i)).trans ((G.mem_group _ _).mp (mem j)).symm
  obtain ⟨d, sx, ex⟩ := X.stripe hB hx e e.strictMono hn
    (fun i j => congrArg (fun z : G.Used => z.val.1) (hc i j))
  obtain ⟨f, sy, ey⟩ := Y.stripe hB hy e e.strictMono hn
    (fun i j => congrArg (fun z : G.Used => z.val.2) (hc i j))
  have hd : rank a d ≠ rank b f := fun h => hne (rank_inj h).1
  have eq (i) :
      letter s (run s 1 (rank a d).val) (X.x (e i) % span s (K*D) 1) =
      letter s (run s 1 (rank b f).val) (Y.x (e i) % span s (K*D) 1) := by
    rw [← raw_eq a d (Nat.mod_lt _ hB), ← raw_eq b f (Nat.mod_lt _ hB), ex, ey]
    exact he _
  obtain ⟨i, j, bound⟩ := finite_rate hs _ _ hd _ _ hn sx sy eq
  have dx := X.span_dif G c (mem i) (mem j)
  have dy := Y.span_dif G c (mem i) (mem j)
  have xi := ex i
  have xj := ex j
  have yi := ey i
  have yj := ey j
  omega

theorem coarse_rate (hs : 8 ≤ s) (hne : a ≠ b)
    (hB : 0 < span s (K*D) 1)
    (hx : ∀ i, X.x i < D * span s (K*D) 1)
    (hy : ∀ i, Y.x i < D * span s (K*D) 1)
    (he : ∀ i, raw s 1 D a (X.x i) = raw s 1 D b (Y.x i)) :
    s*k ≤ 2*(T+U) + 3*span s (K*D) 1 := by
  let B := span s (K*D) 1
  let G := X.grid Y hB
  have hsum := sum_le_sum (s := univ)
    (fun c _ => cell_rate X Y hs hne hB hx hy he c)
  change ∑ c : G.Used, s*(G.group c).card ≤
    ∑ c : G.Used, (G.width X.localIndex c + G.width Y.localIndex c + B) at hsum
  rw [← mul_sum, G.mass, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, card_univ] at hsum
  have hc : Fintype.card G.Used ≤ T/B + U/B + 3 := by
    refine G.count.trans ?_
    change T/B + 2 + (U/B + 2) - 1 ≤ _
    have := Nat.zero_le (T/B)
    have := Nat.zero_le (U/B)
    omega
  have hm := Nat.mul_le_mul_right B hc
  rw [Nat.add_mul, Nat.add_mul] at hm
  have h1 := Nat.div_mul_le_self T B
  have h2 := Nat.div_mul_le_self U B
  have hx' := G.span_sum X.localIndex
  have hy' := G.span_sum Y.localIndex
  change s*k ≤ 2*(T+U) + 3*B
  omega
end ToralAbC.Symbolic.DepthOne
