import DDNativeLongMargin
set_option warningAsError true
open ToralAbC Set MeasureTheory Filter
open scoped ENNReal Topology Classical
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration Variable ToralAbC.Nested.Descent.Shift

theorem privateNextOrbit_coarse (T : Trees) (e : Tolerances) (n : ℕ)
    (z : Sites T e n) (j : Row T (n+1)) (s t : ℕ)
    (ht : t < copies T e n*(angleAt T e n).q) (u v : ℝ) :
    let a := angleAt T e n
    let G := (entryAt T e n).instruction.grid e
    let W := copies T e n*a.q
    let m := G.k.val*W*s+(atSite T e n z).val*W+t
    let c := (m*a.p+s)%a.q
    privateNextOrbit T e n z j s t u v =
      (((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus
        (πT (shift ((c : ℝ)/a.q)
          (G.point (atSite T e n z,atRow T e n j) ((t+u)/(copies T e n*a.q)) v)))) := by
  intro a G W m c
  rw [privateNextOrbit_in_chart]
  congr 1
  apply Prod.ext
  · simp only [πT,shift,Grid.point,Grid.pt,Prod.fst_add,Int.cast_natCast]
    have hh := torus_horizontal_address G.k.val (copies T e n) a.q a.p s
      (atSite T e n z).val t (atSite T e n z).isLt ht a.pos u
    rw [add_comm ((↑↑(atSite T e n z) + (↑t + u) / (↑(copies T e n) * ↑a.q)) / G.width)]
    have hW : ((W : ℕ) : ℝ) = (copies T e n : ℝ)*a.q := by simp [W,Nat.cast_mul]
    have hwidth : G.width = (G.k.val : ℝ)*a.q := rfl
    dsimp only at hh
    rw [← hW,hwidth]
    exact hh
  · simp [G,πT,shift,Grid.point,Grid.pt]

noncomputable def windowMargin (T : Trees) (e : Tolerances) (n K : ℕ) : ℝ :=
  ((entryAt T e n).instruction.grid e).ε +
    (K : ℝ)/((copies T e n : ℝ)*(angleAt T e n).q)

theorem actual_stageItinerary_agree_window (T : Trees) (e : Tolerances) (n K : ℕ) (x : Torus)
    (hS : x ∉ longSpacer T e n K) (hB : x ∉ longBoundary T e n (windowMargin T e n K)) :
    ∀ i : ℤ, i.natAbs ≤ K → stageItinerary T e n x i = stageItinerary T e (n+1) x i := by
  obtain ⟨s,d,b,j,t,u,v,hu,hu',hv,hv',ht₁,ht₂,hx⟩ := exists_long_address T e n K x hS
  let z := finCongr (actual T e n).columns (finProdFinEquiv (d,b))
  change privateNextOrbit T e n z j s.val t u v = x at hx
  rw [← hx] at hB ⊢
  let a := angleAt T e n
  let G := (entryAt T e n).instruction.grid e
  have ht : t < copies T e n*a.q := lt_of_le_of_lt (Nat.le_add_right _ _) ht₂
  have hC := privateNextOrbit_longCore T e n z j s.val t (windowMargin T e n K) ht u v hu hu' hv hv' hB
  have hp : (0:ℝ) < (copies T e n : ℝ)*a.q := by
    exact mul_pos (by exact_mod_cast ((route T e).ell e n).property) (by exact_mod_cast a.pos)
  have hK : (0:ℝ) ≤ K/((copies T e n : ℝ)*a.q) := by positivity
  have hvCore : G.inner v := by
    dsimp only [windowMargin] at hC
    exact ⟨by linarith [hC.2.1],by linarith [hC.2.2]⟩
  intro i hi
  have hf : physicalLabel T e n (((stageLift T e n).torus^i)
      (privateNextOrbit T e n z j s.val t u v)) =
      physicalLabel T e n (((stageLift T e (n+1)).torus^i)
      (privateNextOrbit T e n z j s.val t u v)) := by
    rw [privateNextOrbit_coarse T e n z j s.val t ht u v]
    apply actual_adjacent_label_uniform_window T e n _ K _ _ _ _ _ hvCore i hi
    · exact hC.1.1
    · dsimp only [windowMargin] at hC
      linarith [hC.1.2]
  obtain ⟨t',hTime,ht'₀,ht'₁⟩ := thick_interior_shifts ht₁ ht₂ i hi
  have hd₀ : (-(K : ℝ)) ≤ i := by exact_mod_cast (show -(K : ℤ) ≤ i by omega)
  have hd₁ : (i : ℝ) ≤ K := by exact_mod_cast (show i ≤ (K : ℤ) by omega)
  have heT : ((t' : ℝ)+u)/((copies T e n : ℝ)*a.q) =
      ((t : ℝ)+u)/((copies T e n : ℝ)*a.q) + (i : ℝ)/((copies T e n : ℝ)*a.q) := by
    rw [show (t' : ℝ) = (t : ℝ)+i by exact_mod_cast hTime,← add_div]
    congr 1
    ring
  have hue : G.inner (((t' : ℝ)+u)/((copies T e n : ℝ)*a.q)) := by
    rw [heT]
    have hh₀ := div_le_div_of_nonneg_right hd₀ hp.le
    have hh₁ := div_le_div_of_nonneg_right hd₁ hp.le
    rw [neg_div] at hh₀
    dsimp only [windowMargin] at hC
    exact ⟨by linarith [hC.1.1],by linarith [hC.1.2]⟩
  unfold stageItinerary
  rw [hf,privateNextOrbit_shift_time T e n z j s.val t t' i hTime u v]
  exact adjacent_label_for_internal_time T e n s d b j t' ht'₀ ht'₁ u v hu hu' hv hv' hue hvCore

#print axioms actual_stageItinerary_agree_window
end ToralAbC.Nested.DualGauge.Native
