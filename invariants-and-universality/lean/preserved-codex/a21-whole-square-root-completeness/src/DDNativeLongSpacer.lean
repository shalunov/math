import DDNativeLongWindow
set_option warningAsError true
open ToralAbC Set MeasureTheory Filter
open scoped ENNReal Topology Classical
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration Variable ToralAbC.Nested.Descent.Shift

def endSegment (W L : ℕ) (b : Bool) (d : ℕ) : ℕ :=
  if b then W-min W L+d else d

theorem endSegment_covers {W K q t : ℕ} (ht : t < W)
    (h : t < q+K ∨ W ≤ t+(q+K)) :
    ∃ b : Bool, ∃ d : Fin (min W (q+K)), endSegment W (q+K) b d.val = t := by
  rcases h with h|h
  · exact ⟨false,⟨t,Nat.lt_min.mpr ⟨ht,h⟩⟩,rfl⟩
  · refine ⟨true,⟨t-(W-min W (q+K)),?_⟩,?_⟩
    · have h₁ := Nat.min_le_left W (q+K)
      have h₂ : W-min W (q+K) ≤ t := by omega
      omega
    · change W-min W (q+K)+(t-(W-min W (q+K))) = t
      omega

theorem thick_interior_shifts {W K q t : ℕ}
    (hl : q+K ≤ t) (hr : t+(q+K) < W) (i : ℤ) (hi : i.natAbs ≤ K) :
    ∃ t' : ℕ, (t' : ℤ) = t+i ∧ q ≤ t' ∧ t'+q < W := by
  have hn : 0 ≤ (t : ℤ)+i := by omega
  refine ⟨((t : ℤ)+i).toNat,Int.toNat_of_nonneg hn,?_,?_⟩ <;> omega

noncomputable def longBadColumns (T : Trees) (e : Tolerances) (n K : ℕ) :
    Finset (Fin (angleAt T e (n+1)).q) :=
  let a := angleAt T e n
  let B := actual T e n
  let l := copies T e n
  let A := angleAt T e (n+1)
  let ι := Fin a.q × Fin (Twist.blocks n a.q) × Fin B.c.val × Bool × Fin (min (l*a.q) (a.q+K))
  (Finset.univ : Finset ι).image fun ⟨i,d,b,side,s⟩ =>
    let m := Paired.Native.cellBase a.q l i d b + endSegment (l*a.q) (a.q+K) side s.val
    ⟨(m*A.p)%A.q, Nat.mod_lt _ A.pos⟩

noncomputable def longSpacer (T : Trees) (e : Tolerances) (n K : ℕ) : Set Torus :=
  {x | (actualGridAddress T e (n+1) x).1 ∈ longBadColumns T e n K}

theorem longSpacer_measure_le (T : Trees) (e : Tolerances) (n K : ℕ) :
    (area (longSpacer T e n K)).toReal ≤
      (2 : ℝ)*((angleAt T e n).q+K)/((copies T e n : ℝ)*(angleAt T e n).q) := by
  let a := angleAt T e n
  let B := actual T e n
  let l := copies T e n
  have hcard : (longBadColumns T e n K).card ≤ a.q*(Twist.blocks n a.q*(B.c.val*(2*(a.q+K)))) := by
    unfold longBadColumns
    apply Finset.card_image_le.trans
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.min_le_right (l*a.q) (a.q+K)))))
  change (area {x : Torus | coordinateIndex ⟨(angleAt T e (n+1)).q,(angleAt T e (n+1)).pos⟩
    (physicalChart T e (n+1) x).1 ∈ longBadColumns T e n K}).toReal ≤ _
  rw [selected_physical_columns,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)]
  have hrg : ((longBadColumns T e n K).card : ℝ) ≤
      (a.q : ℝ)*((Twist.blocks n a.q : ℝ)*((B.c.val : ℝ)*(2*((a.q : ℝ)+K)))) := by
    exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hrg (by positivity)).trans ?_
  apply le_of_eq
  rw [next_q]
  change (a.q : ℝ)*((Twist.blocks n a.q : ℝ)*((B.c.val : ℝ)*(2*((a.q : ℝ)+K)))) *
    (1 / (((Twist.blocks n a.q*B.c.val)*l*a.q*a.q : ℕ) : ℝ)) = _
  have hq : (0:ℝ) < a.q := Nat.cast_pos.mpr a.pos
  have hk : (0:ℝ) < Twist.blocks n a.q :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) a.pos)
  have hc : (0:ℝ) < B.c.val := Nat.cast_pos.mpr B.c.property
  have hl : (0:ℝ) < l := Nat.cast_pos.mpr ((route T e).ell e n).property
  push_cast
  change _ = 2*((a.q : ℝ)+K)/((l : ℝ)*a.q)
  field_simp

#print axioms longSpacer_measure_le
theorem privateNextOrbit_shift_time (T : Trees) (e : Tolerances) (n : ℕ)
    (z : Sites T e n) (j : Row T (n+1)) (r t t' : ℕ) (i : ℤ)
    (hi : (t' : ℤ) = t+i) (u v : ℝ) :
    ((stageLift T e (n+1)).torus ^ i) (privateNextOrbit T e n z j r t u v) =
      privateNextOrbit T e n z j r t' u v := by
  rw [privateNextOrbit_in_chart,privateNextOrbit_in_chart,stage_orbit_on_plane]
  obtain ⟨hQ,hP⟩ := phase_next_qp T e n
  have hA : (angleAt T e (n+1)).val =
      (((angleAt T e n).p*(((entryAt T e n).instruction.grid e).k.val*
        (copies T e n*(angleAt T e n).q))+1 : ℕ) : ℝ) /
        ((((entryAt T e n).instruction.grid e).k.val*(copies T e n*(angleAt T e n).q)*
        (angleAt T e n).q : ℕ) : ℝ) := by
    rw [Angle.val,hP,hQ]
  congr 2
  apply Prod.ext
  · simp only [shift,Prod.fst_add]
    have hc : (t' : ℝ) = (t : ℝ)+i := by exact_mod_cast hi
    rw [hA]
    push_cast
    rw [hc]
    ring
  · simp [shift]

theorem adjacent_label_for_internal_time (T : Trees) (e : Tolerances) (n : ℕ)
    (i : Fin (angleAt T e n).q) (d : Fin (Twist.blocks n (angleAt T e n).q))
    (b : Fin (actual T e n).c.val) (j : Row T (n+1)) (t : ℕ)
    (hlo : (angleAt T e n).q ≤ t)
    (hhi : t+(angleAt T e n).q < copies T e n*(angleAt T e n).q)
    (u v : ℝ) (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : v ≤ 1)
    (hU : ((entryAt T e n).instruction.grid e).inner ((t+u)/(copies T e n*(angleAt T e n).q)))
    (hV : ((entryAt T e n).instruction.grid e).inner v) :
    let z := finCongr (actual T e n).columns (finProdFinEquiv (d,b))
    let x := privateNextOrbit T e n z j i.val t u v
    physicalLabel T e n x = physicalLabel T e (n+1) x := by
  intro z x
  let a := angleAt T e n
  let ρ := residue n a i.val d.val
  have hρ : ρ ≤ a.q := Nat.le_of_lt (Nat.mod_lt _ a.pos)
  have hl : 1 ≤ copies T e n := ((route T e).ell e n).property
  change a.q ≤ t at hlo
  change t+a.q < copies T e n*a.q at hhi
  have hmid₀ : a.q-ρ ≤ t := by omega
  have hmid₁ : t < copies T e n*a.q-ρ := by omega
  obtain ⟨copy,μ,hcopy⟩ := inside_middle_copy a.pos hρ hl hmid₀ hmid₁
  have h := adjacent_physicalLabel_on_copy T e n j i d b copy μ u v hu hu' hv hv'
  rw [hcopy] at hU
  dsimp only [x,z]
  rw [hcopy]
  exact h hU hV

#print axioms privateNextOrbit_shift_time
#print axioms adjacent_label_for_internal_time
end ToralAbC.Nested.DualGauge.Native
