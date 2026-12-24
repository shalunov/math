import IUEndExactControlledHaar

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section
universe u v

theorem endUniversal_scheduleAfterAllBoundedCuts {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (ha : IsSuccLimit a) (bound : ℕ→Ordinal.{u}) (hb : ∀ n,bound n<a) :
    ∃ r : ℕ→Rank a,StrictMono r ∧ (∀ n,∃ p,p+1=(r n).1) ∧
      (∀ n,bound n≤(r n).1) ∧ ∀ s<a,∃ n,s<(r n).1 := by
  let e (n : ℕ) : Rank a := ⟨max (bound n) (L.stages a ha n).1,max_lt (hb n) (L.stages a ha n).2⟩
  let r := growLadder ha e
  refine ⟨r,growLadder_increasing ha e,?_,fun n=>(le_max_left _ _).trans (le_growLadder ha e n),?_⟩
  · intro n
    cases n with
    | zero =>
      exact ⟨(e 0).1,by rfl⟩
    | succ n =>
      exact ⟨max (r n).1 (e (n+1)).1,by rfl⟩
  · intro s hs
    obtain ⟨n,hn⟩ := L.cofinal a ha hc (Order.succ s) (ha.succ_lt hs)
    exact ⟨n,(Order.lt_succ s).trans_le (hn.trans ((le_max_right _ _).trans (le_growLadder ha e n)))⟩

theorem endUniversal_markersVisibleFinite {a : Ordinal.{u}} (r : ℕ→Rank a) (inc : StrictMono r)
    (cofinal : ∀ s<a,∃ n,s<(r n).1) (s : Ordinal.{u}) (hs : s<a) :
    ∃ k : ℕ,∀ n,(r n).1<s ↔ n<k := by
  have h : ∃ n,s≤(r n).1 := (cofinal s hs).imp fun _ h=>h.le
  refine ⟨Nat.find h,fun n=>?_⟩
  constructor
  · intro hn
    by_contra hk
    have e : (r (Nat.find h)).1≤(r n).1 := inc.monotone (le_of_not_gt hk)
    exact hn.not_ge ((Nat.find_spec h).trans e)
  · intro hn
    exact lt_of_not_ge (Nat.find_min h hn)

def endUniversal_NatCap (ε : unitInterval) : Option ℕ :=
  if ε.val=0 then none else some (Nat.floor (1/ε.val))

def endUniversal_AtQuota (ε : unitInterval) (v : ℝ≥0∞) : Prop :=
  if ε.val=0 then 0<v else ENNReal.ofReal ε.val≤v

theorem endUniversal_cap_none_iff (ε : unitInterval) :
    endUniversal_NatCap ε=none ↔ ε.val=0 := by
  by_cases h : ε.val=0 <;> simp [endUniversal_NatCap,h]

theorem endUniversal_cap_some (ε : unitInterval) {m : ℕ} (h : endUniversal_NatCap ε=some m) :
    0<ε.val ∧ m=Nat.floor (1/ε.val) := by
  have e : ε.val≠0 := fun e=>by simp [endUniversal_NatCap,e] at h
  exact ⟨lt_of_le_of_ne ε.property.1 e.symm,by simpa [endUniversal_NatCap,e] using h.symm⟩

theorem endUniversal_quota_bound_of_cap (ε : unitInterval) {m M : ℕ} (h : endUniversal_NatCap ε=some m)
    (hM : 0<M) (hm : M≤m) :
    ENNReal.ofReal ε.val ≤ (M : ℝ≥0∞)⁻¹ := by
  obtain ⟨hε,hm'⟩ := endUniversal_cap_some ε h
  have pp : (M : ℝ) ≤ 1/ε.val :=
    (Nat.cast_le.2 hm).trans (hm'.symm ▸ Nat.floor_le (by positivity))
  have is : ε.val ≤ 1/(M : ℝ) := (le_div_iff₀ (Nat.cast_pos.2 hM)).2
    (by simpa only [mul_comm] using (le_div_iff₀ hε).1 pp)
  convert ENNReal.ofReal_le_ofReal is using 1
  rw [one_div,ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hM),ENNReal.ofReal_natCast]

theorem endUniversal_above_cap_forces_mass (ε : unitInterval) {m : ℕ} (h : endUniversal_NatCap ε=some m) :
    1 < (↑(m+1) : ℝ≥0∞)*ENNReal.ofReal ε.val := by
  obtain ⟨hε,hm⟩ := endUniversal_cap_some ε h
  have hi : 1/ε.val < ((m+1 : ℕ) : ℝ) := by
    simpa only [hm,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (1/ε.val)
  have hh : 1 < ((m+1 : ℕ) : ℝ)*ε.val := (div_lt_iff₀ hε).1 hi
  have ht : ENNReal.ofReal (1:ℝ)<ENNReal.ofReal (((m+1 : ℕ) : ℝ)*ε.val) ↔
      (1:ℝ)<((m+1 : ℕ) : ℝ)*ε.val := ENNReal.ofReal_lt_ofReal_iff (by positivity)
  have hh' := ht.2 hh
  rwa [ENNReal.ofReal_one,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast] at hh'

#print axioms endUniversal_scheduleAfterAllBoundedCuts
#print axioms endUniversal_quota_bound_of_cap
#print axioms endUniversal_above_cap_forces_mass

end
end InvariantsUniversality.Chapter18
