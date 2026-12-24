import IUEndUniversalThresholdSchedule
import IUEndUniversalRawPrefixMarkers
import IUEndUniversalCalibratedMixtures

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section
universe u v

def EndUniversalBelowCap {J : Type v} (U : Set J) (ε : J→unitInterval) (M : ℕ) : Set J :=
  {i | i∈U ∧ ∃ m,endUniversal_NatCap (ε i)=some m ∧ m<M}

def endUniversal_phaseMass {a : Ordinal.{u}} (D : DiagramSpec a)
    (f : FairTape→Diagram D) (s : Ordinal.{u}) (b : FairTape) : ℝ≥0∞ :=
  ∑' n,if Prefix D s (f b) (f (endUniversal_denseWords n)) then endUniversal_denseWeight n else 0

/-- At a limit with no finite cap cofinal, an actual raw phase tree has a
single countably supported prior meeting every proper-cut threshold on the
whole Cantor family, and the final positive cuts on its countable atoms. -/
theorem endUniversal_limit_threshold_phase {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (ha : IsSuccLimit a) (D : DiagramSpec a)
    {J : Type v} (U : Set J) (j : J→Ordinal.{u}) (hj : ∀ i,j i≤a) (ε : J→unitInterval)
    (noFiniteCofinal : ∀ M,Chapter1.cut j (EndUniversalBelowCap U ε M)<a) :
    ∃ f : FairTape→Diagram D,Measurable f ∧ (∀ b c,Prefix D a (f b) (f c) ↔ b=c) ∧
      (∀ i∈U,j i<a → ∀ b,endUniversal_AtQuota (ε i) (endUniversal_phaseMass D f (j i) b)) ∧
      (∀ i∈U,j i=a → ∀ n,endUniversal_AtQuota (ε i)
        (endUniversal_phaseMass D f (j i) (endUniversal_denseWords n))) := by
  classical
  choose key keyPos keyMass using endUniversal_denseWeight_prefixBound
  let bound (n : ℕ) := Chapter1.cut j (EndUniversalBelowCap U ε (key (n+1)))
  obtain ⟨r,inc,succ,after,cofinal⟩ := endUniversal_scheduleAfterAllBoundedCuts L hc ha bound
    (fun n=>noFiniteCofinal (key (n+1)))
  let f := endUniversal_rawMarker D r
  have eq (s : Ordinal.{u}) (b c : FairTape) : Prefix D s (f b) (f c) ↔
    ∀ n,(r n).1<s→b n=c n := endUniversal_rawMarker_exact_prefix L hc D r inc.injective succ s b c
  have atOne (e : unitInterval) : endUniversal_AtQuota e 1 := by
    by_cases h : e.val=0
    · simp [endUniversal_AtQuota,h]
    · rw [endUniversal_AtQuota,ite_eq_right h]
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal e.property.2
  refine ⟨f,endUniversal_rawMarker_measurable D r hc,?_,?_,?_⟩
  · intro b c
    exact ⟨fun h=>funext fun n=>(eq a b c).1 h n (r n).2,fun h=>(eq a b c).2 (fun n _=>congrFun h n)⟩
  · intro i hi hj' b
    obtain ⟨k,visible⟩ := endUniversal_markersVisibleFinite r inc cofinal (j i) hj'
    have eqMass : endUniversal_phaseMass D f (j i) b =
        ∑' n,if (∀ t<k,endUniversal_denseWords n t=b t) then endUniversal_denseWeight n else 0 := by
      unfold endUniversal_phaseMass
      congr 1
      funext n
      have iff : Prefix D (j i) (f b) (f (endUniversal_denseWords n)) ↔
          ∀ t<k,endUniversal_denseWords n t=b t :=
        ⟨fun p t ht=>((eq _ _ _).1 p t ((visible t).2 ht)).symm,
         fun p=>(eq _ _ _).2 (fun t ht=>(p t ((visible t).1 ht)).symm)⟩
      by_cases h : ∀ t<k,endUniversal_denseWords n t=b t <;> simp [iff,h]
    cases k with
    | zero =>
      have one : endUniversal_phaseMass D f (j i) b=1 := calc
        _ = ∑' n,endUniversal_denseWeight n := tsum_congr fun n=>by
          split_ifs with h
          · rfl
          · exact (h ((eq _ _ _).2 (fun k hk=>(not_lt_zero ((visible k).1 hk)).elim))).elim
        _ = 1 := endUniversal_denseWeight_sum
      exact one.symm ▸ atOne (ε i)
    | succ n =>
      have mass : (key (n+1) : ℝ≥0∞)⁻¹≤endUniversal_phaseMass D f (j i) b := by
        rw [eqMass]
        exact keyMass (n+1) b
      by_cases z : (ε i).val=0
      · rw [endUniversal_AtQuota,ite_eq_left z]
        exact (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top (key (n+1)))).trans_le mass
      · let m := Nat.floor (1/(ε i).val)
        have cap : endUniversal_NatCap (ε i)=some m := by simp [endUniversal_NatCap,z,m]
        have big : key (n+1)≤m := by
          by_contra h
          have low : i∈EndUniversalBelowCap U ε (key (n+1)) :=
            ⟨hi,m,cap,lt_of_not_ge h⟩
          have le : j i≤bound n := (Chapter1.cut_le_iff hj _).1 le_rfl i low
          have lt : (r n).1<j i := (visible n).2 (Nat.lt_succ_self n)
          exact lt.not_ge (le.trans (after n))
        rw [endUniversal_AtQuota,ite_eq_right z]
        exact (endUniversal_quota_bound_of_cap (ε i) cap (keyPos (n+1)) big).trans mass
  · intro i hi eqTop n
    have hz : (ε i).val=0 := by
      by_contra nonzero
      let m := Nat.floor (1/(ε i).val)
      have cap : endUniversal_NatCap (ε i)=some m := by simp [endUniversal_NatCap,nonzero,m]
      have low : i∈EndUniversalBelowCap U ε (m+1) := ⟨hi,m,cap,Nat.lt_succ_self m⟩
      have le : j i≤Chapter1.cut j (EndUniversalBelowCap U ε (m+1)) :=
        (Chapter1.cut_le_iff hj _).1 le_rfl i low
      rw [eqTop] at le
      exact (noFiniteCofinal (m+1)).not_ge le
    rw [endUniversal_AtQuota,ite_eq_left hz]
    have hh : Prefix D (j i) (f (endUniversal_denseWords n)) (f (endUniversal_denseWords n)) :=
      (eq _ _ _).2 (fun _ _=>rfl)
    have le : endUniversal_denseWeight n≤endUniversal_phaseMass D f (j i) (endUniversal_denseWords n) := by
      unfold endUniversal_phaseMass
      have h := ENNReal.le_tsum (f:=fun t=>
        if Prefix D (j i) (f (endUniversal_denseWords n)) (f (endUniversal_denseWords t))
        then endUniversal_denseWeight t else 0) n
      rwa [ite_eq_left hh] at h
    exact (endUniversal_denseWeight_pos n).trans_le le

#print axioms endUniversal_limit_threshold_phase
end
end InvariantsUniversality.Chapter18
