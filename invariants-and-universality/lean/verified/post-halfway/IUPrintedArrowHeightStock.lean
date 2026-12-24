import IUPrintedArrowNaturalMultipleStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000

def arrowOffending (p : ℕ) (E : List Ordinal.{u}) : Finset Ordinal.{u} :=
  E.toFinset.filter (fun e=>¬p∣E.count e)

def arrowPivot (p : ℕ) (E : List Ordinal.{u}) : Ordinal.{u} :=
  (insert 0 (arrowOffending p E)).max' (Finset.insert_nonempty _ _)

theorem arrowPivot_divides_above {p : ℕ} {E : List Ordinal.{u}} {d : Ordinal.{u}}
    (h : arrowPivot p E<d) : p∣E.count d := by
  by_contra hn
  have hm : d∈E := by_contra fun hm=>hn (by rw [List.count_eq_zero_of_not_mem hm]; exact dvd_zero p)
  have HH : d∈insert 0 (arrowOffending p E) := Finset.mem_insert_of_mem (by simp [arrowOffending,hm,hn])
  exact (Finset.le_max' _ _ HH).not_gt h

theorem arrowPivot_offending {p : ℕ} {E : List Ordinal.{u}} (h : 0<arrowPivot p E) :
    ¬p∣E.count (arrowPivot p E) := by
  have hh := Finset.max'_mem (insert 0 (arrowOffending p E)) (Finset.insert_nonempty _ _)
  have hm : arrowPivot p E∈insert 0 (arrowOffending p E) := hh
  rcases Finset.mem_insert.mp hm with he|he
  · exact False.elim (h.ne' he)
  · exact (Finset.mem_filter.mp he).2

def arrowRoundCount (p : ℕ) (E : List Ordinal.{u}) (d : Ordinal.{u}) : ℕ :=
  if d<arrowPivot p E then 0 else arrowNatCeil (E.count d) p

def arrowRoundList (p : ℕ) (E : List Ordinal.{u}) : List Ordinal.{u} :=
  arrowWithCoefficients E (arrowRoundCount p E)

theorem arrowRoundList_count (p : ℕ) (E : List Ordinal.{u}) (d : Ordinal.{u}) :
    (arrowRoundList p E).count d=arrowRoundCount p E d := by
  apply arrowWithCoefficients_count
  intro x hx
  rw [arrowRoundCount,List.count_eq_zero_of_not_mem hx]
  simp [arrowNatCeil]

theorem arrowRoundList_pairwise (p : ℕ) {E : List Ordinal.{u}} (hE : E.Pairwise (·≥·)) :
    (arrowRoundList p E).Pairwise (·≥·) := arrowWithCoefficients_pairwise hE _

theorem arrowRoundList_scaled_above {p : ℕ} {E : List Ordinal.{u}} {d : Ordinal.{u}}
    (hd : arrowPivot p E<d) : p*(arrowRoundList p E).count d=E.count d := by
  rw [arrowRoundList_count,arrowRoundCount,ite_eq_right (not_lt_of_ge hd.le)]
  exact arrowNatCeil_eq_of_dvd (arrowPivot_divides_above hd)

theorem arrowRoundList_scaled_at {p : ℕ} (hp : 0<p) (E : List Ordinal.{u}) :
    E.count (arrowPivot p E)≤p*(arrowRoundList p E).count (arrowPivot p E) ∧
      ∀ m<(arrowRoundList p E).count (arrowPivot p E),p*m<E.count (arrowPivot p E) := by
  rw [arrowRoundList_count,arrowRoundCount,ite_eq_right (lt_irrefl _)]
  exact arrowNatCeil_spec _ _ hp

theorem arrowRoundList_below {p : ℕ} {E : List Ordinal.{u}} {d : Ordinal.{u}}
    (hd : d<arrowPivot p E) : (arrowRoundList p E).count d=0 := by
  rw [arrowRoundList_count,arrowRoundCount,ite_eq_left hd]

def arrowHeight (p : ℕ) (a : Ordinal.{u}) : Ordinal.{u} :=
  sums (arrowRoundList p (arrowCanon a))

theorem arrowHeight_ge_scaled (p : ℕ) (hp : 0<p) (a : Ordinal.{u}) :
    a≤arrowNaturalMultiple p (arrowHeight p a) := by
  let E := arrowCanon a
  let K := arrowRoundList p E
  have hE := arrowCanon_pairwise a
  have hK := arrowRoundList_pairwise p hE
  have hc := arrowCanon_sums hK
  have hl := arrowRoundList_scaled_at hp E
  have hAt : E.count (arrowPivot p E)≤(arrowRepeat p K).count (arrowPivot p E) := by
    rw [arrowRepeat_count]
    exact hl.1
  have hAbove (d) (hd : arrowPivot p E<d) : (arrowRepeat p K).count d=E.count d := by
    rw [arrowRepeat_count]
    exact arrowRoundList_scaled_above hd
  have h : sums E≤sums (arrowRepeat p K) := by
    rcases hAt.lt_or_eq with ht|he
    · exact ((arrowCoeffLT_iff_sums_lt hE (arrowRepeat_pairwise p hK)).mp
        ⟨arrowPivot p E,ht,fun d hd=>(hAbove d hd).symm⟩).le
    · by_contra! hn
      obtain ⟨d,hd,hGt⟩ := (arrowCoeffLT_iff_sums_lt (arrowRepeat_pairwise p hK) hE).mpr hn
      rcases lt_trichotomy d (arrowPivot p E) with lt|eq|gt
      · have h0 : arrowPivot p E=0 := by
          by_contra hn
          have hpiv : 0<arrowPivot p E := bot_lt_iff_ne_bot.mpr hn
          have hDv : p∣E.count (arrowPivot p E) := ⟨K.count (arrowPivot p E),by
            rw [arrowRepeat_count] at he
            exact he⟩
          exact arrowPivot_offending hpiv hDv
        exact not_lt_zero (h0 ▸ lt)
      · exact (hd.ne (eq ▸ he.symm))
      · exact hd.ne (hAbove d gt)
  change a≤sums (arrowRepeat p (arrowCanon (sums K)))
  rw [hc]
  exact (arrowCanon_sum a).symm.le.trans h

theorem arrowHeight_minimal (p : ℕ) (hp : 0<p) (a ξ : Ordinal.{u})
    (h : ξ<arrowHeight p a) : arrowNaturalMultiple p ξ<a := by
  let E := arrowCanon a
  let K := arrowRoundList p E
  let L := arrowCanon ξ
  have hE := arrowCanon_pairwise a
  have hK := arrowRoundList_pairwise p hE
  have hL := arrowCanon_pairwise ξ
  obtain ⟨d,hd,hGt⟩ := (arrowCoeffLT_iff_sums_lt hL hK).mpr
    (by change ξ<sums K at h; simpa only [L,arrowCanon_sum] using h)
  have hD : arrowPivot p E≤d := by
    by_contra! hn
    have zero := arrowRoundList_below hn
    exact not_lt_zero (zero ▸ hd)
  have hC : (arrowRepeat p L).count d<E.count d := by
    rw [arrowRepeat_count]
    rcases hD.eq_or_lt with he|hl
    · subst d
      exact (arrowRoundList_scaled_at hp E).2 _ hd
    · exact (Nat.mul_lt_mul_of_pos_left hd hp).trans_eq (arrowRoundList_scaled_above hl)
  have hAbove (e : Ordinal.{u}) (he : d<e) : (arrowRepeat p L).count e=E.count e := by
    rw [arrowRepeat_count,hGt e he]
    exact arrowRoundList_scaled_above (hD.trans_lt he)
  exact ((arrowCoeffLT_iff_sums_lt (arrowRepeat_pairwise p hL) hE).mp ⟨d,hC,hAbove⟩).trans_eq
    (arrowCanon_sum a)

/-- Exact printed h_p(a), as the least ordinal whose p-fold natural
multiple covers a. The rounding stops at the largest indivisible
coefficient (or at zero when only the finite tail matters). -/
theorem arrowHeight_le_iff (p : ℕ) (hp : 0<p) (a ξ : Ordinal.{u}) :
    arrowHeight p a≤ξ ↔ a≤arrowNaturalMultiple p ξ := by
  constructor
  · exact fun h=>(arrowHeight_ge_scaled p hp a).trans ((arrowNaturalMultiple_strict p hp).monotone h)
  · exact fun h=>not_lt.mp (fun hξ=>(arrowHeight_minimal p hp a ξ hξ).not_ge h)

end
end InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrowHeight_le_iff
