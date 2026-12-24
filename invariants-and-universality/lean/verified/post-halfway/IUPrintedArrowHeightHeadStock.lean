import IUPrintedArrowHeightStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 4800000
variable {a : Ordinal.{u}}

theorem arrow_sums_eq_of_counts {E K : List Ordinal.{u}} (hE : E.Pairwise (·≥·))
    (hK : K.Pairwise (·≥·)) (h : ∀ d,E.count d=K.count d) :
    sums E=sums K := by
  rcases lt_trichotomy (sums E) (sums K) with hl|he|hg
  · obtain ⟨e,he,_⟩ := (arrowCoeffLT_iff_sums_lt hE hK).mpr hl
    exact (he.ne (h e)).elim
  · exact he
  · obtain ⟨e,he,_⟩ := (arrowCoeffLT_iff_sums_lt hK hE).mpr hg
    exact (he.ne (h e).symm).elim

theorem arrow_zeros_count_pos (E : List Ordinal.{u}) (n : ℕ) (d : Ordinal.{u}) (h : 0<d) :
    (E++List.replicate n 0).count d=E.count d := by
  simp [List.count_replicate,h.ne]

theorem arrow_positives_zero (E : List Ordinal.{u}) (h : ∀ d∈E,0<d) : E.count 0=0 :=
  List.count_eq_zero_of_not_mem (fun hz=>lt_irrefl 0 (h 0 hz))

theorem arrow_zeros_count_zero (E : List Ordinal.{u}) (n : ℕ) (h : ∀ d∈E,0<d) :
    (E++List.replicate n 0).count 0=n := by
  simp [List.count_append,arrow_positives_zero E h]

theorem arrowCanon_eq_expand (A : DegreeCNF a) : arrowCanon a=arrowExpand A := by
  rw [←arrowCanon_sums (arrowExpand_pairwise A),arrowExpand_sum A]

theorem arrowOffender_mem_of_nodvd {p : ℕ} {E : List Ordinal.{u}} {d : Ordinal.{u}}
    (h : ¬p∣E.count d) : d ∈ arrowOffending p E := by
  have hm : d∈E := by_contra fun hn=>h (by rw [List.count_eq_zero_of_not_mem hn]; exact dvd_zero p)
  simp [arrowOffending,h,hm]

theorem arrowPivot_max_of_nodvd {p : ℕ} {E : List Ordinal.{u}} {d : Ordinal.{u}}
    (h : ¬p∣E.count d) : d≤arrowPivot p E :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (arrowOffender_mem_of_nodvd h))

theorem arrowPivot_eq_of_positive_counts (p : ℕ) (E K : List Ordinal.{u})
    (h : ∀ d,0<d→E.count d=K.count d) : arrowPivot p E=arrowPivot p K := by
  apply le_antisymm
  · by_cases he : 0<arrowPivot p E
    · apply arrowPivot_max_of_nodvd
      rw [←h _ he]
      exact arrowPivot_offending he
    · have hz : arrowPivot p E=0 := le_antisymm (not_lt.mp he) zero_le
      rw [hz]
      exact zero_le
  · by_cases he : 0<arrowPivot p K
    · apply arrowPivot_max_of_nodvd
      rw [h _ he]
      exact arrowPivot_offending he
    · have hz : arrowPivot p K=0 := le_antisymm (not_lt.mp he) zero_le
      rw [hz]
      exact zero_le

theorem arrowPivot_zero_iff (p : ℕ) (E : List Ordinal.{u}) :
    arrowPivot p E=0 ↔ ∀ d,0<d→p∣E.count d := by
  constructor
  · intro h d hd
    exact arrowPivot_divides_above (h ▸ hd)
  · intro h
    by_contra hn
    have hp : 0<arrowPivot p E := bot_lt_iff_ne_bot.mpr hn
    exact arrowPivot_offending hp (h _ hp)

def arrowDividedHeadList (p : ℕ) (A : DegreeCNF a) : List Ordinal.{u} :=
  arrowWithCoefficients A.exponents (fun d=>A.exponents.count d/p)

theorem arrowDividedHeadList_count (p : ℕ) (A : DegreeCNF a) (d : Ordinal.{u}) :
    (arrowDividedHeadList p A).count d=A.exponents.count d/p := by
  apply arrowWithCoefficients_count
  intro x hx
  simp [List.count_eq_zero_of_not_mem hx]

theorem arrowDividedHeadList_positive (p : ℕ) (A : DegreeCNF a) :
    ∀ d∈arrowDividedHeadList p A,0<d := by
  intro d hd
  obtain ⟨e,he,hde⟩ := List.mem_flatMap.mp hd
  rw [(List.mem_replicate.mp hde).2]
  exact A.positive e (List.mem_dedup.mp he)

theorem arrowDividedHeadList_pairwise (p : ℕ) (A : DegreeCNF a) :
    (arrowDividedHeadList p A).Pairwise (·≥·) := arrowWithCoefficients_pairwise A.descending _

/-- Exact divisible infinite-head case: λ=p⊙γ, and h_p(a)=γ+ceil(n/p). -/
theorem arrowHeight_divisible_head (p : ℕ) (A : DegreeCNF a)
    (h : ∀ d,0<d→p∣A.exponents.count d) :
    sums A.exponents=arrowNaturalMultiple p (sums (arrowDividedHeadList p A)) ∧
    arrowHeight p a=sums (arrowDividedHeadList p A)+(arrowNatCeil A.tail p : Ordinal.{u}) := by
  let G := arrowDividedHeadList p A
  have hG := arrowDividedHeadList_pairwise p A
  have hz := arrowPivot_zero_iff p (arrowExpand A)
  have z : arrowPivot p (arrowExpand A)=0 := hz.mpr (fun d hd=>by
    rw [arrowExpand,arrow_zeros_count_pos A.exponents A.tail d hd]
    exact h d hd)
  have hGc (d : Ordinal.{u}) := arrowDividedHeadList_count p A d
  constructor
  · rw [arrowNaturalMultiple,arrowCanon_sums hG]
    apply arrow_sums_eq_of_counts A.descending (arrowRepeat_pairwise p hG)
    intro d
    rw [arrowRepeat_count,hGc]
    by_cases hd : 0<d
    · have hMod := Nat.dvd_iff_mod_eq_zero.mp (h d hd)
      have key := Nat.div_add_mod (A.exponents.count d) p
      omega
    · have he : d=0 := le_antisymm (not_lt.mp hd) zero_le
      rw [he,arrow_positives_zero A.exponents A.positive,Nat.zero_div,mul_zero]
  · have hPair : (G++List.replicate (arrowNatCeil A.tail p) 0).Pairwise (·≥·) := by
      rw [List.pairwise_append]
      exact ⟨hG,List.pairwise_replicate.mpr (.inr le_rfl),fun _ _ _ hb=>
        (List.mem_replicate.mp hb).2.symm ▸ zero_le⟩
    have equal : sums (arrowRoundList p (arrowExpand A))=
        sums (G++List.replicate (arrowNatCeil A.tail p) 0) := by
      apply arrow_sums_eq_of_counts (arrowRoundList_pairwise p (arrowExpand_pairwise A)) hPair
      intro d
      rw [arrowRoundList_count,arrowRoundCount,z,ite_eq_right (show ¬d<(0 : Ordinal.{u}) from not_lt_zero)]
      by_cases hd : 0<d
      · rw [arrowExpand,arrow_zeros_count_pos A.exponents A.tail d hd,
          arrow_zeros_count_pos G _ d hd,hGc,arrowNatCeil,ite_eq_left (Nat.dvd_iff_mod_eq_zero.mp (h d hd))]
      · have he : d=0 := le_antisymm (not_lt.mp hd) zero_le
        rw [he,arrowExpand,arrow_zeros_count_zero A.exponents A.tail A.positive,
          arrow_zeros_count_zero G _ (arrowDividedHeadList_positive p A)]
    rw [arrowHeight,arrowCanon_eq_expand A,equal,sums_append,sums_replicate,opow_zero,one_mul]

/-- If a positive coefficient is indivisible, the finite tail plays
no role at all in the printed least height. -/
theorem arrowHeight_nondisible_head (p : ℕ) (A : DegreeCNF a)
    (h : ∃ d,0<d ∧ ¬p∣A.exponents.count d) :
    arrowHeight p a=arrowHeight p (sums A.exponents) := by
  obtain ⟨d,hd,hdv⟩ := h
  have hh : arrowPivot p (arrowExpand A)=arrowPivot p A.exponents :=
    arrowPivot_eq_of_positive_counts p _ _ (fun d hd=>arrow_zeros_count_pos A.exponents A.tail d hd)
  have hc : 0<arrowPivot p A.exponents := hd.trans_le (arrowPivot_max_of_nodvd hdv)
  rw [arrowHeight,arrowHeight,arrowCanon_eq_expand A,arrowCanon_sums A.descending]
  apply arrow_sums_eq_of_counts (arrowRoundList_pairwise p (arrowExpand_pairwise A))
    (arrowRoundList_pairwise p A.descending)
  intro k
  rw [arrowRoundList_count,arrowRoundList_count,arrowRoundCount,arrowRoundCount,hh]
  by_cases hK : k<arrowPivot p A.exponents
  · simp [hK]
  · have hpos : 0<k := hc.trans_le (not_lt.mp hK)
    rw [arrowExpand,arrow_zeros_count_pos A.exponents A.tail k hpos]

end
end InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrowHeight_divisible_head
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrowHeight_nondisible_head
