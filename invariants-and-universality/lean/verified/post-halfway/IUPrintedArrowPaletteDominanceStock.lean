import IUPrintedArrowSuccessorBlocksStock
import IUPrintedArrowHeightStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4200000

variable {C : Type v} [Fintype C] [DecidableEq C]

omit [Fintype C] in
theorem arrowBlocks_pairwise (P : List (Ordinal.{u}×C))
    (hP : (P.map Prod.fst).Pairwise (·≥·)) (s : C) :
    (arrowBlocks P s).Pairwise (·≥·) :=
  List.Pairwise.sublist ((List.filter_sublist (p:=fun q : Ordinal.{u}×C=>decide (q.2=s)) (l:=P)).map Prod.fst) hP

theorem arrowBlocks_count_sum (P : List (Ordinal.{u}×C)) (e : Ordinal.{u}) :
    (P.map Prod.fst).count e=∑ s : C,(arrowBlocks P s).count e := by
  induction P with
  | nil=>simp [arrowBlocks]
  | cons hd P ih =>
    obtain ⟨d,s⟩ := hd
    have step (t : C) :
        (arrowBlocks ((d,s)::P) t).count e=
          (arrowBlocks P t).count e+(if s=t ∧ d=e then 1 else 0) := by
      rw [arrowBlocks_cons]
      by_cases h : s=t <;> by_cases he : d=e <;> simp [h,he]
    simp only [List.map_cons]
    simp_rw [step,Finset.sum_add_distrib,←ih]
    by_cases he : d=e <;> simp [he]

omit [DecidableEq C] in
theorem arrow_sum_count_const (K : List Ordinal.{u}) (d : Ordinal.{u}) :
    (∑ _t : C,K.count d) = Fintype.card C*K.count d := by
  rw [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]

/-- The exact finite coefficient comparison underlying dominance
of a monochromatic block assignment. A strict local deficit cannot
be canceled by lower exponents from other colors. -/
theorem arrowAggregate_lt_of_one_strict
    (E K : List Ordinal.{u}) (L : C→List Ordinal.{u})
    (hE : E.Pairwise (·≥·)) (hK : K.Pairwise (·≥·)) (hL : ∀ s,(L s).Pairwise (·≥·))
    (hCount : ∀ e,E.count e=∑ s : C,(L s).count e)
    (hLE : ∀ s,sums (L s)≤sums K) (hStrict : ∃ s,sums (L s)<sums K) :
    sums E<sums (arrowRepeat (Fintype.card C) K) := by
  let D : Finset C := Finset.univ.filter (fun s=>sums (L s)<sums K)
  obtain ⟨s₀,hs₀⟩ := hStrict
  have hD : D.Nonempty := ⟨s₀,by simp [D,hs₀]⟩
  have hGap (s : C) (hs : s∈D) : ArrowCoeffLT (L s) K :=
    (arrowCoeffLT_iff_sums_lt (hL s) hK).mpr (Finset.mem_filter.mp hs).2
  let pivot (s : C) : Ordinal.{u} := if h : s∈D then (hGap s h).choose else 0
  let V := D.image pivot
  have hV : V.Nonempty := hD.image pivot
  let e := V.max' hV
  obtain ⟨s,hs,hse⟩ := Finset.mem_image.mp (Finset.max'_mem V hV)
  have piv (t : C) (ht : t∈D) : pivot t≤e := Finset.le_max' V _ (Finset.mem_image_of_mem _ ht)
  have spec (t : C) (ht : t∈D) :
      (L t).count (pivot t)<K.count (pivot t) ∧ ∀ d, pivot t<d→(L t).count d=K.count d := by
    rw [show pivot t=(hGap t ht).choose by simp [pivot,ht]]
    exact (hGap t ht).choose_spec
  have noDiff (t : C) (ht : t∉D) : L t=K :=
    arrow_sums_injective_sorted (hL t) hK
      (le_antisymm (hLE t) (not_lt.mp (fun ht'=>by simp [D,ht'] at ht)))
  have allAbove (d : Ordinal.{u}) (hd : e<d) (t : C) : (L t).count d=K.count d := by
    by_cases ht : t∈D
    · exact (spec t ht).2 d ((piv t ht).trans_lt hd)
    · rw [noDiff t ht]
  have allAt (t : C) : (L t).count e≤K.count e := by
    by_cases ht : t∈D
    · rcases (piv t ht).eq_or_lt with he|he
      · rw [←he]
        exact (spec t ht).1.le
      · exact ((spec t ht).2 e he).le
    · rw [noDiff t ht]
  have strictAt : (L s).count e<K.count e := by
    have hh : pivot s=e := hse
    rw [←hh]
    exact (spec s hs).1
  apply (arrowCoeffLT_iff_sums_lt hE (arrowRepeat_pairwise _ hK)).mp
  refine ⟨e,?_,?_⟩
  · rw [hCount,arrowRepeat_count,←arrow_sum_count_const (C:=C) K e]
    exact Finset.sum_lt_sum (fun t _=>allAt t) ⟨s,Finset.mem_univ s,strictAt⟩
  · intro d hd
    rw [hCount,arrowRepeat_count,←arrow_sum_count_const (C:=C) K d]
    exact Finset.sum_congr rfl (fun t _=>allAbove d hd t)

theorem arrowAggregate_le_locally (E K : List Ordinal.{u}) (L : C→List Ordinal.{u})
    (hE : E.Pairwise (·≥·)) (hK : K.Pairwise (·≥·)) (hL : ∀ s,(L s).Pairwise (·≥·))
    (hCount : ∀ e,E.count e=∑ s : C,(L s).count e)
    (hLE : ∀ s,sums (L s)≤sums K) :
    sums E≤sums (arrowRepeat (Fintype.card C) K) := by
  by_cases hStrict : ∃ s,sums (L s)<sums K
  · exact (arrowAggregate_lt_of_one_strict E K L hE hK hL hCount hLE hStrict).le
  · by_contra! hn
    obtain ⟨d,hd,_⟩ := (arrowCoeffLT_iff_sums_lt (arrowRepeat_pairwise _ hK) hE).mpr hn
    rw [hCount,arrowRepeat_count,←arrow_sum_count_const (C:=C) K d] at hd
    have hsame (t : C) : L t=K :=
      arrow_sums_injective_sorted (hL t) hK
        (le_antisymm (hLE t) (not_lt.mp (fun h=>hStrict ⟨t,h⟩)))
    exact hd.ne (Finset.sum_congr rfl (fun t _=>by rw [hsame t])).symm

omit [Fintype C] in
theorem arrowPalette_dominates (p : ℕ) (hp : 0<p)
    (E : List Ordinal.{u}) (hE : E.Pairwise (·≥·)) (hPos : ∀ e∈E,0<e)
    (f : Rank (sums E)→Fin p) :
    ∃ s,∃ g : Rank (arrowHeight p (sums E)) ↪o Rank (sums E),
      ∀ r,f (g r)=s ∧ SuccessorPosition (g r) := by
  obtain ⟨L,hLE,hL⟩ := arrow_allocate_successor_blocks E hPos f
  let a (s : Fin p) := sums (arrowBlocks L s)
  have hNE : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0,hp⟩,Finset.mem_univ _⟩
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ a hNE
  have hK (t : Fin p) := arrowBlocks_pairwise L (hLE.symm ▸ hE) t
  have hm := arrowAggregate_le_locally E (arrowBlocks L s) (arrowBlocks L) hE (hK s) hK
    (fun d=>hLE ▸ arrowBlocks_count_sum L d) (fun t=>hs t (Finset.mem_univ t))
  have hm' : sums E≤arrowNaturalMultiple p (a s) := by
    simpa only [arrowNaturalMultiple,a,arrowCanon_sums (hK s),Fintype.card_fin] using hm
  have hB := (arrowHeight_le_iff p hp (sums E) (a s)).mpr hm'
  obtain ⟨g,hG⟩ := hL s
  let i : Rank (arrowHeight p (sums E))→Rank (a s) := fun r=>
    ⟨r.1,(show r.1<arrowHeight p (sums E) from r.2).trans_le hB⟩
  let g' := OrderEmbedding.ofStrictMono (g ∘ i) (fun x y h=>g.strictMono h)
  exact ⟨s,g',fun r=>hG (i r)⟩

end
end InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrowPalette_dominates
