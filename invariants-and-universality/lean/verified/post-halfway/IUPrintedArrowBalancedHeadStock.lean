import IUPrintedArrowPaletteDominanceStock
import IUPrintedArrowTailPigeonholeStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4800000
variable {a : Ordinal.{u}} {p : ℕ}

theorem arrow_posLists_finite_tail_lt {E K : List Ordinal.{u}}
    (hE : E.Pairwise (·≥·)) (hK : K.Pairwise (·≥·))
    (hEp : ∀ d∈E,0<d) (hKp : ∀ d∈K,0<d)
    (h : sums E<sums K) (n : ℕ) : sums E+(n : Ordinal.{u})<sums K := by
  obtain ⟨d,hd,ht⟩ := (arrowCoeffLT_iff_sums_lt hE hK).mpr h
  have hpos : 0<d := by
    by_contra! hn
    have he : d=0 := le_antisymm hn zero_le
    rw [he,arrow_positives_zero E hEp,arrow_positives_zero K hKp] at hd
    exact (lt_irrefl _ hd)
  have pair : (E++List.replicate n 0).Pairwise (·≥·) := by
    rw [List.pairwise_append]
    exact ⟨hE,List.pairwise_replicate.mpr (.inr le_rfl),fun _ _ _ he=>
      (List.mem_replicate.mp he).2.symm ▸ zero_le⟩
  have hh := (arrowCoeffLT_iff_sums_lt pair hK).mp
    ⟨d,by rw [arrow_zeros_count_pos E n d hpos]; exact hd,
      fun e he=>by rw [arrow_zeros_count_pos E n e (hpos.trans he)]; exact ht e he⟩
  simpa only [sums_append,sums_replicate,opow_zero,one_mul] using hh

def arrowHeadDivisible (p : ℕ) (A : DegreeCNF a) : Prop :=
  ∀ d,0<d→p∣A.exponents.count d

def arrowExceptional (p : ℕ) (A : DegreeCNF a) : Prop :=
  arrowHeadDivisible p A ∧ 0<sums A.exponents ∧ A.tail%p=1

def arrowGamma (p : ℕ) (A : DegreeCNF a) : Ordinal.{u} := sums (arrowDividedHeadList p A)

theorem arrowPosBlocks (L : List (Ordinal.{u}×Fin p))
    (h : ∀ d∈L.map Prod.fst,0<d) (s : Fin p) :
    ∀ d∈arrowBlocks L s,0<d := by
  intro d hd
  have hh := (List.filter_sublist (p:=fun q : Ordinal.{u}×Fin p=>decide (q.2=s)) (l:=L)).map Prod.fst
  exact h d (hh.subset hd)

theorem arrowBalanced_of_no_larger (p : ℕ) (A : DegreeCNF a) (L : List (Ordinal.{u}×Fin p))
    (hL : L.map Prod.fst=A.exponents)
    (hDiv : arrowHeadDivisible p A)
    (hLE : ∀ s,sums (arrowBlocks L s)≤arrowGamma p A) :
    ∀ s,sums (arrowBlocks L s)=arrowGamma p A := by
  have hAll (s : Fin p) := arrowBlocks_pairwise L (hL.symm ▸ A.descending) s
  have hExact := (arrowHeight_divisible_head p A hDiv).1
  intro s
  apply le_antisymm (hLE s)
  by_contra! ht
  have hl := arrowAggregate_lt_of_one_strict A.exponents (arrowDividedHeadList p A)
    (arrowBlocks L) A.descending (arrowDividedHeadList_pairwise p A) hAll
    (fun d=>hL ▸ arrowBlocks_count_sum L d) hLE ⟨s,ht⟩
  rw [Fintype.card_fin] at hl
  have hd := arrowDividedHeadList_pairwise p A
  rw [arrowNaturalMultiple,arrowCanon_sums hd] at hExact
  exact hl.ne hExact

theorem arrowGamma_zero_of_head_zero {p : ℕ} (hp : 0<p) (A : DegreeCNF a)
    (hDiv : arrowHeadDivisible p A) (hZero : sums A.exponents=0) :
    arrowGamma p A=0 := by
  have hEq := (arrowHeight_divisible_head p A hDiv).1
  have hz : arrowNaturalMultiple p (0 : Ordinal.{u})=0 := by
    rw [arrowNaturalMultiple,show arrowCanon (0 : Ordinal.{u})=[] from
      (arrowCanon_sums (List.Pairwise.nil : ([] : List Ordinal.{u}).Pairwise (·≥·)))]
    rfl
  by_contra! he
  have ht : (0 : Ordinal.{u})<arrowGamma p A := bot_lt_iff_ne_bot.mpr he
  have hs := arrowNaturalMultiple_strict p hp ht
  rw [hz] at hs
  exact hs.ne' (hEq.symm.trans hZero)

end
end InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrowBalanced_of_no_larger
