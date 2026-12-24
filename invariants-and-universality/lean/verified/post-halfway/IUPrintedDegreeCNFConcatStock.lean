import IUPrintedDegreeCNFSlotsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
namespace DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000

variable {a : Ordinal.{u}} (A : DegreeCNF a) {m : ℕ}
local notation "Es" => A.exponents
local notation "Full" => sums Es

def tailSlotOf {base : Ordinal.{u}} {m : ℕ}
    (r : Rank (base+(m : Ordinal.{u}))) (hr : base≤r.1) : Fin m :=
  (printedFiniteRankOrderIso m).symm ⟨r.1-base,(Ordinal.sub_lt_of_le hr).mpr r.2⟩

theorem tailSlotOf_value {base : Ordinal.{u}} {m : ℕ}
    (r : Rank (base+(m : Ordinal.{u}))) (hr : base≤r.1) :
    base+((tailSlotOf r hr).1 : Ordinal.{u})=r.1 := by
  change base+(printedRankNumber m ⟨r.1-base,_⟩ : Ordinal.{u})=r.1
  rw [printedRankNumber_cast,Ordinal.add_sub_cancel_of_le hr]

def concatThin
    (g : ∀ i : Fin A.exponents.length,Rank (width Es i) ↪o Rank (width Es i))
    (t : Fin m ↪o Fin A.tail) (r : Rank (Full+(m : Ordinal.{u}))) : Rank a :=
  if hr : r.1<Full then
    let x : Rank Full := ⟨r.1,hr⟩
    let i := chooseBlock Es x
    A.rawBlock i (g i (blockOffset Es x))
  else A.rawTail (t (tailSlotOf r (le_of_not_gt hr)))

theorem concatThin_block
    (g : ∀ i : Fin A.exponents.length,Rank (width Es i) ↪o Rank (width Es i))
    (t : Fin m ↪o Fin A.tail) (r : Rank (Full+(m : Ordinal.{u}))) (hr : r.1<Full) :
    concatThin A g t r =
      A.rawBlock (chooseBlock Es ⟨r.1,hr⟩) (g _ (blockOffset Es ⟨r.1,hr⟩)) := by
  simp only [concatThin,dite_eq_left hr]

theorem concatThin_tail
    (g : ∀ i : Fin A.exponents.length,Rank (width Es i) ↪o Rank (width Es i))
    (t : Fin m ↪o Fin A.tail) (r : Rank (Full+(m : Ordinal.{u}))) (hr : Full≤r.1) :
    concatThin A g t r = A.rawTail (t (tailSlotOf r hr)) := by
  simp only [concatThin,dite_eq_right (not_lt_of_ge hr)]

theorem block_offset_lt_if_same (xs : List Ordinal.{u}) (x y : Rank (sums xs))
    (h : x<y) (i : Fin xs.length) (hx : chooseBlock xs x=i) (hy : chooseBlock xs y=i) :
    (hx ▸ blockOffset xs x : Rank (width xs i)) < (hy ▸ blockOffset xs y : Rank (width xs i)) := by
  have coe (i j : Fin xs.length) (h : i=j) (z : Rank (width xs i)) :
      (h ▸ z : Rank (width xs j)).1=z.1 := by subst j; rfl
  change (hx ▸ blockOffset xs x : Rank (width xs i)).1 <
    (hy ▸ blockOffset xs y : Rank (width xs i)).1
  rw [coe,coe]
  change x.1-start xs (chooseBlock xs x).1<y.1-start xs (chooseBlock xs y).1
  rw [hx,hy]
  have hlo : start xs i.1≤x.1 := by simpa only [hx] using (chooseBlock_bounds xs x).1
  have hhi : start xs i.1≤y.1 := by simpa only [hy] using (chooseBlock_bounds xs y).1
  have hs : start xs i.1+(x.1-start xs i.1)<start xs i.1+(y.1-start xs i.1) := by
    rwa [Ordinal.add_sub_cancel_of_le hlo,Ordinal.add_sub_cancel_of_le hhi]
  exact (add_lt_add_iff_left _).mp hs

theorem concatThin_strictMono
    (g : ∀ i : Fin A.exponents.length,Rank (width Es i) ↪o Rank (width Es i))
    (t : Fin m ↪o Fin A.tail) : StrictMono (concatThin A g t) := by
  intro r s h
  by_cases hr : r.1<Full
  · rw [concatThin_block A g t r hr]
    by_cases hs : s.1<Full
    · rw [concatThin_block A g t s hs]
      let x : Rank Full := ⟨r.1,hr⟩
      let y : Rank Full := ⟨s.1,hs⟩
      change A.rawBlock (chooseBlock Es x) (g _ (blockOffset Es x))<
        A.rawBlock (chooseBlock Es y) (g _ (blockOffset Es y))
      have hxy : x<y := h
      rcases (blockChoose_monotone Es hxy.le).lt_or_eq with hh|hh
      · exact block_lt_by_block hh _ _
      · have H (i j : Fin A.exponents.length) (e : i=j) (w : Rank (width Es i)) (z : Rank (width Es j))
            (h : (e ▸ w : Rank (width Es j))<z) :
            A.rawBlock i (g i w)<A.rawBlock j (g j z) := by
          subst j
          change start Es i.1+(g i w).1<start Es i.1+(g i z).1
          have hG : (g i w).1<(g i z).1 := (g i).strictMono h
          exact add_lt_add_right hG _
        exact H _ _ hh _ _ (block_offset_lt_if_same Es x y hxy (chooseBlock Es y) hh rfl)
    · rw [concatThin_tail A g t s (le_of_not_gt hs)]
      change (A.rawBlock _ _).1<(A.rawTail _).1
      exact (blockEmbed Es _ _).2.trans_le (A.rawTail_lower _)
  · have hr' : Full≤r.1 := le_of_not_gt hr
    have hs' : Full≤s.1 := hr'.trans h.le
    rw [concatThin_tail A g t r hr',concatThin_tail A g t s hs']
    apply A.rawTail_strictMono
    apply t.strictMono
    have hF : Full+((tailSlotOf r hr').1 : Ordinal.{u}) <
        Full+((tailSlotOf s hs').1 : Ordinal.{u}) := by rw [tailSlotOf_value,tailSlotOf_value]; exact h
    exact Nat.cast_lt.mp ((add_lt_add_iff_left _).mp hF)

theorem concatThin_paths
    (g : ∀ i : Fin A.exponents.length,Rank (width Es i) ↪o Rank (width Es i))
    (t : Fin m ↪o Fin A.tail)
    (hG : ∀ i x,∃ z : Ordinal.{u},(g i x).1=Order.succ z)
    (r : Rank (Full+(m : Ordinal.{u}))) (hLim : IsSuccLimit (concatThin A g t r).1) :
    IsSuccLimit r.1 := by
  by_cases hr : r.1<Full
  · rw [concatThin_block A g t r hr] at hLim
    obtain ⟨z,hz⟩ := hG (chooseBlock Es ⟨r.1,hr⟩) (blockOffset Es ⟨r.1,hr⟩)
    change IsSuccLimit (start Es _+(g _ (blockOffset Es ⟨r.1,hr⟩)).1) at hLim
    rw [hz,Order.succ_eq_add_one,←add_assoc,←Order.succ_eq_add_one] at hLim
    exact ((Order.not_isSuccLimit_succ _) hLim).elim
  · let hs : Full≤r.1 := le_of_not_gt hr
    let i := tailSlotOf r hs
    rw [concatThin_tail A g t r hs] at hLim
    change IsSuccLimit (Full+((t i).1 : Ordinal.{u})) at hLim
    have hz : (t i).1=0 := by
      by_contra h
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [hn,Nat.succ_eq_add_one,Nat.cast_add_one,←add_assoc,←Order.succ_eq_add_one] at hLim
      exact (Order.not_isSuccLimit_succ _) hLim
    have iz : i.1=0 := by
      by_contra h
      let z : Fin m := ⟨0,(Nat.pos_of_ne_zero h).trans i.2⟩
      have H : (t z).1 < (t i).1 := t.strictMono (show z < i from Nat.pos_of_ne_zero h)
      rw [hz] at H
      exact (Nat.not_lt_zero _) H
    rw [←tailSlotOf_value r hs]
    simpa only [i,iz,Nat.cast_zero,add_zero,hz] using hLim

/-- If either of two placed positions is in an infinite block, they
cannot form an adjacent pair. Uses the actual limit right boundaries. -/
theorem concatThin_adjacent_only_tail
    (g : ∀ i : Fin A.exponents.length,Rank (width Es i) ↪o Rank (width Es i))
    (t : Fin m ↪o Fin A.tail)
    (hG : ∀ i x y,(g i y).1≠(g i x).1+1)
    (r s : Rank (Full+(m : Ordinal.{u}))) (h : (concatThin A g t s).1=(concatThin A g t r).1+1) :
    Full≤r.1 ∧ Full≤s.1 := by
  have hr_lt : r<s := (concatThin_strictMono A g t).lt_iff_lt.mp (by
    change (concatThin A g t r).1<(concatThin A g t s).1
    rw [h]
    exact lt_add_one _)
  by_cases hr : r.1<Full
  · exfalso
    rw [concatThin_block A g t r hr] at h
    let x : Rank Full := ⟨r.1,hr⟩
    let i := chooseBlock Es x
    have hEnd : IsSuccLimit (start Es (i.1+1)) := by
      rw [start_end]
      exact Ordinal.isSuccLimit_add _ (infinitePower_isSuccLimit _ (A.positive _ (List.get_mem _ _)))
    have hb : (A.rawBlock i (g i (blockOffset Es x))).1 + 1 < start Es (i.1+1) := by
      change (start Es i.1+(g i (blockOffset Es x)).1)+1<start Es (i.1+1)
      simpa only [Order.succ_eq_add_one] using hEnd.succ_lt (placeBlock_lookup Es i _).2
    by_cases hs : s.1<Full
    · rw [concatThin_block A g t s hs] at h
      let y : Rank Full := ⟨s.1,hs⟩
      let j := chooseBlock Es y
      have hij : i≤j := blockChoose_monotone Es hr_lt.le
      rcases hij.lt_or_eq with hij|hij
      · have H : start Es (i.1+1)≤(A.rawBlock j (g j (blockOffset Es y))).1 :=
          (start_mono Es (Nat.succ_le_iff.mpr hij)).trans le_self_add
        exact hb.not_ge (h ▸ H)
      · have H (j' : Fin A.exponents.length) (e : j'=i) (w : Rank (width Es j'))
            (he : (A.rawBlock j' (g j' w)).1=(A.rawBlock i (g i (blockOffset Es x))).1+1) : False := by
          subst j'
          change start Es i.1+(g i w).1=start Es i.1+(g i (blockOffset Es x)).1+1 at he
          rw [add_assoc,add_right_inj] at he
          exact hG i (blockOffset Es x) w he
        exact H j hij.symm (blockOffset Es y) h
    · rw [concatThin_tail A g t s (le_of_not_gt hs)] at h
      exact hb.not_ge ((start_finEnd_le Es i).trans (h ▸ A.rawTail_lower _))
  
  · exact ⟨le_of_not_gt hr,(le_of_not_gt hr).trans hr_lt.le⟩

end
end DegreeOrdinal
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.concatThin_paths
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.concatThin_adjacent_only_tail
