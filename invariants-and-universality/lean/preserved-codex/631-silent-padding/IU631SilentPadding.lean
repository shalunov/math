import IU823Pair
open IU823FO Classical
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : IU823FO.Model.{u}} {Γ : Type u} {C : Ctx M Γ}
set_option maxHeartbeats 800000

/-- A singleton minority in one internally finite binary column. -/
def UniqueOutlier (n : N M) (w : N M → N M) (i : N M) :=
  i < n ∧ ∀ j, j < n → j ≠ i → w j ≠ w i

def outlierDataColumn (a i : N M) : N M := if i = a then 1 else 0
private def pairBit (a b i : N M) : N M := if i = a ∨ i = b then 1 else 0

private theorem four_ne (M : IU823FO.Model.{u}) :
    (0 : N M) ≠ 1 ∧ (0 : N M) ≠ S 1 ∧ (0 : N M) ≠ S (S 1) ∧
    (1 : N M) ≠ S 1 ∧ (1 : N M) ≠ S (S 1) ∧ (S (1 : N M) : N M) ≠ S (S 1) :=
  ⟨(sn (0 : N M)).symm,(sn _).symm,(sn _).symm,ne_of_lt (next _),
    ne_of_lt (trans (next _) (next _)),ne_of_lt (next _)⟩

private theorem twoOutside {n a b : N M} (hn : S (S (S 1)) ≤ n) :
    ∃ c d, c < n ∧ d < n ∧ c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b := by
  have h0 : (0 : N M) < n := tll (trans (next _) (trans (next _) (trans (next _) (next _)))) hn
  have h1 : (1 : N M) < n := tll (trans (next _) (trans (next _) (next _))) hn
  have h2 : (S (1 : N M)) < n := tll (trans (next _) (next _)) hn
  have h3 : (S (S (1 : N M))) < n := tll (next _) hn
  obtain ⟨ne01,ne02,ne03,ne12,ne13,ne23⟩ := four_ne M
  by_cases a0 : a = 0
  · by_cases b1 : b = 1
    · exact ⟨S 1,S (S 1),h2,h3,ne23,a0.symm ▸ ne02.symm,b1.symm ▸ ne12.symm,
        a0.symm ▸ ne03.symm,b1.symm ▸ ne13.symm⟩
    · by_cases b2 : b = S 1
      · exact ⟨1,S (S 1),h1,h3,ne13,a0.symm ▸ ne01.symm,b2.symm ▸ ne12,
          a0.symm ▸ ne03.symm,b2.symm ▸ ne23.symm⟩
      · exact ⟨1,S 1,h1,h2,ne12,a0.symm ▸ ne01.symm,(Ne.symm b1),a0.symm ▸ ne02.symm,(Ne.symm b2)⟩
  · by_cases a1 : a = 1
    · by_cases b0 : b = 0
      · exact ⟨S 1,S (S 1),h2,h3,ne23,a1.symm ▸ ne12.symm,b0.symm ▸ ne02.symm,
          a1.symm ▸ ne13.symm,b0.symm ▸ ne03.symm⟩
      · by_cases b2 : b = S 1
        · exact ⟨0,S (S 1),h0,h3,ne03,a1.symm ▸ ne01,b2.symm ▸ ne02,
            a1.symm ▸ ne13.symm,b2.symm ▸ ne23.symm⟩
        · exact ⟨0,S 1,h0,h2,ne02,a1.symm ▸ ne01,(Ne.symm b0),a1.symm ▸ ne12.symm,(Ne.symm b2)⟩
    · by_cases b0 : b = 0
      · by_cases a2 : a = S 1
        · exact ⟨1,S (S 1),h1,h3,ne13,(Ne.symm a1),b0.symm ▸ ne01.symm,
            a2.symm ▸ ne23.symm,b0.symm ▸ ne03.symm⟩
        · exact ⟨1,S 1,h1,h2,ne12,(Ne.symm a1),b0.symm ▸ ne01.symm,(Ne.symm a2),b0.symm ▸ ne02.symm⟩
      · by_cases b1 : b = 1
        · by_cases a2 : a = S 1
          · exact ⟨0,S (S 1),h0,h3,ne03,(Ne.symm a0),b1.symm ▸ ne01,
              a2.symm ▸ ne23.symm,b1.symm ▸ ne13.symm⟩
          · exact ⟨0,S 1,h0,h2,ne02,(Ne.symm a0),b1.symm ▸ ne01,(Ne.symm a2),b1.symm ▸ ne12.symm⟩
        · exact ⟨0,1,h0,h1,ne01,(Ne.symm a0),(Ne.symm b0),(Ne.symm a1),(Ne.symm b1)⟩

/-- Every pair-vs-rest column is invisible to the singleton-outlier
reader at every INTERNAL arity at least four. -/
private theorem silentPair {n a b : N M} (hn : S (S (S 1)) ≤ n)
    (ha : a < n) (hb : b < n) (ab : a ≠ b) (i : N M) :
    ¬ UniqueOutlier n (pairBit a b) i := by
  intro h
  by_cases ia : i = a
  · subst i
    exact h.2 b hb ab.symm (by simp [pairBit])
  by_cases ib : i = b
  · subst i
    exact h.2 a ha ab (by simp [pairBit])
  obtain ⟨c,d,hc,hd,cd,ca,cb,da,db⟩ := twoOutside (a:=a) (b:=b) hn
  by_cases ic : i = c
  · subst i
    exact h.2 d hd cd.symm (by simp [pairBit,ca,cb,da,db])
  · exact h.2 c hc (Ne.symm ic) (by simp [pairBit,ca,cb,ia,ib])

/-- At stage s read the encoded unordered pair of marked columns.
Invalid pair codes contribute an all-zero column. -/
def padColumn (n s i : N M) : N M :=
  let a := lo (lo s)
  let b := hi (lo s)
  if a < n ∧ b < n ∧ a ≠ b then pairBit a b i else 0

/-- The entire padding sequence is first-order definable on internal
naturals, including a nonstandard n. -/
theorem padColumn_def {n s i : Γ → N M} (nn : Num C n) (ss : Num C s) (ii : Num C i) :
    Num C (fun x => padColumn (n x) (s x) (i x)) := by
  unfold padColumn pairBit
  exact Num.cond ((Num.lt ss.lo.lo nn).and ((Num.lt ss.lo.hi nn).and
    (Num.eq ss.lo.lo ss.lo.hi).neg))
    (Num.cond ((Num.eq ii ss.lo.lo).or (Num.eq ii ss.lo.hi)) (Num.const 1) (Num.const 0))
    (Num.const 0)

/-- An invalid pair is all zero; valid pairs are silent. -/
theorem padColumn_silent {n : N M} (hn : S (S (S 1)) ≤ n) (s i : N M) :
    ¬ UniqueOutlier n (padColumn n s) i := by
  intro h
  by_cases e : lo (lo s) < n ∧ hi (lo s) < n ∧ lo (lo s) ≠ hi (lo s)
  · apply silentPair hn e.1 e.2.1 e.2.2 i
    have same : padColumn n s = pairBit (lo (lo s)) (hi (lo s)) := by
      funext j; simp [padColumn,e]
    rwa [same] at h
  obtain ⟨c,_,hc,_,_,ci,_,_,_⟩ := twoOutside (a:=i) (b:=i) hn
  apply h.2 c hc ci
  simp [padColumn,e]

/-- The silent padding separates every distinct pair arbitrarily late,
including an unused third branch when the prescribed orbit has only two
recurrent labels. -/
theorem padColumn_separates {n a b : N M} (hn : S (S (S 1)) ≤ n)
   (ha : a < n) (_hb : b < n) (ab : a ≠ b) (k : N M) :
    ∃ s, k ≤ s ∧ padColumn n s a ≠ padColumn n s b := by
  obtain ⟨c,_,hc,_,_,ca,cb,_,_⟩ := twoOutside (a:=a) (b:=b) hn
  refine ⟨cp (cp a c) k,cpR _ _,?_⟩
  have e : a < n ∧ c < n ∧ a ≠ c := ⟨ha,hc,ca.symm⟩
  have h10 : (1 : N M) ≠ 0 := sn (0 : N M)
  simp [padColumn,pairBit,e,ab.symm,cb.symm,h10]

/-- Active data columns have exactly the designated outlier. -/
theorem dataColumn_readout {n a : N M} (hn : S (S (S 1)) ≤ n) (ha : a < n) (i : N M) :
    UniqueOutlier n (outlierDataColumn a) i ↔ i = a := by
  have h10 : (1 : N M) ≠ 0 := sn (0 : N M)
  constructor
  · intro h
    by_cases e : i = a
    · exact e
    · obtain ⟨c,_,hc,_,_,ci,ca,_,_⟩ := twoOutside (a:=i) (b:=a) hn
      exact False.elim (h.2 c hc ci (by simp [outlierDataColumn,ca,e]))
  · rintro rfl
    exact ⟨ha,fun j _ e => by simp [outlierDataColumn,e,Ne.symm h10]⟩

end InvariantsUniversality.Chapter6.InternalJ
