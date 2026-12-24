import IUPrintedLimitStrips
import IUEndNumberCardinalCore

open Set Function Ordinal Order Filter Cardinal MeasureTheory
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter1
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section
universe u w z

def EndBoundingStripFeasible (a ell : Ordinal.{u}) (F : Set (ℕ→ℕ))
    (v : ℕ×ℕ→Ordinal.{u}) : Prop :=
  (∀ p,v p≤a) ∧ cut v Set.univ≤ell ∧ (∀ p,cut v {p}<ell) ∧ ∀ f∈F,cut v (printedStrip f)<ell

theorem endBounding_strip_inter_row_finite (f : ℕ→ℕ) (m : ℕ) :
    (printedStrip f∩printedRow m).Finite := by
  apply Set.Finite.of_injOn (f:=Prod.snd) (t:={k : ℕ | k≤f m}) _ _ (Set.finite_le_nat (f m))
  · intro p hp
    change p.2≤f m
    have r : p.1=m := hp.2
    exact r ▸ hp.1
  · intro p hp q hq e
    have a : p.1=m := hp.2
    have b : q.1=m := hq.2
    exact Prod.ext (a.trans b.symm) e

theorem endBounding_row_feasible {a ell : Ordinal.{u}} (hEll : ell≤a) (pEll : 0<ell)
    (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell) (F : Set (ℕ→ℕ)) (m : ℕ) :
    EndBoundingStripFeasible a ell F (printedRowVector r m) := by
  have lt := printedRowVector_lt pEll r hr m
  refine ⟨fun p=>(lt p).le.trans hEll,cut_le_height (fun p=>(lt p).le) Set.univ,?_,?_⟩
  · intro p
    exact printedRowVector_cut_finite pEll r hr m _ ((Set.finite_singleton _).subset (fun _ h=>h.1))
  · intro f _
    exact printedRowVector_cut_finite pEll r hr m _ (endBounding_strip_inter_row_finite f m)

theorem endBounding_rows_countable_exact
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (hEll : ell≤a) (pEll : 0<ell)
    (drop : tail a ell<a) (first : ∀ s<ell,tail a s=a)
    (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell) (mono : Monotone r) (cof : ∀ b<ell,∃ n,b<r n)
    (F : Set (ℕ→ℕ)) (un : printedUnboundedFamily F) (fm : ∀ f∈F,Monotone f)
    (L : LadderSystem.{u}) {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set (ℕ×ℕ)) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (corr : ∀ v,CutAdmissible (a:=a) L S T Q v ↔ EndBoundingStripFeasible a ell F v) :
    endNumberMinimum (a:=a) L S T Q=ℵ₀ := by
  let v (m : ℕ) := printedRowVector r m
  have ok (m : ℕ) := (corr (v m)).2 (endBounding_row_feasible hEll pEll r hr F m)
  have outside {v : ℕ×ℕ→Ordinal.{u}} (h : CutAdmissible (a:=a) L S T Q v) :
      ∃ N : ℕ,∃ d<ell,∀ m≥N,∀ k,v (m,k)≤d := by
    have sh := (corr v).1 h
    have lt (p : ℕ×ℕ) : v p<ell := (le_cut sh.1 (mem_singleton p)).trans_lt (sh.2.2.1 p)
    exact printedStrip_uniform_off_finite_rows r hr mono cof F un fm v lt sh.2.2.2
  have least := endNumberMinimum_isLeast (a:=a) L S T Q hQ
  have up : (ℵ₀ : Cardinal.{u+1})∈EndNumberSizes (a:=a) L S T Q := by
    let W := ULift.{u+1} ℕ
    refine ⟨W,inferInstance,by rw [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0],
      fun x=>v x.down,fun x=>ok x.down,?_⟩
    intro U
    obtain ⟨q,hq,eq⟩ := minResidual_attained ⟨v 0,ok 0⟩ a U
    have sh := (corr q).1 hq
    have qlt (t : ℕ×ℕ) : q t<ell := (le_cut sh.1 (mem_singleton t)).trans_lt (sh.2.2.1 t)
    by_cases hf : ∀ m,(U∩printedRow m).Finite
    · have bound := printedStrip_cut_lt_of_row_finite q qlt (outside hq) U hf
      exact ⟨ULift.up 0,(first _ (printedRowVector_cut_finite pEll r hr 0 U (hf 0))).trans ((first _ bound).symm.trans eq)⟩
    · push Not at hf
      obtain ⟨m,inf⟩ := hf
      have vm := printedRowVector_cut_infinite pEll r hr mono cof m U inf
      have low : tail a ell≤ResidualCut a L S T Q U :=
        (tail_antitone a (cut_le_height (fun t=>(qlt t).le) U)).trans_eq eq
      have rev : ResidualCut a L S T Q U≤tail a (cut (v m) U) := minResidual_le (ok m) a U
      refine ⟨ULift.up m,?_⟩
      change tail a (cut (v m) U)=ResidualCut a L S T Q U
      rw [vm] at rev ⊢
      exact low.antisymm rev
  have noExt : ¬∃ q,EndUniversalExtremal (a:=a) L S T Q q := by
    rintro ⟨q,adm,ext⟩
    have sh := (corr q).1 adm
    have lt (p : ℕ×ℕ) : q p<ell := (le_cut sh.1 (mem_singleton p)).trans_lt (sh.2.2.1 p)
    have fin := printedStrip_finitely_many_reached_rows q lt (outside adm)
    apply Set.infinite_univ (fin.subset ?_)
    intro m _
    have infRow : (printedRow m).Infinite := by
      have eq : printedRow m=Set.range (fun k : ℕ=>(m,k)) := by
        ext p
        rcases p with ⟨j,k⟩
        exact ⟨fun e=>⟨k,Prod.ext e.symm rfl⟩,fun ⟨l,e⟩=>(congrArg Prod.fst e).symm⟩
      rw [eq]
      exact Set.infinite_range_of_injective (fun _ _ e=>congrArg Prod.snd e)
    have eq : cut (v m) (printedRow m)=ell := printedRowVector_cut_infinite pEll r hr mono cof m _
      (inter_self _ ▸ infRow)
    change cut q (printedRow m)=ell
    refine (cut_le_height (fun t=>(lt t).le) _).antisymm (le_of_not_gt fun h=>?_ )
    have rev : ResidualCut a L S T Q (printedRow m)≤tail a (cut (v m) (printedRow m)) :=
      minResidual_le (ok m) a _
    rw [eq,← ext (printedRow m),first _ h] at rev
    exact drop.not_ge rev
  refine (least.2 up).antisymm ?_
  rcases endNumberMinimum_finite_or_infinite hc L S T Q hQ with one|inf
  · obtain ⟨W,hW,eq,j,cover⟩ := least.1
    let _ : Finite W := Cardinal.mk_lt_aleph0_iff.1 (by rw [eq,one]; exact Cardinal.one_lt_aleph0)
    exact (noExt (endNumberCover_finite_extremal hc L S T Q j cover)).elim
  · exact inf

#print axioms endBounding_rows_countable_exact
end
end InvariantsUniversality.Chapter18
