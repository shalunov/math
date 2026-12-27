import IU4101ExtractOldPaths

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ExtractOldPaths IU4101RecordKeyFilter IU4101NumericBorel IU4102.Native Classical
noncomputable section
namespace IU4101DistinctOldMatches
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 90000000
set_option maxRecDepth 17000

def firstLimitMatch (P : RawPlan M) (w j : N M) :=
  limitMatch P w j ∧ ∀ k : N M, k < j → look w k ≠ look w j

theorem first_limit_code (P : RawPlan M) {w j : Γ → N M} (dw : Num A w) (dj : Num A j) :
    IU823FO.D A (fun t => firstLimitMatch P (w t) (j t)) := by
  apply IU823FO.D.and (limit_match_code P dw dj)
  apply IU823FO.D.allN
  let k := Num.norm (V.last A)
  exact (k.lt dj.up).imp (((dw.up.look k).eq ((dw.look dj).up)).neg)

def distinctPositions (P : RawPlan M) (w : N M) :=
  positions (firstLimitMatch P w) (lo w)

theorem distinct_positions_code (P : RawPlan M) {w : Γ → N M} (dw : Num A w) :
    Num A (fun t => distinctPositions P (w t)) :=
  pos_code dw.lo (first_limit_code P dw.up (Num.norm (V.last A)))

def distinctPair (P : RawPlan M) (w j : N M) :=
  look w (look (distinctPositions P w) j)

theorem distinct_pair_code (P : RawPlan M) {w j : Γ → N M} (dw : Num A w) (dj : Num A j) :
    Num A (fun t => distinctPair P (w t) (j t)) :=
  dw.look ((distinct_positions_code P dw).look dj)

theorem distinct_index (P : RawPlan M) (w : N M) {j : N M} (hj : j < lo (distinctPositions P w)) :
    look (distinctPositions P w) j < lo w ∧ firstLimitMatch P w (look (distinctPositions P w) j) :=
  (member_positions (first_limit_code P (Num.const w)) _ _).mp ⟨j,hj,rfl⟩

/-- Exact omission of repeated encoded old limit match pairs, with no
loss of a source/target match from an internally finite legal list. -/
theorem old_match_cover (P : RawPlan M) (w : N M) (v : N M) :
    (∃ j : N M, j < lo (distinctPositions P w) ∧ distinctPair P w j = v) ↔
      ∃ j : N M, j < lo (chosen P w) ∧ pairAt P w j = v := by
  constructor
  · rintro ⟨j,hj,e⟩
    let i := look (distinctPositions P w) j
    have dd := distinct_index P w hj
    obtain ⟨k,kh,ki⟩ := (member_positions (limit_match_code P (Num.const w)) (lo w) i).mpr ⟨dd.1,dd.2.1⟩
    exact ⟨k,kh,(congrArg (look w) ki).trans e⟩
  · rintro ⟨j,hj,e⟩
    let i := look (chosen P w) j
    have dd := (member_positions (limit_match_code P (Num.const w)) (lo w) i).mp ⟨j,hj,rfl⟩
    have ex : ∃ k : N M, k < lo w ∧ look w k = v := ⟨i,dd.1,e⟩
    let k := Num.norm (V.root M)
    obtain ⟨m,⟨bm,vm⟩,least⟩ := TraceP.least_exists
      ((k.lt (Num.const (lo w))).and (((Num.const w).look k).eq (Num.const v))) ex
    have lm : limitMatch P w m := by
      unfold limitMatch at dd ⊢
      rw [vm]
      exact e ▸ dd.2
    have first : firstLimitMatch P w m := ⟨lm,fun l ll e' => least l ll ⟨IU823FO.trans ll bm,e'.trans vm⟩⟩
    obtain ⟨k,kh,km⟩ := (member_positions (first_limit_code P (Num.const w)) (lo w) m).mpr ⟨bm,first⟩
    exact ⟨k,kh,(congrArg (look w) km).trans vm⟩

theorem distinct_pairs_neq (P : RawPlan M) (w : N M) {i j : N M}
    (iJ : i < j) (jW : j < lo (distinctPositions P w)) :
    distinctPair P w i ≠ distinctPair P w j := by
  have inc := increasing_positions (first_limit_code P (Num.const w)) (lo w) i j iJ jW
  exact (distinct_index P w jW).2.2 _ inc

end IU4101DistinctOldMatches
