import IU13BNativeRule5CollapsedValues

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

/-- Separate the intersection of all scoped families in the full
product of assignment powersets. This keeps the closure operations
internal, without enumerating formulas externally. -/
theorem least_scoped_family (V : ZFCModel.{0}) (U n S R PS PR : V.obj) :
    ∃ F, V.Rel PS PR F (fun D E =>
      ∀ K, Family V U n S R PS PR K → V.atPair K D E) ∧
      Family V U n S R PS PR F := by
  obtain ⟨F,r⟩ := V.relate PS PR (push U (push n (push S (push R (push PS (V.env PR))))))
    (fun s => ∀ K, Family V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) K → V.atPair K (s 0) (s 1))
    (by unfold Family Equality Membership Minus Meet Project; sets16410)
  change V.Rel PS PR F (fun D E => ∀ K, Family V U n S R PS PR K → V.atPair K D E) at r
  refine ⟨F,r,?_,?_,?_,?_⟩
  · intro d dp e ep i ni j nj a
    exact (r.2 _ _ dp ep).mpr (fun _ k => k.1 d dp e ep i ni j nj a)
  · intro d dp e ep l lp w wp de dl ew
    exact (r.2 _ _ lp wp).mpr (fun K k =>
      k.2.1 d dp e ep l lp w wp ((r.2 _ _ dp ep).mp de K k) dl ew)
  · intro d dp e ep l lp w wp p pp q qp de lw a b
    exact (r.2 _ _ pp qp).mpr (fun K k =>
      k.2.2.1 d dp e ep l lp w wp p pp q qp
        ((r.2 _ _ dp ep).mp de K k) ((r.2 _ _ lp wp).mp lw K k) a b)
  · intro d dp e ep l lp w wp i ni de a b
    exact (r.2 _ _ lp wp).mpr (fun K k =>
      k.2.2.2 d dp e ep l lp w wp i ni ((r.2 _ _ dp ep).mp de K k) a b)

end IU13B1.RankClock.Rule5.Scope
