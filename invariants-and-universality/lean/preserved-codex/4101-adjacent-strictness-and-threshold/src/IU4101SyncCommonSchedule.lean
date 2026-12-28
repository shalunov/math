import IU4101SyncCommonCode
import IU4101SyncCommonRules
import IU4101SyncProjection
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU16410 IU823FO IU4101ChartLift IU4101ADRecoding
open IU4101CodedForce IU4101CodedForce.Ground IU4102 IU4103
universe u
variable {M : Model.{u}}
local instance (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
noncomputable section

/-- Decode a triple (x, y, rank code) of internal naturals. Codes not
    giving a rank in a impose no requirement. -/
def Compare (a e L P G Q J K T U X Y : M.obj) : BiTest M := fun n p q =>
  let i := IU4101RawPayload.rank e (hi (hi n))
  i ∈ a → Survey M.omega L P G Q J K T U X Y i (lo n).v (lo (hi n)).v p q

variable {a e L K B P G T X Q J U Y W R F D : M.obj}

theorem compare_paired (H : ZF M.obj) (e : M.obj) (tree : Tree M.omega a L K M.omega B)
    (l : Side M.omega a L K M.omega B P G T X) (m : Side M.omega a L K M.omega B Q J U Y)
    (sq : Square P Q G J W R) : Paired P Q (Compare a e L P G Q J K T U X Y) := by
  constructor
  · intro Γ A i p q n dp dq
    have di := IU4101RawPayload.rank_code (V.const e) n.hi.hi
    exact (di.mem (V.const a)).imp
      (survey_code M.omega L P G Q J K T U X Y di n.lo.v n.hi.lo.v dp dq)
  · intro n p q hp hq
    by_cases hi' : IU4101RawPayload.rank e (hi (hi n)) ∈ a
    · obtain ⟨r,s,pr,qs,d⟩ := survey_dense H tree hi' l m (lo n).ok (lo (hi n)).ok hp hq
      exact ⟨r,s,pr.1,qs.1,((sq.left p r).mp pr.2).2.2,
        ((sq.right q s).mp qs.2).2.2,fun _ => d⟩
    · exact ⟨p,q,hp,hq,fun _ v => v,fun _ v => v,fun h => (hi' h).elim⟩

theorem compare_hit (idx : Index a e)
    (hit : BothHit F D (Compare a e L P G Q J K T U X Y)) :
    Surveyed M.omega a L P G Q J K T U X Y F D := by
  intro i x y ia xw yw
  obtain ⟨n,ni⟩ := idx.all i ia
  obtain ⟨p,q,pf,qd,t⟩ := hit (cp ⟨x,xw⟩ (cp ⟨y,yw⟩ n))
  unfold Compare at t
  simp only [lo_cp,hi_cp,ni] at t
  exact ⟨p,q,pf,qd,t ia⟩

/-- Add this schedule to the product schedule of a paired realization.
    Only the two projections and the meeting property are used below. -/
theorem common_schedule (H : ZF M.obj) (idx : Index a e)
    (tree : Tree M.omega a L K M.omega B)
    (l : Side M.omega a L K M.omega B P G T X) (m : Side M.omega a L K M.omega B Q J U Y)
    (sq : Square P Q G J W R) :
    ∃ S, Schedule W R S ∧ ∀ Z F D, Projects Z F D → DirectedFilter P G F →
      DirectedFilter Q J D → Hits Z S → HitRules M.omega a L K T U X Y F D :=
  ⟨_,(compare_paired H e tree l m sq).schedule sq.prod sq.order,
    fun _ _ _ pr lf mf hit => (compare_hit idx (paired_hit pr hit)).rules H tree l m lf mf⟩

end
end IU4101Sync
