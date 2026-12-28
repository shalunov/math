import IU1077RankCancellation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

open Cancellation
variable (P : Parameters)

theorem pure_one_balance (hp : Odd P.p.val) (u : Disk P.Label)
    (whole : ∀ c ∈ u, P.PureOne c.idx) (e : boundary P.relator u = 1) : counts u = 0 := by
  by_cases ne : u = []
  · rw [ne,count_nil]
  obtain ⟨l,a,b,t,s,k⟩ := P.pure_one_pair hp whole ne e
  obtain ⟨f,g⟩ := P.opposed_drop k
  obtain ⟨bd,ct,_⟩ := slide_invariants P.relator P.rank s
  have hl := (slide_support P.relator s P.PureOne).mp whole
  have lis : ∀ c ∈ l++t, P.PureOne c.idx := by
    simp only [List.forall_mem_append,List.forall_mem_cons] at *
    exact ⟨hl.1,hl.2.2.2⟩
  rw [bd,bd_append,bd_cons,bd_cons,← mul_assoc (a.word _),f,one_mul,← bd_append] at e
  have lower : (l++t).length < u.length := by rw [slide_length P.relator s]; simp
  have ih := pure_one_balance hp (l ++ t) lis e
  rw [ct,count_append,count_cons,count_cons,← add_assoc a.count,g,zero_add,← count_append,ih]
termination_by u.length
decreasing_by exact lower

abbrev PureIndex := {i : P.Label // P.PureOne i}
def powerFamily (x : P.PureIndex) := P.relator x.val
def fullCell (c : Cell P.PureIndex) : Cell P.Label := ⟨c.idx.val,c.pos,c.path⟩

theorem power_boundary (v : Disk P.PureIndex) :
    boundary P.relator (v.map P.fullCell) = boundary P.powerFamily v := by
  simp only [boundary,map_map]
  rfl

theorem power_count (i : P.PureIndex) (v : Disk P.PureIndex) :
    counts (v.map P.fullCell) i.val = counts v i := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    rw [map_cons,count_cons,count_cons,Finsupp.add_apply,Finsupp.add_apply,ih]
    congr 1
    simp only [Cell.count,fullCell,Finsupp.single_apply,Subtype.val_inj]
    congr 1

end
end IU1077.Graded.Parameters
