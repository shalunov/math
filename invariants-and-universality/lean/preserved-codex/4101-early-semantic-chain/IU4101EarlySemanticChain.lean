import IU4101RootedSuccessorReadout

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift
open IU4101ThirdPrefixNames IU4101ThirdPrefixReadout IU4101FirstAddressRanks IU4101SemanticSuccessor
open IU4101RootedSuccessorReadout IU4101FirstSuccessorObservation IU4101SuccessorPrefix IU4102.Native Classical
noncomputable section
namespace IU4101EarlySemanticChain
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 26000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Compare (b : ValueBank M) (B E r : M.obj) :=
  ∀ {D U J J' f t : M.obj}, IU4102.val B D J → IU4102.val B U J' →
    IU4102.val J r f → IU4102.val J' r t → ∀ k l : N M,
      IU4102.rel E r (read M f k.v) (read M t l.v) ↔ b.value D k = b.value U l

/-- Reuse the checked two actual evaluated successor layers of the fixed
    diagram, then identify the concrete model-family input to the general
    rooted successor step. -/
theorem actual_second_compare {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p z i j : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a) (zv : IU4102.void z)
    (si : IU4102.succ z i) (sj : IU4102.succ i j) :
    Compare (initialTwo z i j) B E j := by
  have zz := IU4103.emptyEq P.H zv M.empty_spec
  subst z
  intro D U J J' f t eD eU fD tU k l
  let bank := diagram.toFixedBank
  let hw := bank.toFixedHardware
  obtain ⟨rd,e⟩ := (bank.eval _ _).mp eD
  obtain ⟨ru,eu⟩ := (bank.eval _ _).mp eU
  obtain ⟨n,vn⟩ := IU4103.total e.1 ia
  obtain ⟨m,vm⟩ := IU4103.total eu.1 ia
  obtain ⟨g,vg⟩ := IU4103.total hw.first (.inl za)
  obtain ⟨h,vh⟩ := IU4103.total hw.second (.inl za)
  obtain ⟨d,vd⟩ := IU4103.total hw.defaults (.inl za)
  obtain ⟨g',vg'⟩ := IU4103.total hw.first (.inl ia)
  obtain ⟨h',vh'⟩ := IU4103.total hw.second (.inl ia)
  obtain ⟨d',vd'⟩ := IU4103.total hw.defaults (.inl ia)
  have n' := designated_first_roster P diagram scheduled za ia zv si vg vh vd eD vn
  have m' := designated_first_roster P diagram scheduled za ia zv si vg vh vd eU vm
  have f' := actual_second_roster P diagram scheduled ia ja zv si sj vg' vh' vd' eD vn fD
  have t' := actual_second_roster P diagram scheduled ia ja zv si sj vg' vh' vd' eU vm tU
  obtain ⟨Y',ey⟩ := IU4101.rowSet tw.1 (.inl za)
  have hy (x : M.obj) := (ey x).trans (IU4101TargetRows.zeroRow M tw (.inl za) x)
  have prev := first_value_eq tw lad ha za ia zv si hy (hw.tags _ _ _ vg vh) rd ru n' m'
  exact second_value_eq tw lad ha ia ja sj (hw.tags _ _ _ vg' vh') f' t' prev
    (legal_read_old f'.1 k.ok) (legal_read_old t'.1 l.ok)

theorem compare_next_of_no_parent {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p i j : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (ia : M.mem i P.a) (ja : M.mem j P.a) (sj : IU4102.succ i j)
    (b : ValueBank M) (prior : Compare b B E i)
    (root : ∀ Z, IU4102.val T j Z → ∀ k r m, ¬ ParentCoord Z k r m) :
    Compare (successor b j) B E j := by
  intro D U J J' f t eD eU fD tU k l
  let bank := diagram.toFixedBank
  let hw := bank.toFixedHardware
  obtain ⟨_,e⟩ := (bank.eval _ _).mp eD
  obtain ⟨_,eu⟩ := (bank.eval _ _).mp eU
  obtain ⟨n,vn⟩ := IU4103.total e.1 ia
  obtain ⟨m,vm⟩ := IU4103.total eu.1 ia
  obtain ⟨g,vg⟩ := IU4103.total hw.first (.inl ia)
  obtain ⟨h,vh⟩ := IU4103.total hw.second (.inl ia)
  obtain ⟨d,vd⟩ := IU4103.total hw.defaults (.inl ia)
  have fr := actual_root_roster P diagram root ia ja sj vg vh vd eD vn fD
  have tr := actual_root_roster P diagram root ia ja sj vg vh vd eU vm tU
  exact root_value_eq tw lad ha ia ja sj (hw.tags _ _ _ vg vh) fr tr b (prior eD eU vn vm)
    (legal_read_old fr.1 k.ok) (legal_read_old tr.1 l.ok)

theorem no_parent_of_unscheduled {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p z j : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (no : ¬ TripleRank M.omega P.a z j) :
    ∀ Z, IU4102.val T j Z → ∀ k r m, ¬ ParentCoord Z k r m := by
  intro Z jZ k r m h
  obtain ⟨n,s,t,u,e,g,⟨l,_,_,_,_,ni,_⟩,_,_,_,_,_⟩ :=
    (diagram.toFixedBank.toFixedHardware.parents j Z k r m jZ).mp h
  exact no (scheduled l n j ni)

/-- The actual third through fifth raw value banks on one original fixed
    diagram (the last root-only ranks before a possible non-root address).
    Both direction of every comparison use the same native evaluator. -/
theorem first_five_semantic_compare {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p z i j r s t : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (ra : M.mem r P.a) (sa : M.mem s P.a) (ta : M.mem t P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (sr : IU4102.succ j r) (ss : IU4102.succ r s) (st : IU4102.succ s t) :
    let b₃ := successor (initialTwo z i j) r
    let b₄ := successor b₃ s
    let b₅ := successor b₄ t
    Compare b₃ B E r ∧ Compare b₄ B E s ∧ Compare b₅ B E t := by
  have eq₂ : Compare (initialTwo z i j) B E j := actual_second_compare diagram scheduled tw lad ha za ia ja zv si sj
  have eq₃ : Compare (successor (initialTwo z i j) r) B E r := compare_next_of_no_parent diagram tw lad ha ja ra sr (initialTwo z i j) eq₂
    (fun _ => no_parent_zero_through_third P diagram lad scheduled zv si sj sr)
  have eq₄ : Compare (successor (successor (initialTwo z i j) r) s) B E s := compare_next_of_no_parent diagram tw lad ha ra sa ss _ eq₃
    (no_parent_of_unscheduled diagram scheduled (fourth_rank_not_scheduled P.H P.hw zv si sj sr ss))
  have eq₅ : Compare (successor (successor (successor (initialTwo z i j) r) s) t) B E t := compare_next_of_no_parent diagram tw lad ha sa ta st _ eq₄
    (no_parent_of_unscheduled diagram scheduled (fifth_rank_not_scheduled P.H P.hw zv si sj sr ss st))
  exact ⟨eq₃,eq₄,eq₅⟩

end IU4101EarlySemanticChain
