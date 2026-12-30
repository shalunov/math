import IU13BNativeRule5ParseFree

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}} {U Raw Var F P : V.obj}

theorem operand_at_iff (tr : V.isTrans U) {c : V.obj} (cu : V.mem c U) (t a : V.obj) :
    OperandAt V U c t a ↔ rootOperand V c t a := by
  constructor
  · rintro ⟨r,_,i,_,e,eu,k,_,eq,er,rd⟩
    exact ⟨e,k,i,r,er,eq,(parse_edge tr eu _ _ _).mp rd⟩
  · rintro ⟨e,k,i,r,rfl,rfl,rd⟩
    obtain ⟨ru,iu⟩ := parse_pair tr cu
    obtain ⟨eu,ku⟩ := parse_pair tr ru
    exact ⟨_,ru,_,iu,_,eu,_,ku,rfl,rfl,(parse_edge tr eu _ _ _).mpr rd⟩

theorem child_at_iff (tr : V.isTrans U) {c d : V.obj} (cu : V.mem c U)
    (du : V.mem d U) (t : V.obj) : ChildAt V U c t d ↔ rootChild V c t d := by
  constructor
  · rintro ⟨r,_,i,_,j,_,e,eu,k,_,eq,er,ed,rd⟩
    exact ⟨e,k,i,j,r,er,eq,ed,(parse_edge tr eu _ _ _).mp rd⟩
  · rintro ⟨e,k,i,j,r,rfl,rfl,rfl,rd⟩
    obtain ⟨ru,iu⟩ := parse_pair tr cu
    obtain ⟨eu,ku⟩ := parse_pair tr ru
    exact ⟨_,ru,_,iu,_,(parse_pair tr du).2,_,eu,_,ku,rfl,rfl,rfl,(parse_edge tr eu _ _ _).mpr rd⟩

theorem parser_next_iff (tr : V.isTrans U) {j n : V.obj} (ju : V.mem j U)
    (nu : V.mem n U) : ScopedNext V U j n ↔ n = V.succ j := by
  constructor
  · intro h
    apply V.laws.ext
    intro x
    rw [V.mem_succ]
    exact ⟨fun z => (h x (tr _ nu _ z)).mp z,
      fun z => (h _ (z.elim (fun p => tr _ ju _ p) (fun e => e.symm ▸ ju))).mpr z⟩
  · rintro rfl _ _
    exact V.mem_succ _ _

theorem free_grammar_iff (tr : V.isTrans U) (rw : V.sub Raw U) (ow : V.sub V.omega U) :
    FreeGrammar V U V.omega (Frame.tag V 5) (Frame.tag V 6) (Frame.tag V 7) Raw Var F ↔
      ∀ c, V.mem c Raw → ∀ j, V.mem j V.omega →
        (V.atPair F c j ↔ freeStep V V.omega
          (Frame.tag V 5) (Frame.tag V 6) (Frame.tag V 7) Raw Var F c j) := by
  unfold FreeGrammar freeStep
  refine forall_congr' fun c => imp_congr_right fun cr =>
    forall_congr' fun j => imp_congr_right fun jw => iff_congr Iff.rfl ?_
  have cu := rw _ cr
  refine or_congr ?_ (or_congr ?_ ?_)
  · exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr (operand_at_iff tr cu _ _) Iff.rfl
  · exact exists_congr fun d => and_congr_right fun dr =>
      and_congr (or_congr (child_at_iff tr cu (rw d dr) _)
        (child_at_iff tr cu (rw d dr) _)) Iff.rfl
  · exact exists_congr fun d => and_congr_right fun dr => exists_congr fun n =>
      and_congr_right fun nw => and_congr (child_at_iff tr cu (rw d dr) _)
        (and_congr (parser_next_iff tr (ow _ jw) (ow _ nw)) Iff.rfl)

theorem free_grammar_of_raw (tr : V.isTrans U) (rw : V.sub Raw U)
    (ow : V.sub V.omega U) (free : RawFree V Raw Var F) :
    FreeGrammar V U V.omega (Frame.tag V 5) (Frame.tag V 6) (Frame.tag V 7) Raw Var F :=
  (free_grammar_iff tr rw ow).mpr (fun _ cr _ jw => free.2 _ _ cr jw)

theorem raw_free_rank {δ W : V.obj} (d : Inaccessible V δ) (h : levels V δ W)
    (raw : V.mem Raw (V.app W δ)) (free : RawFree V Raw Var F) :
    V.mem F (V.app W δ) := by
  obtain ⟨C,c⟩ := V.cartesian Raw V.omega
  exact rank_subset_mem h (limit_rank_product_object d h raw (rank_omega_mem d h) c)
    (fun p pf => (c p).mpr (free.1 _ pf))

/-- Every parameter used in the two scoped decoder clauses lies in Vδ.
No closure of the moving β under successors is needed. -/
theorem parse_and_free {δ W : V.obj} (d : Inaccessible V δ) (h : levels V δ W)
    (tr : V.isTrans U) (incl : V.sub (V.app W δ) U)
    (sy : Frame.Syntax V P Raw) (free : RawFree V Raw Var F) :
    V.mem (V.power P) U ∧ V.mem (Frame.child V) U ∧ V.mem (Frame.masks V) U ∧
      V.mem Raw U ∧ V.mem F U ∧
      Parse V U V.omega (V.power P) (Frame.child V) (Frame.masks V) Raw ∧
      FreeGrammar V U V.omega (Frame.tag V 5) (Frame.tag V 6) (Frame.tag V 7) Raw Var F := by
  obtain ⟨power,child,mask⟩ := parse_bounds d h sy
  have raw := parse_raw_rank d h sy
  exact ⟨incl _ power,incl _ child,incl _ mask,incl _ raw,incl _ (raw_free_rank d h raw free),
    parse_of_syntax tr sy,free_grammar_of_raw tr (tr _ (incl _ raw))
      (tr _ (incl _ (rank_omega_mem d h))) free⟩

end IU13B1.RankClock.Rule5.Scope
