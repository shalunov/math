import SharpActualEMPaddedRoots
import SharpActualEMLimitClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {H : V.obj}

/-- At the actual omega stage we have only pairing and union. In
particular no infinite assignment tail is assumed to be there. -/
structure SharpEMFiniteOps (V : ZFCModel.{0}) (H : V.obj) : Prop where
  pair : ∀ x y, V.mem x H → V.mem y H → V.mem (V.pair x y) H
  sUnion : ∀ x, V.mem x H → V.mem (V.sUnion x) H

-- The following finite induction and square argument specialize the
-- proofs of SharpActualEMFiniteHull to these two operations alone.
private theorem emStageOrderedIn (cl : SharpEMFiniteOps V H)
    {x y : V.obj} (xh : V.mem x H) (yh : V.mem y H) : V.mem (V.ordered x y) H :=
  cl.pair _ _ (cl.pair _ _ xh xh) (cl.pair _ _ xh yh)

private theorem emStageJoinIn (cl : SharpEMFiniteOps V H)
    {x y : V.obj} (xh : V.mem x H) (yh : V.mem y H) :
    ∃ z, V.mem z H ∧ ∀ t, V.mem t z ↔ V.mem t x ∨ V.mem t y := by
  refine ⟨_,cl.sUnion _ (cl.pair _ _ xh yh),fun t => ?_⟩
  rw [V.laws.union_spec]
  constructor
  · rintro ⟨u,up,tu⟩
    rcases (V.laws.pair_spec _ _ _).mp up with rfl|rfl
    · exact .inl tu
    · exact .inr tu
  · rintro (h|h)
    · exact ⟨x,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · exact ⟨y,(V.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩

/-- Collect an internally finite union from single rows in H.
Induction takes place over the model's own omega. -/
theorem sharp_actual_em_stage_finite_join (cl : SharpEMFiniteOps V H) (zh : V.mem V.empty H)
    (R : V.obj) (rows : ∀ i, V.mem i V.omega → ∃ X, V.mem X H ∧
      ∀ z, V.mem z X ↔ V.atPair R i z) :
    ∀ b, V.mem b V.omega → ∃ Y, V.mem Y H ∧ ∀ z,
      V.mem z Y ↔ ∃ i, V.mem i b ∧ V.atPair R i z := by
  let p (b : V.obj) := ∃ Y, V.mem Y H ∧ ∀ z, V.mem z Y ↔ ∃ i, V.mem i b ∧ V.atPair R i z
  refine V.induct (push H (V.env R)) (fun s => ∃ Y, V.mem Y (s 1) ∧ ∀ z,
    V.mem z Y ↔ ∃ i, V.mem i (s 0) ∧ V.atPair (s 2) i z) (by int16410) ?_ ?_
  · change p V.empty
    exact ⟨_,zh,fun z => ⟨fun h => (V.laws.empty_spec _ h).elim,
      fun ⟨_,h,_⟩ => (V.laws.empty_spec _ h).elim⟩⟩
  · intro n no prev
    change p n at prev
    change p (V.succ n)
    obtain ⟨X,xh,x⟩ := prev
    obtain ⟨Y,yh,y⟩ := rows n no
    obtain ⟨Z,zt,r⟩ := emStageJoinIn cl xh yh
    refine ⟨Z,zt,fun z => ?_⟩
    rw [r,x,y]
    constructor
    · rintro (⟨i,h,e⟩|e)
      · exact ⟨_,(V.mem_succ _ _).mpr (.inl h),e⟩
      · exact ⟨_,(V.mem_succ _ _).mpr (.inr rfl),e⟩
    · rintro ⟨i,h,e⟩
      rcases (V.mem_succ _ _).mp h with t|rfl
      · exact .inl ⟨i,t,e⟩
      · exact .inr e

private theorem emStageFstRelation (V : ZFCModel.{0}) (Y : V.obj) :
    ∃ R, ∀ i z, V.mem i V.omega →
      (V.atPair R i z ↔ V.mem z Y ∧ ∃ j, z = V.ordered i j) := by
  obtain ⟨R,r⟩ := V.relate V.omega Y (V.env V.empty)
    (fun s => ∃ j, s 1 = V.ordered (s 0) j) (by int16410)
  exact ⟨R,fun i z io => ⟨fun h => let zy := (emCompiler_sharp_rel_bound_cross r h).2
    ⟨zy,(r.2 _ _ io zy).mp h⟩,fun ⟨zy,p⟩ => (r.2 _ _ io zy).mpr p⟩⟩

/-- Every ambient subset of the internally finite square belongs to
H. No internal power set of the square in H is required. -/
theorem sharp_actual_em_stage_square (cl : SharpEMFiniteOps V H)
    (oh : V.sub V.omega H) {b Y : V.obj} (bo : V.mem b V.omega)
    (bound : ∀ z, V.mem z Y → ∃ i j, V.mem i b ∧ V.mem j b ∧ z = V.ordered i j) :
    V.mem Y H := by
  have zh := oh _ V.laws.infinity.1.1
  have below := V.omega_ord.1 _ bo
  obtain ⟨R,r⟩ := emStageFstRelation V Y
  have rows (i : V.obj) (io : V.mem i V.omega) :
      ∃ X, V.mem X H ∧ ∀ z, V.mem z X ↔ V.atPair R i z := by
    obtain ⟨S,s⟩ := V.relate V.omega Y (V.env i)
      (fun w => w 1 = V.ordered (w 2) (w 0)) (by int16410)
    change V.Rel V.omega Y S (fun j z => z = V.ordered i j) at s
    have col (j : V.obj) (jo : V.mem j V.omega) :
        ∃ X, V.mem X H ∧ ∀ z, V.mem z X ↔ V.atPair S j z := by
      have read (z : V.obj) : V.atPair S j z ↔ V.mem z Y ∧ z = V.ordered i j :=
        ⟨fun h => let zy := (emCompiler_sharp_rel_bound_cross s h).2
          ⟨zy,(s.2 _ _ jo zy).mp h⟩,fun ⟨zy,p⟩ => (s.2 _ _ jo zy).mpr p⟩
      by_cases yes : V.mem (V.ordered i j) Y
      · have ij := emStageOrderedIn cl (oh _ io) (oh _ jo)
        refine ⟨_,cl.pair _ _ ij ij,fun z => ?_⟩
        rw [V.laws.pair_spec,read]
        exact ⟨fun h => let e := h.elim id id
          ⟨e.symm ▸ yes,e⟩,fun h => .inl h.2⟩
      · exact ⟨_,zh,fun z => ⟨fun h => (V.laws.empty_spec _ h).elim,fun h =>
          let q := (read _).mp h
          (yes (q.2 ▸ q.1)).elim⟩⟩
    obtain ⟨X,xh,x⟩ := sharp_actual_em_stage_finite_join cl zh S col b bo
    refine ⟨X,xh,fun z => ?_⟩
    rw [x,r _ _ io]
    constructor
    · rintro ⟨j,jb,h⟩
      have zy := (emCompiler_sharp_rel_bound_cross s h).2
      exact ⟨zy,j,(s.2 _ _ (below _ jb) zy).mp h⟩
    · rintro ⟨zy,j,rfl⟩
      obtain ⟨a,d,_,db,e⟩ := bound _ zy
      have jb : V.mem j b := (ordered_inj (M := V) e).2.symm ▸ db
      exact ⟨j,jb,(s.2 _ _ (below _ jb) zy).mpr rfl⟩
  obtain ⟨X,xh,x⟩ := sharp_actual_em_stage_finite_join cl zh R rows b bo
  have eq : X = Y := V.laws.ext _ _ fun z => (x z).trans
    ⟨fun ⟨i,ib,h⟩ => ((r _ _ (below _ ib)).mp h).1,fun zy => by
      obtain ⟨i,j,ib,_,e⟩ := bound _ zy
      exact ⟨_,ib,(r _ _ (below _ ib)).mpr ⟨zy,j,e⟩⟩⟩
  exact eq ▸ xh

/-- After the finite prefix, only two further stages beyond one
containing the tail graphs suffice, uniformly in the prefix bound. -/
theorem sharp_actual_em_stage_padded_map (cl : SharpEMFiniteOps V H)
    (oh : V.sub V.omega H) {A Y Z W : V.obj}
    (hy : V.sub H Y) (tz : V.isTrans Z)
    (tails : ∀ b, V.mem b V.omega → ∃ L, V.mem L Y ∧ ∀ z, V.mem z L ↔
      ∃ i, V.mem i V.omega ∧ ¬ V.mem i b ∧ z = V.ordered i V.empty)
    (yz : sharpMarkedDefBase V A Y Z) (zw : sharpMarkedDefBase V A Z W)
    {b U f : V.obj} (bo : V.mem b V.omega)
    (fm : V.Map f V.omega U) (values : ∀ i, V.mem i V.omega → V.mem (V.app f i) H)
    (tail : ∀ i, V.mem i V.omega → ¬ V.mem i b → V.atPair f i V.empty) :
    V.mem f W := by
  obtain ⟨R,r⟩ := emStageFstRelation V f
  have rows (i : V.obj) (io : V.mem i V.omega) :
      ∃ X, V.mem X H ∧ ∀ z, V.mem z X ↔ V.atPair R i z := by
    have p := emStageOrderedIn cl (oh _ io) (values i io)
    refine ⟨_,cl.pair _ _ p p,fun z => ?_⟩
    rw [V.laws.pair_spec,r _ _ io]
    constructor
    · intro h
      obtain rfl := h.elim id id
      exact ⟨(fm.2 _ io).2,_,rfl⟩
    · rintro ⟨h,j,rfl⟩
      exact .inl (congrArg (V.ordered i) (map_at fm h).symm)
  obtain ⟨X,xh,x⟩ := sharp_actual_em_stage_finite_join cl (oh _ V.laws.infinity.1.1) R rows b bo
  obtain ⟨L,ly,l⟩ := tails b bo
  have yh := sharp_actual_em_step_union zw tz (sharp_actual_em_step_pair yz (hy _ xh) ly)
  have y (t : V.obj) : V.mem t (V.sUnion (V.pair X L)) ↔ V.mem t X ∨ V.mem t L := by
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨u,up,tu⟩
      rcases (V.laws.pair_spec _ _ _).mp up with rfl|rfl
      · exact .inl tu
      · exact .inr tu
    · rintro (h|h)
      · exact ⟨X,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
      · exact ⟨L,(V.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩
  have eq : V.sUnion (V.pair X L) = f := by
    apply V.laws.ext
    intro z
    rw [y,x,l]
    constructor
    · rintro (⟨i,ib,h⟩|⟨i,io,ib,rfl⟩)
      · exact ((r _ _ (V.omega_ord.1 _ bo _ ib)).mp h).1
      · exact tail _ io ib
    · intro zf
      obtain ⟨i,io,rfl⟩ := fm.1 z zf
      by_cases ib : V.mem i b
      · exact .inl ⟨i,ib,(r _ _ io).mpr ⟨zf,_,rfl⟩⟩
      · exact .inr ⟨i,io,ib,congrArg (V.ordered i) (map_at fm (tail _ io ib))⟩
  exact eq ▸ yh

end IU13B2.Dyadic.InternalTree.Loom
