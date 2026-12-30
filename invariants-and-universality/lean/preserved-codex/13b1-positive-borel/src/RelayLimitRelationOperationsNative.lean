import RelayLimitTupleStocksNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.InternalTree.SyntaxAll
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

inductive LimitRelationOp where
  | equal | member | negate | intersect | project

def StageRelationOperation (M : ZFCModel.{0}) (o : LimitRelationOp)
    (n X U a b i j C : M.obj) :=
  match o with
  | .equal => internalAtom M U C i j True
  | .member => internalAtom M U C i j False
  | .negate => IU13B1.Large.minus M U a C
  | .intersect => IU13B1.Large.meet M a b C
  | .project => IU13B1.Large.project M n X a i C

theorem stage_relation_operation_form (o : LimitRelationOp) (n X U a b i j C : Nat) :
    Uniform (fun M s => StageRelationOperation M o (s n) (s X) (s U) (s a) (s b) (s i) (s j) (s C)) := by
  cases o
  · exact internal_atom_form U C i j True
  · exact internal_atom_form U C i j False
  · unfold StageRelationOperation IU13B1.Large.minus
    repeat first | apply memF | apply SyntaxAll.cond | apply con | apply notF | apply allF
  · unfold StageRelationOperation IU13B1.Large.meet
    repeat first | apply memF | apply SyntaxAll.cond | apply con | apply allF
  · exact project_form n X a i C

def StageOperationValid (M : ZFCModel.{0}) (o : LimitRelationOp) (n i j : M.obj) :=
  match o with
  | .equal | .member => M.mem i n ∧ M.mem j n
  | .project => M.mem i n
  | .negate | .intersect => True

theorem actual_stage_relation_operation {n X U a b i j : M.obj}
    (o : LimitRelationOp) (code : codes M n X U)
    (valid : StageOperationValid M o n i j) (sa : M.sub a U) :
    ∃ C, M.sub C U ∧ StageRelationOperation M o n X U a b i j C := by
  cases o
  · obtain ⟨C,c⟩ := Emb.atom_set code valid.1 valid.2 True
    exact ⟨C,fun x xc => ((c _).mp xc).1,(atom_code code valid.1 valid.2 True).mpr c⟩
  · obtain ⟨C,c⟩ := Emb.atom_set code valid.1 valid.2 False
    exact ⟨C,fun x xc => ((c _).mp xc).1,(atom_code code valid.1 valid.2 False).mpr c⟩
  · obtain ⟨C,c⟩ := M.cut U (M.env a) (fun p => ¬ M.mem (p 0) (p 1)) (by sets16410)
    exact ⟨C,fun x xc => ((c _).mp xc).1,c⟩
  · obtain ⟨C,c⟩ := M.cut a (M.env b) (fun p => M.mem (p 0) (p 1)) (by sets16410)
    exact ⟨C,fun x xc => sa _ ((c _).mp xc).1,c⟩
  · obtain ⟨φ,h⟩ : Uniform (fun M s => ∃ t, M.mem t (s 3) ∧ column M (s 1) (s 2) (s 0) t (s 4)) := by
      repeat first | apply column_form | apply memF | apply con | apply exF
    obtain ⟨C,c⟩ := M.cut U (push n (push X (push a (M.env i)))) _
      ⟨φ,h M⟩
    change ∀ s, M.mem s C ↔ M.mem s U ∧ ∃ t, M.mem t a ∧ column M n X s t i at c
    exact ⟨C,fun x xc => ((c _).mp xc).1,
      fun s => (c s).trans ⟨And.right,fun h => ⟨(code _).mpr h.choose_spec.2.1,h⟩⟩⟩

def StageOperationGraph (M : ZFCModel.{0}) (o : LimitRelationOp)
    (n L K G H i j k C : M.obj) :=
  ∃ X U a b, M.atPair L k X ∧ M.atPair K k U ∧ M.atPair G k a ∧ M.atPair H k b ∧
    StageRelationOperation M o n X U a b i j C

theorem stage_operation_graph_form (o : LimitRelationOp) (n L K G H i j k C : Nat) :
    Uniform (fun M s => StageOperationGraph M o (s n) (s L) (s K) (s G) (s H) (s i) (s j) (s k) (s C)) := by
  unfold StageOperationGraph
  repeat first | apply stage_relation_operation_form | apply SyntaxAll.entryF | apply con | apply exF

theorem actual_stage_operation_roster {n L K G H U V A B W i j : M.obj}
    (o : LimitRelationOp) (lm : M.Map L M.omega U) (km : M.Map K M.omega V)
    (gm : M.Map G M.omega A) (hm : M.Map H M.omega B)
    (code : ∀ k, M.mem k M.omega → codes M n (M.app L k) (M.app K k))
    (bound : ∀ k, M.mem k M.omega → M.sub (M.app K k) W)
    (valid : StageOperationValid M o n i j)
    (sub : ∀ k, M.mem k M.omega → M.sub (M.app G k) (M.app K k)) :
    ∃ C, M.Map C M.omega (M.power W) ∧
      ∀ k, M.mem k M.omega → StageRelationOperation M o n (M.app L k) (M.app K k)
        (M.app G k) (M.app H k) i j (M.app C k) := by
  obtain ⟨R,r⟩ := M.relate M.omega (M.power W)
    (push n (push L (push K (push G (push H (push i (M.env j)))))))
    (fun s => StageOperationGraph M o (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (by obtain ⟨φ,h⟩ := stage_operation_graph_form o 5 6 7 8 9 10 11 0 1; exact ⟨φ,h M⟩)
  change M.Rel M.omega (M.power W) R (StageOperationGraph M o n L K G H i j) at r
  obtain ⟨C,cm,reader⟩ := select r (by
    intro k kw
    obtain ⟨D,dk,dd⟩ := actual_stage_relation_operation o (code _ kw) valid (sub _ kw)
    exact ⟨D,(M.laws.power_spec _ _).mpr (fun x h => bound _ kw _ (dk _ h)),_,_,_,_,
      (lm.2 _ kw).2,(km.2 _ kw).2,(gm.2 _ kw).2,(hm.2 _ kw).2,dd⟩)
  refine ⟨C,cm,?_⟩
  intro k kw
  obtain ⟨X,U,a,b,lx,ku,ga,hb,c⟩ := reader _ kw
  rwa [← map_at lm lx,← map_at km ku,← map_at gm ga,← map_at hm hb] at c

end IU13B2.Dyadic.InternalTree.Loom
