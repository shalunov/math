import DouchaNextNodeReceiver16410

/-! First-order encoding of the actual narrow pivot state in precisely
the existing internal membership model. There are no endpoint flags. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 85000000
set_option maxRecDepth 20000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawSlimValues (M : ZFCModel.{0}) (N val ib : M.obj) : Prop :=
  ∀ v, M.mem v N → M.atPair val v ib

theorem dRawSlimValues (M : ZFCModel.{0}) (N val ib : Nat) :
    M.D (fun e => RawSlimValues M (e N) (e val) (e ib)) := by
  unfold RawSlimValues
  exact D.every ((D.atom M 0 (N+1)).imp (D.atPair M (val+1) 0 (ib+1)))

def RawPivotCore (M : ZFCModel.{0})
    (B L R A mul id ib omega z one d e n top Q N space parent depth paths lo hi val x y l r p q costs totals : M.obj) : Prop :=
  M.Map l n A ∧ M.Map r n A ∧ RawScan M A mul id z n top l p ∧ RawScan M A mul id z n top r q ∧
  RawEvalTree M omega z B mul n q N space parent depth paths lo hi val ∧
  RawTreeGeometry M z N depth paths lo hi ∧ RawFactorLaw M L R r z N depth paths lo hi ∧
  RawSlimValues M N val ib ∧ RawMultipliableTape M L R d e omega z n l r costs ∧
  M.atPair p n x ∧ M.atPair q n y ∧ M.Map costs n Q ∧ TapeCode M omega z one Q n top costs totals

theorem dRawPivotCore (M : ZFCModel.{0})
    (B L R A mul id ib omega z one d e n top Q N space parent depth paths lo hi val x y l r p q costs totals : Nat) :
    M.D (fun s => RawPivotCore M (s B) (s L) (s R) (s A) (s mul) (s id) (s ib)
      (s omega) (s z) (s one) (s d) (s e) (s n) (s top) (s Q) (s N) (s space)
      (s parent) (s depth) (s paths) (s lo) (s hi) (s val) (s x) (s y)
      (s l) (s r) (s p) (s q) (s costs) (s totals)) := by
  unfold RawPivotCore
  repeat first | apply dRawScan | apply dRawEvalTree | apply dRawTreeGeometry | apply dRawFactorLaw |
    apply dRawSlimValues | apply dRawMultipliableTape | apply dTapeCode | apply D.graph | apply D.atPair | apply D.both

theorem raw_pivot_core_iff {B L R U : GroupCode M}
    {d e n top Q N space parent depth paths lo hi val x y l r p q costs totals : M.obj}
    (hn : M.mem n M.omega) (eq : top = M.succ n) (base : M.sub B.carrier U.carrier) :
    RawPivotCore M B.carrier L.carrier R.carrier U.carrier U.mul U.id B.id M.omega M.empty M.one
      d e n top Q N space parent depth paths lo hi val x y l r p q costs totals ↔
    PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs totals := by
  subst top
  constructor
  · rintro ⟨Lw,Rw,Pl,Pr,Tr,Geo,Roles,Slim,Pair,px,qy,C,Tape⟩
    have P := (raw_scan_iff U hn Lw rfl).mp Pl
    have S := (raw_scan_iff U hn Rw rfl).mp Pr
    have T := (raw_eval_tree_iff U S base).mp Tr
    exact ⟨Lw,Rw,P,S,T,(raw_geometry_iff U T).mp Geo,(raw_factor_law_iff U hn Rw T).mp Roles,
      fun v vn => map_at T.valueMap (Slim v vn),(raw_multipliable_tape_iff Lw Rw C).mp Pair,
      map_at P.map px,map_at S.map qy,C,(tape_code_iff hn C rfl).mp Tape⟩
  · intro H
    have nt : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
    exact ⟨H.leftWord,H.rightWord,(raw_scan_iff U hn H.leftWord rfl).mpr H.leftScan,
      (raw_scan_iff U hn H.rightWord rfl).mpr H.rightScan,(raw_eval_tree_iff U H.rightScan base).mpr H.tree,
      (raw_geometry_iff U H.tree).mpr H.geometry,(raw_factor_law_iff U hn H.rightWord H.tree).mpr H.factors,
      fun v vn => H.slim v vn ▸ (H.tree.valueMap.2 _ vn).2,
      (raw_multipliable_tape_iff H.leftWord H.rightWord H.costMap).mpr H.paired,
      H.leftValue ▸ (H.leftScan.map.2 _ nt).2,H.rightValue ▸ (H.rightScan.map.2 _ nt).2,H.costMap,
      (tape_code_iff hn H.costMap rfl).mpr H.budget⟩

def RawLocalSimpleAt (M : ZFCModel.{0}) (B id w z N depth paths lo hi v : M.obj) : Prop :=
  ∀ i x, RawResidue M z N depth paths lo hi v i → M.atPair w i x → M.mem x B → x = id

theorem dRawLocalSimpleAt (M : ZFCModel.{0}) (B id w z N depth paths lo hi v : Nat) :
    M.D (fun e => RawLocalSimpleAt M (e B) (e id) (e w) (e z) (e N) (e depth) (e paths) (e lo) (e hi) (e v)) := by
  unfold RawLocalSimpleAt
  iterate 2 apply D.every
  exact (dRawResidue M (z+2) (N+2) (depth+2) (paths+2) (lo+2) (hi+2) (v+2) 1).imp
    ((D.atPair M (w+2) 1 0).imp ((D.atom M 0 (B+2)).imp (D.equal M 0 (id+2))))

theorem raw_local_simple_at_iff {U : GroupCode M}
    {B n w scan N space parent depth paths lo hi val v : M.obj}
    (hn : M.mem n M.omega) (vN : M.mem v N)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi val)
    (W : M.Map w n U.carrier) :
    RawLocalSimpleAt M B U.id w M.empty N depth paths lo hi v ↔
    LocalSimpleAt M B U.id w N depth paths lo hi v := by
  constructor
  · intro H i ri bi
    exact H _ _ ((raw_residue_iff U T vN).mpr ri) (W.2 _ (insertion_residue_row hn T vN ri)).2 bi
  · intro H i x ri edge bx
    have ee := map_at W edge
    exact ee.symm.trans (H _ ((raw_residue_iff U T vN).mp ri) (ee.symm ▸ bx))

def RawFutureSimple (M : ZFCModel.{0}) (B id w z N depth paths lo hi stage : M.obj) : Prop :=
  ∀ v, M.mem v N → ¬M.mem v stage → RawLocalSimpleAt M B id w z N depth paths lo hi v

theorem dRawFutureSimple (M : ZFCModel.{0}) (B id w z N depth paths lo hi stage : Nat) :
    M.D (fun e => RawFutureSimple M (e B) (e id) (e w) (e z) (e N) (e depth) (e paths) (e lo) (e hi) (e stage)) := by
  unfold RawFutureSimple
  exact D.every ((D.atom M 0 (N+1)).imp ((D.atom M 0 (stage+1)).neg.imp
    (dRawLocalSimpleAt M (B+1) (id+1) (w+1) (z+1) (N+1) (depth+1) (paths+1) (lo+1) (hi+1) 0)))

theorem raw_future_simple_iff {U : GroupCode M}
    {B n w scan N space parent depth paths lo hi val stage : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi val)
    (W : M.Map w n U.carrier) :
    RawFutureSimple M B U.id w M.empty N depth paths lo hi stage ↔
    ∀ v, M.mem v N → ¬M.mem v stage → LocalSimpleAt M B U.id w N depth paths lo hi v :=
  ⟨fun h v vN vf => (raw_local_simple_at_iff hn vN T W).mp (h v vN vf),
    fun h v vN vf => (raw_local_simple_at_iff hn vN T W).mpr (h v vN vf)⟩

end IU16410.DouchaMixed
