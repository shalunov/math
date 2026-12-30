import IU13BNativeRule5PackedPush

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}} {U Low Small e a m x c Par Var Global namedδ δ : V.obj}
  {Raw S T Two Three Four Five Six Seven : V.obj}

/-- Direct Tarski equations on ordinary graphs. Atoms are equality,
membership or the marked predicate. The other roots are implication
and universal quantification, with no clause for falsehood. -/
def DirectAtomic (V : ZFCModel.{0}) (U Low Two Three Four Par Var Global m a c : V.obj) :=
  (∃ u, V.mem u V.omega ∧ ∃ v, V.mem v V.omega ∧ ∃ x, V.mem x Low ∧ ∃ y, V.mem y Low ∧
    OperandAt V U c V.empty u ∧ OperandAt V U c V.one v ∧ Frame.Read V Var m Global a u x ∧
      Frame.Read V Var m Global a v y ∧ x = y) ∨
  (∃ u, V.mem u V.omega ∧ ∃ v, V.mem v V.omega ∧ ∃ x, V.mem x Low ∧ ∃ y, V.mem y Low ∧
    OperandAt V U c Two u ∧ OperandAt V U c Three v ∧ Frame.Read V Var m Global a u x ∧
      Frame.Read V Var m Global a v y ∧ V.mem x y) ∨
  (∃ u, V.mem u V.omega ∧ ∃ x, V.mem x Low ∧ OperandAt V U c Four u ∧
    Frame.Read V Var m Global a u x ∧ V.mem x Par)

def DirectImp (V : ZFCModel.{0}) (U Five Six Raw m a c S : V.obj) :=
  ∃ b, V.mem b Raw ∧ ∃ d, V.mem d Raw ∧ ChildAt V U c Five b ∧ ChildAt V U c Six d ∧
    (V.atPair S (V.ordered b m) a → V.atPair S (V.ordered d m) a)

def DirectAll (V : ZFCModel.{0}) (U Low Seven Raw m a c S : V.obj) :=
  ∃ d, V.mem d Raw ∧ ChildAt V U c Seven d ∧
    ∀ x, V.mem x Low → ∃ b, V.Map b V.omega Low ∧ Frame.Shift V a b x ∧
      V.atPair S (V.ordered d m) b

def DirectTarski (V : ZFCModel.{0})
    (U Low Two Three Four Five Six Seven Par Var Global Raw Names S : V.obj) :=
  ∀ c m a, V.mem c Raw → V.mem m Names → V.Map a V.omega Low →
    (V.atPair S (V.ordered c m) a ↔
      DirectAtomic V U Low Two Three Four Par Var Global m a c ∨
      DirectImp V U Five Six Raw m a c S ∨ DirectAll V U Low Seven Raw m a c S)

def TruthReads (V : ZFCModel.{0}) (Low Small T S : V.obj) :=
  ∀ p e a, V.mem p Small → V.mem e Low → Packs V Low Small e a →
    (ScopedTaggedRead V Small V.empty V.one T p e ↔ V.atPair S p a)

theorem resolve_iff (tu : V.isTrans Low) (pk : Packs V Low Small e a)
    (gl : ∀ i y, V.atPair Global i y ↔ i = namedδ ∧ y = δ)
    {t : V.obj} (xl : V.mem x Low) :
    Resolve V U Low Small V.omega V.empty V.one Var namedδ δ m e t x ↔
      Frame.Read V Var m Global a t x := by
  unfold Resolve Frame.Read
  rw [gl]
  apply or_congr_left
  exact ⟨fun ⟨j,jw,edge,r⟩ => ⟨j,edge,(packed_entry tu pk jw xl).mp r⟩,
    fun ⟨j,edge,r⟩ => ⟨j,(pair_domain pk.1 r).1,edge,
      (packed_entry tu pk (pair_domain pk.1 r).1 xl).mpr r⟩⟩

theorem packed_atomic_iff (tu : V.isTrans Low) (pk : Packs V Low Small e a)
    (gl : ∀ i y, V.atPair Global i y ↔ i = namedδ ∧ y = δ) :
    PackedAtomic V U Low Small V.omega V.empty V.one Two Three Four Par Var namedδ δ m e c ↔
      DirectAtomic V U Low Two Three Four Par Var Global m a c := by
  unfold PackedAtomic DirectAtomic
  refine or_congr ?_ (or_congr ?_ ?_)
  · exact exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun hx =>
      exists_congr fun _ => and_congr_right fun hy =>
      and_congr Iff.rfl (and_congr Iff.rfl
        (and_congr (resolve_iff tu pk gl hx) (and_congr (resolve_iff tu pk gl hy) Iff.rfl)))
  · exact exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun hx =>
      exists_congr fun _ => and_congr_right fun hy =>
      and_congr Iff.rfl (and_congr Iff.rfl
        (and_congr (resolve_iff tu pk gl hx) (and_congr (resolve_iff tu pk gl hy) Iff.rfl)))
  · exact exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun hx =>
      and_congr Iff.rfl (and_congr (resolve_iff tu pk gl hx) Iff.rfl)

theorem packed_imp_iff (el : V.mem e Low) (pk : Packs V Low Small e a)
    (read : TruthReads V Low Small T S)
    (inside : ∀ b, V.mem b Raw → V.mem (V.ordered b m) Small) :
    PackedImp V U Small V.empty V.one Five Six Raw m e c T ↔
    DirectImp V U Five Six Raw m a c S := by
  unfold PackedImp DirectImp
  refine exists_congr fun b => and_congr_right fun br =>
    exists_congr fun d => and_congr_right fun dr => ?_
  have p := imp_congr (read _ _ _ (inside b br) el pk) (read _ _ _ (inside d dr) el pk)
  constructor
  · rintro ⟨_,_,_,_,l,r,rfl,rfl,h⟩
    exact ⟨l,r,p.mp h⟩
  · exact fun ⟨l,r,h⟩ => ⟨_,inside b br,_,inside d dr,l,r,rfl,rfl,p.mpr h⟩

end IU13B1.RankClock.Rule5.Scope
